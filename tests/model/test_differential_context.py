"""The Lean model of the context window (`spec/AutoSEModel/Context/`) agrees with the Python.

Each test draws inputs with Hypothesis, runs them through the Python and through the Lean mirror
(`autose-model`'s `context_*` cases), and compares. Structural facts the model keeps as tables
(DR-034.c5, DR-035.c3, DR-035.c4) are recomputed from `src/` with `ast` and compared too.

Not differentially tested, and why:
* `ContextBudget.prepare`: the model counts a message list additively, while the Python
  estimates the JSON of the whole list, so the two only agree on the arithmetic, which
  `test_message_budget` and `test_max_output` cover. `_fit` itself is the existing mirror.
* `BaseAgent._iterate`'s once-per-call flag: it lives inside the agent loop, which needs a model
  run; `test_looks_truncated` covers the predicate it gates.
* `update_yaml_scalars`: the model is over abstract parse/dump oracles; `test_update_yaml_*`
  checks the property it proves on real files instead.
"""

from __future__ import annotations

import ast
import math
from fractions import Fraction
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common.agent import _looks_truncated  # noqa: E402
from logic.common.context import (  # noqa: E402
    ContextBudget,
    ContextMetrics,
    HeuristicTokenEstimator,
    reserved_output_for,
)
from logic.common.events import RecordingEventSink  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.config import save_workspace_context_limit  # noqa: E402
from logic.diagnostics import _context_advisories  # noqa: E402
from logic.errors import ConfigurationError, ContextBudgetError  # noqa: E402
from logic.inference.catalog import LoadedWindow, ModelInfo  # noqa: E402
from logic.inference.context_advice import advise_context, window_choices  # noqa: E402
from logic.inference.discovery import DetectedRuntime  # noqa: E402
from logic.inference.ollama import OllamaCatalog, _Loaded  # noqa: E402
from logic.inference.ollama_chat import OllamaChatModel  # noqa: E402
from logic.inference.registry import available_providers  # noqa: E402
from logic.inference.settings import InferenceSettings  # noqa: E402
from logic.limits import count_limit  # noqa: E402
from logic.session import (  # noqa: E402
    Session,
    _capability_warnings,
    adopt_context_window,
    serves_requested_window,
)
from logic.tuning import ContextTuning, Tuning  # noqa: E402
from logic.user_config import update_yaml_scalars  # noqa: E402

from .conftest import mirrors  # noqa: E402

SRC = Path(__file__).resolve().parents[2] / "src"
SETTINGS = settings(max_examples=300, deadline=None)
SLOW = settings(max_examples=120, deadline=None)

WINDOWS = st.one_of(
    st.sampled_from([0, 1, 2048, 4096, 8191, 8192, 16384, 32767, 32768, 40960, 65536, 131072,
                     262144, 524288, 1048576]),
    st.integers(min_value=1, max_value=1_100_000),
)
OPT_WINDOW = st.one_of(st.none(), WINDOWS)
PROVIDERS = st.sampled_from(["ollama", "vllm", "llama-cpp", "lm-studio", "openai-compatible",
                             "ollama-cloud", "custom"])
GPU = st.one_of(
    st.none(),
    st.integers(min_value=1, max_value=1_000_000).flatmap(
        lambda size: st.tuples(
            st.one_of(st.integers(min_value=0, max_value=size),
                      st.sampled_from([size, size * 999 // 1000, size * 999 // 1000 + 1])),
            st.just(size),
        )
    ),
)


def _info_dict(served, measured, maximum, gpu, tools=None) -> dict:
    return {"served": served, "measured": measured, "maximum": maximum,
            "gpu": list(gpu) if gpu else None, "tools": tools}


INFOS = st.builds(_info_dict, OPT_WINDOW, st.booleans(), OPT_WINDOW, GPU,
                  st.sampled_from([None, True, False]))


def _model_info(d: dict | None) -> ModelInfo | None:
    if d is None:
        return None
    gpu = d["gpu"]
    return ModelInfo(
        name="m",
        context_length=d["served"],
        context_length_measured=d["measured"],
        max_context_length=d["maximum"],
        gpu_fraction=gpu[0] / gpu[1] if gpu else None,
        supports_tools=d.get("tools"),
    )


def _info_back(info: ModelInfo | None) -> dict | None:
    if info is None:
        return None
    return {"served": info.context_length, "measured": info.context_length_measured,
            "maximum": info.max_context_length, "gpu": info.gpu_fraction}


def _lean_info_back(d: dict | None) -> dict | None:
    if d is None:
        return None
    gpu = d["gpu"]
    return {"served": d["served"], "measured": d["measured"], "maximum": d["maximum"],
            "gpu": gpu[0] / gpu[1] if gpu else None}


# -- budget arithmetic (DR-010, DR-022) ---------------------------------------------


@mirrors("logic.common.context.reserved_output_for")
@SETTINGS
@given(limit=st.one_of(st.none(), st.integers(min_value=-5, max_value=2_000_000)),
       fraction=st.sampled_from([Fraction(1, 4), Fraction(1, 2), Fraction(1, 8), Fraction(3, 8),
                                 Fraction(0), Fraction(1)]),
       lo=st.integers(min_value=0, max_value=4096), hi=st.integers(min_value=0, max_value=65536))
def test_reserved_output(model, limit, fraction, lo, hi):
    py = reserved_output_for(limit, fraction=float(fraction), minimum=lo, maximum=hi)
    lean = model("context_reserved_output", limit=limit if limit and limit > 0 else None,
                 fnum=fraction.numerator, fden=fraction.denominator, lo=lo, hi=hi)
    assert lean == py


SAFETY = st.sampled_from([1.0, 1.1, 1.07, 1.15, 1.2, 1.25, 1.3, 1.5, 2.0])


@mirrors("logic.common.context.ContextBudget._message_budget")
@SETTINGS
@given(limit=st.integers(min_value=1, max_value=2_000_000),
       reserved=st.integers(min_value=0, max_value=70_000),
       sf=SAFETY, tools=st.integers(min_value=0, max_value=40_000))
def test_message_budget(model, limit, reserved, sf, tools):
    """Python divides by a float: at most one token below the exact rational quotient."""
    q = Fraction(str(sf))
    budget = ContextBudget(context_limit=limit, reserved_output_tokens=reserved, safety_factor=sf)
    try:
        py = budget._message_budget(tools)
    except ContextBudgetError:
        py = None
    lean = model("context_message_budget", limit=limit, reserved=reserved,
                 sfnum=q.numerator, sfden=q.denominator, tools=tools)
    if lean is None:
        assert py is None
    elif py is None:
        # The float quotient fell one short of the tools: the exact one cleared them by one.
        assert lean == 1
    else:
        assert lean - 1 <= py <= lean


@mirrors("logic.common.context.ContextBudget.max_output_tokens")
@SETTINGS
@given(limit=st.one_of(st.none(), st.integers(min_value=-3, max_value=300_000)),
       reserved=st.integers(min_value=0, max_value=9000))
def test_max_output(model, limit, reserved):
    py = ContextBudget(context_limit=limit, reserved_output_tokens=reserved).max_output_tokens
    lean = model("context_max_output", limit=limit if limit and limit > 0 else None,
                 reserved=reserved)
    assert lean == py


@mirrors("logic.common.context.HeuristicTokenEstimator.estimate")
@SETTINGS
@given(value=st.one_of(st.text(max_size=300), st.lists(st.dictionaries(
    st.sampled_from(["role", "content"]), st.text(max_size=40)), max_size=4)))
def test_estimate(model, value):
    import json

    length = len(json.dumps(value, ensure_ascii=False, default=str))
    assert model("context_estimate", length=length) == HeuristicTokenEstimator().estimate(value)


@mirrors("logic.common.agent._looks_truncated")
@SETTINGS
@given(estimated=st.one_of(st.none(), st.integers(min_value=0, max_value=300_000)),
       prompt=st.integers(min_value=-5, max_value=300_000))
def test_looks_truncated(model, estimated, prompt):
    from logic.inference.types import Usage

    metrics = None if estimated is None else ContextMetrics(
        estimated_input_tokens=estimated, safety_adjusted_input_tokens=0,
        context_safety_factor=1.1, context_limit=None, input_token_budget=None,
        message_budget=None, reserved_output_tokens=0, estimated_tool_schema_tokens=0,
        original_message_count=0, sent_message_count=0)
    py = _looks_truncated(metrics, Usage(prompt_tokens=prompt, completion_tokens=0))
    assert model("context_looks_truncated", estimated=estimated, prompt=prompt) == py


# -- the served window (DR-022, DR-034) ---------------------------------------------


@mirrors("logic.inference.ollama.OllamaCatalog._loaded")
@mirrors("logic.inference.ollama._positive_int")
@SETTINGS
@given(length=st.one_of(st.none(), st.integers(min_value=-3, max_value=300_000)),
       size=st.one_of(st.none(), st.integers(min_value=-3, max_value=10**9)),
       vram=st.one_of(st.none(), st.integers(min_value=-10, max_value=2 * 10**9)))
def test_loaded_entry(model, length, size, vram):
    entry = {"name": "m"}
    for key, value in (("context_length", length), ("size", size), ("size_vram", vram)):
        if value is not None:
            entry[key] = value
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr("logic.inference.ollama.fetch_json", lambda *a, **k: {"models": [entry]})
        py = OllamaCatalog(InferenceSettings(base_url="http://h/v1", provider="ollama"))._loaded()
    lean = model("context_loaded_entry", length=length, size=size, vram=vram)
    if lean is None:
        assert py == {}
    else:
        got = py["m"]
        assert got.context_length == lean["length"]
        if lean["gpu"] is None:
            assert got.gpu_fraction is None
        else:
            assert got.gpu_fraction == pytest.approx(lean["gpu"][0] / lean["gpu"][1])


@mirrors("logic.inference.ollama.OllamaCatalog._to_model_info")
@SETTINGS
@given(maximum=st.one_of(st.none(), st.integers(min_value=-3, max_value=1_100_000)),
       observed=st.one_of(st.none(), st.tuples(st.integers(min_value=1, max_value=300_000), GPU)))
def test_to_model_info(model, maximum, observed):
    entry = {"name": "m", "details": {} if maximum is None else {"context_length": maximum}}
    loaded = None if observed is None else {"m": _Loaded(
        observed[0], observed[1][0] / observed[1][1] if observed[1] else None)}
    py = OllamaCatalog._to_model_info(entry, loaded)
    lean = model("context_to_model_info", maximum=maximum,
                 observed=None if observed is None else [observed[0], observed[1]])
    assert _info_back(py) == _lean_info_back(lean)


# -- the verdict (DR-034) and the choices (DR-035) ----------------------------------

_LEVELS_NEED = {"warning", "blocking"}


@mirrors("logic.inference.context_advice.advise_context")
@mirrors("logic.inference.context_advice.context_remedy")
@mirrors("logic.inference.context_advice.ContextAdvice.needs_attention")
@SETTINGS
@given(info=INFOS, provider=PROVIDERS, min_usable=st.sampled_from([0, 4096, 8192, 16384, 65536]),
       adjustable=st.booleans())
def test_advise(model, info, provider, min_usable, adjustable):
    py = advise_context(_model_info(info), provider=provider, min_usable=min_usable,
                        adjustable=adjustable)
    lean = model("context_advise", info=info, provider=provider, min_usable=min_usable,
                 adjustable=adjustable)
    assert lean["level"] == py.level
    assert lean["recommended"] == py.recommended
    assert lean["remedy"] == py.remedy
    assert lean["adjustable"] == py.adjustable
    assert lean["needs_attention"] == py.needs_attention


def _note(text: str) -> str:
    if text.startswith("below AutoSE's default minimum"):
        return "below_default"
    if text.startswith("below AutoSE's minimum"):
        return "below_minimum"
    if text.startswith("AutoSE's minimum"):
        return "minimum"
    if text.startswith("tight"):
        return "tight"
    if text.startswith("room for every stage"):
        return "room"
    if "spills to the CPU" in text:
        return "larger_spill"
    if "may push part" in text:
        return "larger_may_push"
    assert "uses more memory" in text, text
    return "larger_memory"


@mirrors("logic.inference.context_advice.window_choices")
@SETTINGS
@given(info=INFOS, min_usable=st.sampled_from([0, 4096, 8192, 12000, 16384, 50000, 65536]),
       lowest=st.sampled_from([None, 8192]))
def test_window_choices(model, info, min_usable, lowest):
    """Floors that are not powers of two (#180) and the `lowest` the panel passes with the
    floor off."""
    py = [{"tokens": c.tokens, "note": _note(c.note), "current": c.current,
           "recommended": c.recommended}
          for c in window_choices(_model_info(info), min_usable=min_usable, lowest=lowest)]
    assert model("context_window_choices", info=info, min_usable=min_usable,
                 lowest=lowest) == py


def _warning_kind(text: str) -> str:
    if "reports no tool-calling support" in text:
        return "no_tools"
    if "-token window is below" in text:
        return "too_small"
    return "window"


#: The configured floor as `ContextTuning.usable_floor()` gives it: 0 when it is off (#180).
FLOORS = st.sampled_from([0, 4096, 8192, 16384, 65536])


@mirrors("logic.session._capability_warnings")
@SETTINGS
@given(info=st.one_of(st.none(), INFOS), provider=PROVIDERS, floor=FLOORS)
def test_capability_warnings(model, info, provider, floor):
    py = [_warning_kind(w) for w in _capability_warnings(_model_info(info), provider, floor=floor)]
    lean = model("context_capability_warnings", info=info, provider=provider,
                 serves=serves_requested_window(provider), floor=floor)
    assert lean == py


@mirrors("logic.diagnostics._context_advisories")
@SETTINGS
@given(runtimes=st.lists(st.tuples(PROVIDERS, st.lists(INFOS, max_size=4)), max_size=3),
       floor=FLOORS)
def test_doctor(model, runtimes, floor):
    py = _context_advisories(tuple(
        DetectedRuntime(provider=p, base_url="", reachable=True,
                        models=tuple(_model_info(m) for m in ms))
        for p, ms in runtimes), floor=floor)
    lean = model("context_doctor", floor=floor, runtimes=[
        {"provider": p, "serves": serves_requested_window(p), "models": ms} for p, ms in runtimes])
    assert len(lean) == len(py)


# -- who decides the window (DR-022, DR-035, DR-059) --------------------------------


@mirrors("logic.session.serves_requested_window")
def test_serves(model):
    for name in available_providers():
        assert model("context_serves", provider=name) == serves_requested_window(name)


@mirrors("logic.session.adopt_context_window")
@SETTINGS
@given(provider=PROVIDERS.filter(lambda p: p != "custom"), limit=OPT_WINDOW,
       info=st.one_of(st.none(), INFOS), explicit=OPT_WINDOW)
def test_adopt(model, provider, limit, info, explicit):
    inference = InferenceSettings(base_url="http://h/v1", model="m", provider=provider,
                                  context_limit=limit)
    py_settings, py_info = adopt_context_window(inference, _model_info(info), explicit=explicit)
    lean = model("context_adopt", serves=serves_requested_window(provider), limit=limit,
                 info=info, explicit=explicit)
    assert lean["limit"] == py_settings.context_limit
    assert _lean_info_back(lean["info"]) == _info_back(py_info)


@mirrors("logic.inference.ollama_chat.OllamaChatModel._request_body")
@SETTINGS
@given(limit=st.one_of(st.none(), st.integers(min_value=-3, max_value=300_000)),
       effort=st.sampled_from([None, "none", "low", "high", "None", ""]))
def test_request(model, limit, effort):
    chat = OllamaChatModel(InferenceSettings(base_url="http://h/v1", model="m", provider="ollama",
                                             context_limit=limit))
    body = chat._request_body([], None, None, stream=False, reasoning_effort=effort)
    lean = model("context_request", limit=limit if limit and limit > 0 else None, effort=effort)
    assert lean["num_ctx"] == body["options"].get("num_ctx")
    assert lean["think"] == body.get("think")


SESSION_PROVIDERS = st.sampled_from(["ollama", "vllm"])


def _session(tmp_path, provider, limit, info, floor_value, configured, events) -> Session:
    return Session(
        inference=InferenceSettings(base_url="http://h/v1", model="m", provider=provider,
                                    context_limit=limit),
        workspace=Workspace.at(tmp_path),
        model_info=_model_info(info),
        events=events,
        auto_classify=False,
        tuning=Tuning(context=ContextTuning(min_usable_context_tokens=floor_value)),
        configured_window=configured,
    )


def _session_state(session: Session, events: RecordingEventSink) -> dict:
    return {
        "limit": session.inference.context_limit,
        "info": _info_back(session.model_info),
        "chosen": session._chosen_window,
        "matched": session.window_matched,
        "changes": [{"previous": e.data.get("previous"), "tokens": e.data.get("tokens")}
                    for e in events.of_type("context_window_changed")],
    }


def _lean_state(d: dict) -> dict:
    return {"limit": d["limit"], "info": _lean_info_back(d["info"]), "chosen": d["chosen"],
            "matched": d["matched"], "changes": d["changes"]}


FLOOR_VALUES = st.sampled_from([-1, 0, 4096, 8192, 16384])


@mirrors("logic.session.Session.set_context_window")
@mirrors("logic.session.Session._explicit_window")
@SLOW
@given(provider=SESSION_PROVIDERS, limit=st.one_of(st.none(), WINDOWS.filter(bool)),
       info=st.one_of(st.none(), INFOS), floor_value=FLOOR_VALUES,
       tokens=st.one_of(WINDOWS.filter(bool), st.sampled_from([4096, 8192, 32768])))
def test_set_window(model, tmp_path_factory, provider, limit, info, floor_value, tokens):
    events = RecordingEventSink()
    session = _session(tmp_path_factory.mktemp("w"), provider, limit, info, floor_value, None,
                       events)
    try:
        session.set_context_window(tokens)
        refused = None
    except ConfigurationError as exc:
        text = str(exc)
        refused = ("fixed_window" if "serves the window" in text
                   else "below_minimum" if "below" in text else "above_maximum")
    lean = model("context_set_window", provider=provider, limit=limit, info=info,
                 chosen=None, configured=None, configured_provider=provider,
                 floor=count_limit(floor_value), tokens=tokens)
    if refused is not None:
        assert lean == {"refused": refused}
    else:
        assert _lean_state(lean["ok"]) == _session_state(session, events)


@mirrors("logic.session.Session.match_loaded_window")
@mirrors("logic.session.Session._loaded_window")
@SLOW
@given(provider=SESSION_PROVIDERS, limit=st.one_of(st.none(), WINDOWS.filter(bool)),
       info=st.one_of(st.none(), INFOS), floor_value=FLOOR_VALUES,
       configured=st.one_of(st.none(), st.sampled_from([16384, 65536])),
       loaded=st.one_of(st.none(), st.tuples(WINDOWS.filter(bool), GPU)))
def test_match_loaded(model, tmp_path_factory, provider, limit, info, floor_value,
                      configured, loaded):
    events = RecordingEventSink()
    session = _session(tmp_path_factory.mktemp("w"), provider, limit, info, floor_value,
                       configured, events)
    window = None if loaded is None else LoadedWindow(
        loaded[0], loaded[1][0] / loaded[1][1] if loaded[1] else None)
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(Session, "_loaded_window", lambda self: window)
        changed = session.match_loaded_window()
    lean = model("context_match_loaded", provider=provider, limit=limit, info=info, chosen=None,
                 configured=configured, configured_provider=provider,
                 floor=count_limit(floor_value),
                 loaded=None if loaded is None else [loaded[0], loaded[1]])
    assert lean["changed"] == changed
    assert _lean_state(lean["session"]) == _session_state(session, events)


@mirrors("logic.config.save_workspace_context_limit")
@pytest.mark.parametrize("dir_link,file_link", [(False, False), (True, False), (False, True)])
def test_save_workspace(model, tmp_path, dir_link, file_link):
    root = tmp_path / "ws"
    root.mkdir()
    elsewhere = tmp_path / "private"
    elsewhere.mkdir()
    (elsewhere / "config.yaml").write_text("secret: 1\n")
    if dir_link:
        (root / ".autose").symlink_to(elsewhere, target_is_directory=True)
    elif file_link:
        (root / ".autose").mkdir()
        (root / ".autose" / "config.yaml").symlink_to(elsewhere / "config.yaml")
    try:
        save_workspace_context_limit(root, 65536)
        py = {"ok": True}
    except ConfigurationError as exc:
        assert "link" in str(exc)
        py = {"refused": "link"}
    lean = model("context_save_workspace", tokens=65536, dir_link=dir_link, file_link=file_link,
                 outside=False)
    assert lean == py
    assert (elsewhere / "config.yaml").read_text() == "secret: 1\n"


@mirrors("logic.user_config.update_yaml_scalars")
@pytest.mark.parametrize("text", [
    "# mine\ninference:\n  model: qwen3:8b  # kept\n",
    "inference: {model: x}\n",
    "base: &b\n  context_limit: 1\ninference:\n  <<: *b\n",
    "inference:\n\tmodel: x\n",
    "---\na: 1\n---\nb: 2\n",
    "'inference':\n  context_limit: 3\n",
    "inference:\n  context_limit: 1\n  context_limit: 2\n",
    "inference:\n  note: |\n    text\n",
    "",
])
def test_update_yaml_means_expected(tmp_path, text):
    """DR-059.c7's property on real files: what is written always parses to the update."""
    import yaml

    path = tmp_path / "config.yaml"
    path.write_text(text)
    try:
        before = yaml.safe_load(text) or {}
    except yaml.YAMLError:
        pytest.skip("not YAML at all")
    if not isinstance(before, dict) or not isinstance(before.get("inference", {}), dict):
        pytest.skip("not a mapping to update")
    try:
        kept = update_yaml_scalars(path, {"inference.context_limit": 65536})
    except ConfigurationError:
        pytest.skip("refused as not a mapping")
    after = yaml.safe_load(path.read_text())
    expected = {**before, "inference": {**(before.get("inference") or {}),
                                        "context_limit": 65536}}
    assert after == expected
    if kept:
        assert "# kept" in path.read_text() or "#" not in text


# -- structural facts (DR-034.c5, DR-035.c3, DR-035.c4) -----------------------------

_PROVIDER_NAMES = {"ollama", "ollama-cloud", "lm-studio", "vllm", "llama-cpp", "openai-compatible",
                   "campus"}


def _functions(tree: ast.Module, module: str):
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            yield f"{module}.{node.name}", node
        elif isinstance(node, ast.ClassDef):
            for item in node.body:
                if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    yield f"{module}.{node.name}.{item.name}", item


def scan_source() -> dict:
    window, serves, advise, compares, choices = set(), set(), [], [], []
    functions: dict[str, ast.AST] = {}
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for name, fn in _functions(tree, module):
            functions[name] = fn
            for node in ast.walk(fn):
                if isinstance(node, ast.Call):
                    f = node.func
                    callee = f.attr if isinstance(f, ast.Attribute) else getattr(f, "id", "")
                    if callee == "with_context_limit":
                        window.add(name)
                    if callee == "serves_requested_window":
                        serves.add(name)
                    if callee == "advise_context":
                        arg = next(k.value for k in node.keywords if k.arg == "min_usable")
                        advise.append([name, ast.unparse(arg)])
                    if callee == "window_choices":
                        kw = {k.arg: ast.unparse(k.value) for k in node.keywords}
                        choices.append([name, kw.get("min_usable", ""), kw.get("lowest", "None")])
                if isinstance(node, ast.Attribute) and node.attr == "serves_requested_window":
                    serves.add(name)
                if isinstance(node, ast.Compare):
                    for side in [node.left, *node.comparators]:
                        items = [side] if isinstance(side, ast.Constant) else (
                            list(side.elts) if isinstance(side, (ast.Tuple, ast.List, ast.Set))
                            else [])
                        compares.extend([name, c.value] for c in items
                                        if isinstance(c, ast.Constant)
                                        and c.value in _PROVIDER_NAMES)
    imports = []
    advice = ast.parse((SRC / "logic/inference/context_advice.py").read_text(encoding="utf-8"))
    for node in advice.body:
        if isinstance(node, ast.ImportFrom):
            imports.append({"module": node.module, "names": [a.name for a in node.names]})
        elif isinstance(node, ast.Import):
            imports.extend({"module": a.name, "names": []} for a in node.names)
    return {"window_sites": sorted(window), "serves_readers": sorted(serves),
            "advise_calls": sorted(advise), "provider_name_comparisons": sorted(compares),
            "advice_imports": imports, "floor_sources": _floor_sources(advise, functions),
            "window_choices_calls": sorted(choices)}


def _floor_sources(advise: list, functions: dict) -> list:
    """Where each `advise_context(min_usable=floor)` gets its `floor` (#180): the expression
    assigned to it in that function, or, where it is a parameter, what every caller passes."""
    sources = []
    for site in sorted({name for name, arg in advise if arg == "floor"}):
        fn = functions[site]
        assigned = [ast.unparse(node.value) for node in ast.walk(fn)
                    if isinstance(node, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == "floor" for t in node.targets)]
        if assigned:
            sources.extend([site, value] for value in assigned)
            continue
        short = site.rsplit(".", 1)[1]
        for caller, other in functions.items():
            for node in ast.walk(other):
                if not isinstance(node, ast.Call):
                    continue
                f = node.func
                if (f.attr if isinstance(f, ast.Attribute) else getattr(f, "id", "")) != short:
                    continue
                passed = next((k.value for k in node.keywords if k.arg == "floor"), None)
                sources.append([caller, ast.unparse(passed) if passed is not None else "missing"])
    return sorted(sources)


@mirrors("logic.inference.context_advice.advise_context")
@mirrors("logic.session.adopt_context_window")
def test_fact_tables_match_source(model):
    facts = model("context_facts")
    source = scan_source()
    for key, value in source.items():
        assert facts[key] == value, key
    registry = {p.name: p.serves_requested_window for p in available_providers().values()}
    assert {r["name"]: r["serves"] for r in facts["registry"]} == registry


def test_float_safety_factor_never_exceeds_the_rational():
    """The abstraction behind DR-010.c1: Python's float floor never exceeds the exact one."""
    for sf in (1.1, 1.07, 1.15, 1.3):
        q = Fraction(str(sf))
        for budget in range(1, 200_000, 7):
            assert math.floor(budget / sf) <= budget * q.denominator // q.numerator


# -- fitting a request: `_fit` against `AutoSE.Context.fit` (#10) ---------------------------


class _SizeEstimator:
    """Additive, like the model's `est`: each message weighs its `size`."""

    def estimate(self, messages):
        if isinstance(messages, dict):
            messages = [messages]
        return sum(m["size"] for m in messages)

    __call__ = estimate


_FIT_ROLES = st.sampled_from(["user", "assistant", "tool"])


@st.composite
def _fit_case(draw):
    roles = draw(st.lists(_FIT_ROLES, min_size=0, max_size=9))
    if draw(st.booleans()):
        roles = ["system", *roles]
    sizes = draw(st.lists(st.integers(0, 40), min_size=len(roles), max_size=len(roles)))
    messages = [
        {"role": r, "size": s, "label": f"m{i}", "content": f"m{i}"}
        for i, (r, s) in enumerate(zip(roles, sizes, strict=True))
    ]
    request_index = draw(st.one_of(st.none(), st.integers(0, max(0, len(roles)))))
    budget = draw(st.integers(1, 200))
    return messages, request_index, budget


@mirrors("logic.common.context.ContextBudget._fit")
@mirrors("logic.common.context.ContextBudget._history_groups")
@mirrors("logic.common.context.ContextBudget._assistant_groups")
@SETTINGS
@given(case=_fit_case())
def test_fit(model, case):
    from logic.common.context import EVICTION_REFILL_FRACTION

    messages, request_index, budget = case
    target = max(1, math.floor(budget * EVICTION_REFILL_FRACTION))
    fitter = ContextBudget(
        context_limit=10_000, reserved_output_tokens=0, safety_factor=1.0,
        estimator=_SizeEstimator(),
    )
    try:
        py = [m["label"] for m in fitter._fit(messages, budget, request_index)]
    except ContextBudgetError:
        py = None
    lean = model(
        "context_fit",
        messages=[{k: m[k] for k in ("role", "size", "label")} for m in messages],
        request_index=request_index, budget=budget, target=target,
    )
    assert lean == py


@mirrors("logic.common.context.DEFAULT_SAFETY_FACTOR")
@pytest.mark.parametrize("hundredths", [0, 50, 99, 100, 101, 110, 250])
def test_safety_factor_default_and_floor(model, hundredths):
    """`AutoSE.DR.DR_010.defaultSafety` and `acceptsFactor`: the default is 1.10, and a factor
    below 1 is refused (DR-010.c3)."""
    from logic.common.context import DEFAULT_SAFETY_FACTOR

    facts = model("dr_facts")
    num, den = facts["default_safety"]
    assert num / den == DEFAULT_SAFETY_FACTOR
    accepted = dict(zip([0, 50, 99, 100, 101, 110, 250], facts["accepts_factor"], strict=True))
    factor = hundredths / 100
    if accepted[hundredths]:
        ContextBudget(context_limit=1000, safety_factor=factor)
    else:
        with pytest.raises(ValueError, match=r"safety_factor must be >= 1\.0"):
            ContextBudget(context_limit=1000, safety_factor=factor)


@mirrors("logic.inference.context_advice.ContextAdvice.to_dict")
@mirrors("logic.inference.context_advice.WindowChoice.to_dict")
def test_to_dict_keys(model):
    """`adviceDictKeys` and `choiceDictKeys`: the keys each `to_dict` writes, in order, each
    holding the attribute of that name."""
    from logic.inference.context_advice import ContextAdvice, WindowChoice

    advice = ContextAdvice(level="warning", served=4096, maximum=32768, recommended=16384,
                           summary="s", detail="d", remedy="r", adjustable=True)
    choice = WindowChoice(tokens=8192, note="n", current=True, recommended=False)
    for value, fn in ((advice, "advice_dict_keys"), (choice, "choice_dict_keys")):
        written = value.to_dict()
        assert list(written) == model(fn)
        assert all(written[key] == getattr(value, key) for key in written)
