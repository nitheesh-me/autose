"""DR-003: the per-tier tuning sections, the classifier's prose hints and spark's round cap come
from `TIERS`, and give the shipped tiers exactly what they had before.

The "before" side of each comparison is the code as it was before tier names came from
`tiers.py`, kept here verbatim in reduced form: one named `Tuning` field per tier, read by name.
"""

from __future__ import annotations

import copy
import dataclasses
import pickle
import re

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from logic.classifier import _TEXT_HINTS, TaskClassifier
from logic.common.events import RecordingEventSink
from logic.common.workspace import Workspace
from logic.errors import ConfigurationError
from logic.limits import count_limit
from logic.tiers import TIER_SPECS, TIERS
from logic.tuning import TierBounds, Tuning, _merged
from logic.workflows import WorkflowRequest
from logic.workflows.spark import SparkWorkflow
from logic.workflows.staged import WorkflowBounds, _bounds_from_tuning
from tests.support.fakes import RecordingApprovalGate, ScriptedChatModel

SHIPPED = ("spark", "craft", "forge")

# -- before tier names came from tiers.py -----------------------------------------------------

#: `classifier._TEXT_HINTS` as it was.
OLD_TEXT_HINTS: tuple[tuple[str, str], ...] = (
    (r"\bforge\b", "forge"),
    (r"\bcraft\b", "craft"),
    (r"\bspark\b", "spark"),
    (r"\barchitect\w*\b", "forge"),
    (r"\bredesign\b|\brefactor\b|\brestructure\b", "forge"),
    (r"\bimplement\b|\bfeature\b|\bbug\b", "craft"),
    (r"\btrivial\b|\bsimple question\b|\bone[- ]line\b", "spark"),
)


def _old_scan(text: str) -> str | None:
    lowered = text.lower()
    for pattern, tier in OLD_TEXT_HINTS:
        if re.search(pattern, lowered):
            return tier
    return None


def _old_tier_sections(doc: dict) -> dict[str, TierBounds]:
    """`Tuning.from_mapping`'s `spark=`, `craft=`, `forge=` arguments as they were."""
    defaults = TierBounds()
    return {
        "spark": _merged(defaults, doc.get("spark"), "tuning.spark"),
        "craft": _merged(defaults, doc.get("craft"), "tuning.craft"),
        "forge": _merged(defaults, doc.get("forge"), "tuning.forge"),
    }


def _old_bounds_from_tuning(section: TierBounds) -> WorkflowBounds:
    """`_bounds_from_tuning` as it was, given what `getattr(tuning, tier)` returned."""
    return WorkflowBounds(
        max_validation_iterations=section.max_validation_iterations,
        time_budget_seconds=section.time_budget_seconds,
        max_format_retries=section.max_format_retries,
        max_tool_rounds=section.max_tool_rounds,
    )


def _outcome(call):
    try:
        return ("ok", call())
    except ConfigurationError as exc:
        return ("error", str(exc))


# -- strategies ------------------------------------------------------------------------------

_VALUES = st.one_of(st.integers(-3, 50), st.floats(-2, 100, allow_nan=False),
                    st.sampled_from(["7", "1.5", "x", "", "-1"]), st.booleans(), st.none(),
                    st.lists(st.integers(), max_size=2))
_KEYS = st.sampled_from(["max_tool_rounds", "max_validation_iterations", "time_budget_seconds",
                         "max_format_retries", "max_rounds"])
_SECTION = st.one_of(st.dictionaries(_KEYS, _VALUES, max_size=4), st.integers(), st.text(max_size=3),
                     st.none())
_DOC = st.dictionaries(st.sampled_from(SHIPPED), _SECTION, max_size=3)


def test_the_shipped_tiers_are_the_ones_compared():
    assert TIERS == SHIPPED


@settings(max_examples=400, deadline=None)
@given(doc=_DOC)
def test_every_shipped_tier_gets_the_same_section_as_before(doc):
    """Each tier's section, its `WorkflowBounds`, or the error a bad section gives."""
    old = _outcome(lambda: _old_tier_sections(doc))
    new = _outcome(lambda: Tuning.from_mapping(doc))
    assert old[0] == new[0]
    if old[0] == "error":
        assert old[1] == new[1]
        return
    for tier in SHIPPED:
        assert new[1].bounds(tier) == old[1][tier]
        assert _bounds_from_tuning(tier, new[1]) == _old_bounds_from_tuning(old[1][tier])


@settings(max_examples=100, deadline=None)
@given(doc=_DOC)
def test_spark_takes_the_same_round_cap_as_before(doc, tmp_path_factory):
    try:
        old = _old_tier_sections(doc)["spark"].max_tool_rounds
    except ConfigurationError:
        return
    ws = Workspace.at(tmp_path_factory.mktemp("ws"))
    request = WorkflowRequest(prompt="p", workspace=ws, model=ScriptedChatModel([]),
                              events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True),
                              tuning=Tuning.from_mapping(doc))
    assert SparkWorkflow._build(request).max_tool_rounds == count_limit(old)


def test_the_prose_hints_are_the_same_as_before():
    assert _TEXT_HINTS == OLD_TEXT_HINTS


@settings(max_examples=400, deadline=None)
@given(words=st.lists(st.sampled_from(
    ["forge", "Craft", "SPARK", "architecture", "architects", "redesign", "refactor",
     "restructure", "implement", "feature", "bug", "trivial", "simple", "question", "one",
     "line", "one-line", "this", "is", "a", "change", "crafted", "sparkle", "bugfix"]),
    max_size=6), sep=st.sampled_from([" ", ", ", "\n", "-"]))
def test_the_prose_scan_answers_as_before(words, sep):
    text = sep.join(words)
    assert TaskClassifier._scan(text) == _old_scan(text)


# -- a tier added to TIERS -------------------------------------------------------------------


def test_a_tier_added_to_tiers_gets_its_own_section(monkeypatch):
    """The point of taking tiers from `tiers.py`: no edit to `Tuning` or `_bounds_from_tuning` for a new tier."""
    import logic.tuning as tuning_module

    monkeypatch.setattr(tuning_module, "TIERS", (*TIERS, "anvil"))
    tuning = Tuning.from_mapping({"anvil": {"max_tool_rounds": 3}, "craft": {"max_tool_rounds": 9}})
    assert tuning.bounds("anvil") == TierBounds(max_tool_rounds=3)
    assert _bounds_from_tuning("anvil", tuning).max_tool_rounds == 3
    assert tuning.bounds("craft").max_tool_rounds == 9
    assert Tuning().bounds("anvil") == TierBounds()
    with pytest.raises(ConfigurationError, match=r"tuning\.anvil"):
        Tuning.from_mapping({"anvil": {"rounds": 3}})


def test_every_tier_has_a_section_and_no_other_name_does():
    tuning = Tuning(tiers={"craft": TierBounds(max_tool_rounds=4)})
    assert tuple(tuning.tiers) == TIERS
    assert tuning.bounds("craft").max_tool_rounds == 4
    assert tuning.bounds("spark") == TierBounds()
    with pytest.raises(ValueError, match="unknown tier"):
        Tuning(tiers={"anvil": TierBounds()})
    with pytest.raises(KeyError):
        Tuning().bounds("anvil")


def test_tuning_stays_equal_and_hashable():
    assert Tuning() == Tuning.from_mapping({})
    assert hash(Tuning()) == hash(Tuning.from_mapping({}))
    assert Tuning.from_mapping({"spark": {"max_tool_rounds": 2}}) != Tuning()


def test_tuning_still_copies_pickles_and_converts():
    tuning = Tuning.from_mapping({"forge": {"max_tool_rounds": 5}})
    assert copy.deepcopy(tuning) == tuning
    assert pickle.loads(pickle.dumps(tuning)) == tuning
    assert dataclasses.replace(tuning) == tuning
    assert dataclasses.asdict(tuning)["tiers"]["forge"]["max_tool_rounds"] == 5


def test_the_classifier_and_spark_prompts_are_the_same_as_before(tmp_path):
    """The classifier's prompt, spark's prompt and spark's one-file refusal render exactly as
    the templates did before; only the tier names now come from
    `tiers.py`."""
    from logic.common.tool import NothingStarted
    from logic.workflows.spark import MORE_THAN_ONE_FILE, OneFileEdits, SparkAgent

    tiers = "\n".join(f"- {name}: {spec.classifier_hint}" for name, spec in TIER_SPECS.items())
    assert TaskClassifier(ScriptedChatModel([]))._system_prompt() == OLD_CLASSIFIER_SYSTEM.format(
        tiers=tiers)

    ws = Workspace.at(tmp_path)
    agent = SparkAgent(model=ScriptedChatModel([]), tools={}, workspace=ws,
                       events=RecordingEventSink(),
                       approval_gate=RecordingApprovalGate(default=True))
    assert agent.system_prompt() == OLD_SPARK_SYSTEM.format(workspace=ws.root)

    assert MORE_THAN_ONE_FILE == "this needs more than one file; switch to craft"
    (tmp_path / "a.py").write_text("x = 1\n")
    capped = OneFileEdits(lambda *a, **k: "ok")
    capped.changed.append("a.py")
    refusal = capped.precheck("b.py", workspace=ws)
    assert isinstance(refusal, NothingStarted)
    assert str(refusal) == (
        "Error: this needs more than one file; switch to craft. This spark turn has already "
        "changed a.py, and a spark turn changes one file. Say in your answer that the request "
        "needs the craft tier, and stop."
    )


#: `classifier._SYSTEM_PROMPT` as it was, verbatim.
OLD_CLASSIFIER_SYSTEM = 'You classify a software engineering request by how much work it needs.\n\nAnswer with JSON and nothing else: {{"tier": "<name>"}}\n\nTiers, from least to most effort:\n{tiers}\n\nGuidance:\n- Judge the work the request implies, not how politely or briefly it is worded.\n- "How does X work?", "what does this file do?", "fix this typo" -> spark.\n- "Add feature X", "fix this bug", "write tests for Y" -> craft.\n- "Restructure X", "design Y", "change how the system does Z", anything\n  spanning many files or requiring you to make significant design decisions\n  yourself -> forge.\n- A short follow-up inside an ongoing task ("yes, do that", "use the other\n  approach") is part of that task. Judge it by the work it continues.\n\nAnswer with the JSON object only.\n'

#: `workflows.spark._SYSTEM_PROMPT` as it was, verbatim.
OLD_SPARK_SYSTEM = 'You are AutoSE running in `spark` mode: the fast, lightweight tier.\n\nYou are working inside this workspace:\n  {workspace}\n\nUse it for the smallest kind of request — answering a question about the code,\nor making one small, self-contained change (a single line, one value or config\nsetting, a comment).\n\nHow to work:\n- Look before you answer. Use `search_files` and `find_files` to locate things,\n  and `read_file` to read them. Never describe code you have not read.\n- Prefer the file and git tools over `run_command`. Running a command\n  interrupts the user for approval, so reserve it for what nothing else can\n  tell you — a test run, an installed version. Repository state has its own\n  tools: `git_status`, `git_diff`, `git_log`.\n- If you change something, use `edit_file` with the exact text as it appears on\n  disk right now. Make the change in one call.\n- Answer in plain prose. Be specific and brief: name files as `path:line` so\n  they can be opened directly. Do not pad the answer with a summary of what you\n  are about to say, or a restatement of the question.\n- If you do not know, say so and say what you would need to find out.\n\nIf the request turns out to need real planning — several files, a new module,\na design decision, anything you cannot finish in one pass — do not attempt it.\nSay plainly that it needs the `craft` tier and why, in one or two\nsentences, and stop.\n'
