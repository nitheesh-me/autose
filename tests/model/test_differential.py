"""The Lean model and the Python agree on generated inputs.

Each test draws inputs with Hypothesis, runs them through the Python function and through its
Lean mirror (`autose-model`), and compares. A disagreement means the model no longer describes
the code, so a theorem about it would say nothing about AutoSE.
"""

from __future__ import annotations

import io
import urllib.error

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.errors import (  # noqa: E402
    InferenceError,
    MalformedToolCallError,
    ProviderContextLengthError,
    ProviderRateLimitError,
)
from logic.inference.ollama_chat import (  # noqa: E402
    OllamaChatModel,
    _NativeAccumulator,
    _RateLimitedInStream,
)
from logic.inference.openai_compatible import OpenAICompatibleChatModel  # noqa: E402
from logic.requirements import Requirement  # noqa: E402
from logic.tiers import ratchet  # noqa: E402
from logic.workflows.staged import _recheck  # noqa: E402
from logic.workflows.verdict import derive_verdict  # noqa: E402

from .conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=400, deadline=None)

TIER_STRINGS = st.sampled_from(["spark", "craft", "forge", "", "Craft", "huge", "SPARK "])


@mirrors("logic.tiers.ratchet")
@SETTINGS
@given(current=TIER_STRINGS, proposed=TIER_STRINGS)
def test_ratchet(model, current, proposed):
    # The model takes already-classified strings: Python strips and lower-cases first.
    expected = ratchet(current or None, proposed)
    assert model("ratchet", current=current, proposed=proposed.strip().lower()) == expected


STATUSES = ["Not Started", "Implemented", "In Progress", "Blocked", "Verified", "Failed",
            "Unverified"]
WORDS = st.sampled_from(["all", "good", "the", "plan", "execute", "design", "validate",
                         "execution", "Plan", "EXECUTE", "fix", "R2", "tests", "fail"])
LEDGER = st.lists(
    st.tuples(st.sampled_from(STATUSES), st.sampled_from(["a", "b"])), min_size=1, max_size=4
).map(lambda items: [Requirement(f"R{i + 1}", d, s) for i, (s, d) in enumerate(items)])
LINE = st.one_of(st.none(), st.tuples(st.booleans(), st.lists(WORDS, max_size=6)))
#: The stages a workflow can send work back to. A list without Execute (a `StagedWorkflow`
#: built with other stages) sends a request for a missing stage to the first one there is.
AVAILABLE = st.sampled_from([["plan", "execute"], ["design", "plan", "execute"],
                             ["design", "plan"], ["plan"]])


@mirrors("logic.workflows.verdict.derive_verdict")
@mirrors("logic.workflows.verdict._read_verdict_line")
@mirrors("logic.workflows.verdict._resolve_target")
@mirrors("logic.workflows.verdict.Verdict.describe")
@SETTINGS
@given(ledger=LEDGER, line=LINE, available=AVAILABLE)
def test_derive_verdict(model, ledger, line, available):
    report = "Checked things.\n"
    if line is not None:
        report += f"VERDICT: {'PASS' if line[0] else 'FAIL'} {' '.join(line[1])}\n"
    py = derive_verdict(report, ledger, available_targets=tuple(available))
    lean = model(
        "derive_verdict",
        ledger=[{"id": r.id, "description": r.description, "status": r.status} for r in ledger],
        line=None if line is None else {"passed": line[0], "words": line[1]},
        available=available,
    )
    assert lean["passed"] == py.passed
    assert lean["describe"] == py.describe()
    assert lean["overridden"] == py.overridden
    assert lean["unmet"] == list(py.unmet)
    assert " ".join(lean["reason"]) == py.reason
    if not py.passed:
        assert lean["target"] == py.target
        assert lean["unchecked_only"] == py.unchecked_only
        feedback = lean["feedback"]
        if isinstance(feedback, dict) and "stated" in feedback:
            assert " ".join(feedback["stated"]) == py.feedback
        elif isinstance(feedback, dict):
            expected = "These requirements are not verified: " + ", ".join(
                feedback["unmet_ids"]) + "."
            if feedback["said"]:
                expected += " The validator said: " + " ".join(feedback["said"])
            assert py.feedback == expected
        elif feedback == "rejected":
            assert py.feedback == "The validator rejected this attempt."
        else:
            assert "no readable 'VERDICT: PASS'" in py.feedback


def _report(line) -> str:
    report = "Checked things.\n"
    if line is not None:
        report += f"VERDICT: {'PASS' if line[0] else 'FAIL'} {' '.join(line[1])}\n"
    return report


@mirrors("logic.workflows.staged._recheck")
@SETTINGS
@given(ledger=LEDGER, line=LINE, available=AVAILABLE)
def test_recheck(model, ledger, line, available):
    py = _recheck(derive_verdict(_report(line), ledger, available_targets=tuple(available)))
    lean = model(
        "recheck",
        ledger=[{"id": r.id, "description": r.description, "status": r.status} for r in ledger],
        line=None if line is None else {"passed": line[0], "words": line[1]},
        available=available,
    )
    assert lean["target"] == py.target == "validate"
    assert lean["unmet"] == list(py.unmet)
    feedback = lean["feedback"]
    expected = ("The previous validation pass stopped before it confirmed these requirements: "
                + ", ".join(feedback["recheck_ids"]) + ". Run a check for each of them first.")
    if feedback["reason"]:
        expected += (" That pass also failed the work, saying: " + " ".join(feedback["reason"])
                     + ". If that describes a defect in the work, check whether the work"
                     " really has it, and fail the round on that ground only if it does.")
    assert py.feedback == expected


@mirrors("logic.common.tools.editing._plan_replacement")
@SETTINGS
@given(content=st.text(alphabet="}\n{a", max_size=12), old=st.text(alphabet="}\n{a", min_size=1,
                                                                    max_size=4))
def test_count(model, content, old):
    # `count` is str.count, kept to show what the old check saw (#15).
    assert model("count", content=content, old=old) == content.count(old)
    # `match_count` counts overlapping starts; the Python asks only whether a
    # second start exists, which is the same as match_count > 1.
    first = content.find(old)
    ambiguous = first != -1 and content.find(old, first + 1) != -1
    assert (model("match_count", content=content, old=old) > 1) == ambiguous


#: "rate_limit_exceeded" stands for a JSON body whose `code` is `rate_limit_exceeded` (#43).
HINTS = st.lists(st.sampled_from(["exceed", "context", "token", "length", "maximum", "num_ctx",
                                  "too long", "tool call", "in call to tool", "rate limit", "rate_limit_exceeded"]),
                 max_size=3, unique=True)
CODES = st.sampled_from([400, 401, 413, 422, 429, 500, 502, 503])


def error_body(hints: list[str]) -> str:
    """The body for *hints*: plain words, or, with the rate-limit code, a JSON error body."""
    words = " ".join(h for h in hints if h != "rate_limit_exceeded") or "error"
    if "rate_limit_exceeded" not in hints:
        return words
    import json

    return json.dumps({"error": {"code": "rate_limit_exceeded", "message": words}})


def lean_hints(hints: list[str]) -> list[str]:
    """The hints the body holds: the code's own text holds "exceed" too."""
    return hints + (["exceed"] if "rate_limit_exceeded" in hints and "exceed" not in hints else [])


def _classify(raise_for, code, hints):
    body = error_body(hints).encode()
    exc = urllib.error.HTTPError("http://x", code, "", {}, io.BytesIO(body))  # type: ignore[arg-type]
    try:
        raise_for(exc)
    except MalformedToolCallError:
        return "AutoSE.Retry.Classified.malformedToolCall"
    except ProviderContextLengthError:
        return "AutoSE.Retry.Classified.contextOverflow"
    except ProviderRateLimitError:
        return "AutoSE.Retry.Classified.perMinuteLimit"
    return "AutoSE.Retry.Classified.other"


@mirrors("logic.inference.ollama_chat.OllamaChatModel._raise_for_http_error")
@SETTINGS
@given(code=CODES, hints=HINTS)
def test_classify_ollama(model, code, hints):
    assert model("classify_ollama", code=code, hints=lean_hints(hints)) == _classify(
        OllamaChatModel._raise_for_http_error, code, hints)


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._raise_for_http_error")
@SETTINGS
@given(code=CODES, hints=HINTS)
def test_classify_openai(model, code, hints):
    assert model("classify_openai", code=code, hints=lean_hints(hints)) == _classify(
        OpenAICompatibleChatModel._raise_for_http_error, code, hints)


@mirrors("logic.inference.ollama_chat._NativeAccumulator.absorb")
@SETTINGS
@given(hints=HINTS.filter(lambda h: "rate_limit_exceeded" not in h))
def test_classify_in_stream(model, hints):
    """`classifyInStream`: Ollama's `{"error": …}` line inside a stream (#43)."""
    try:
        _NativeAccumulator().absorb({"error": " ".join(hints) or "error"})
        py = "none"
    except MalformedToolCallError:
        py = "AutoSE.Retry.Classified.malformedToolCall"
    except ProviderContextLengthError:
        py = "AutoSE.Retry.Classified.contextOverflow"
    except _RateLimitedInStream:
        py = "AutoSE.Retry.Classified.rateLimited"
    except InferenceError:
        py = "AutoSE.Retry.Classified.other"
    assert model("classify_in_stream", hints=hints) == py


def _staged_run(tmp_path, budget, obs):
    """craft with Validate put back, one model call per stage, each advancing a fake clock by
    its duration; a failing pass sends the work back to Execute. The outcome's stop reason and
    how many stage calls were made ("out" when the script runs out first)."""
    from logic.common.events import RecordingEventSink
    from logic.common.workspace import Workspace
    from logic.inference.types import CompletionResult, Usage
    from logic.tiers import CRAFT
    from logic.workflows import WorkflowRequest
    from logic.workflows.staged import StagedWorkflow, WorkflowBounds
    from logic.workflows.stages import EXECUTE, PLAN, VALIDATE
    from tests.support.fakes import RecordingApprovalGate, ScriptedChatModel

    ledger = "\n\n## REQUIREMENTS STATUS\n- R1 [{}] — Requirement R1 — Evidence: src/r1.py"
    texts = {"PLAN": "The plan." + ledger.format("Not Started").split(" — Evidence")[0],
             "EXECUTE": "Did it." + ledger.format("Implemented")}
    now = [0.0]
    replies = list(obs)

    class Timed(ScriptedChatModel):
        def _next(self, messages, tools, max_output_tokens, reasoning_effort=None):
            self.requests.append({})
            if not replies:
                raise _OutOfScript
            duration, passed = replies.pop(0)
            now[0] += duration
            stage = next(name for name in ("PLAN", "EXECUTE", "VALIDATE")
                         if f"You are the {name} stage" in str(messages[1]["content"]))
            text = texts.get(stage) or ("Checked." + ledger.format("Verified" if passed else "Failed")
                                        + ("\n\nVERDICT: PASS" if passed else "\n\nVERDICT: FAIL execute — no"))
            return CompletionResult(content=text, finish_reason="stop", usage=Usage())

    model = Timed([])
    bounds = WorkflowBounds(time_budget_seconds=float(budget) if budget is not None else -1.0)
    request = WorkflowRequest(prompt="add a retry helper", workspace=Workspace.at(tmp_path),
                              model=model, events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True))
    try:
        outcome = StagedWorkflow(CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=bounds,
                                 clock=lambda: now[0]).run(request)
    except _OutOfScript:
        return {"outcome": "out"}
    return {"outcome": outcome.stop_reason, "stages": len(model.requests)}


class _OutOfScript(Exception):
    pass


@mirrors("logic.workflows.staged.StagedWorkflow.stream")
@mirrors("logic.workflows.staged.StagedWorkflow._check_time")
@SETTINGS
# `duration_limit` reads 0 as unlimited; the model takes the normalised budget.
@given(budget=st.one_of(st.none(), st.integers(1, 40)),
       obs=st.lists(st.tuples(st.integers(0, 15), st.booleans()), min_size=1, max_size=8))
@example(budget=600, obs=[(10, False), (10, False), (3600, True)])
@example(budget=20, obs=[(10, False), (10, False), (5, True)])
def test_staged_run_time_budget(model, tmp_path_factory, budget, obs):
    """#4: the run's outcome under a time budget, with the budget checked when each stage
    returns as well as at the top of each stage."""
    py = _staged_run(tmp_path_factory.mktemp("ws"), budget, obs)
    lean = model("staged_run", budget=budget, obs=[{"duration": d, "passed": p} for d, p in obs])
    assert lean["outcome"] == py["outcome"]
    if py["outcome"] != "out":
        assert lean["stages"] == py["stages"]


def _staged_checks_run(tmp_path, obs):
    """craft with Validate, one model call per stage. A Validate reply passes, fails, or checks
    nothing (R1 `Unverified` under `VERDICT: FAIL execute — returns None`), and writes the named
    check scripts in the scratch folder. For each Validate call: the earlier checks put back for
    it, and whether it was told the reason a pass that checked nothing gave."""
    from logic.common.events import RecordingEventSink
    from logic.common.workspace import Workspace
    from logic.inference.types import CompletionResult, Usage
    from logic.tiers import CRAFT
    from logic.workflows import WorkflowRequest
    from logic.workflows.staged import EARLIER_CHECK_PREFIX, StagedWorkflow
    from logic.workflows.stages import EXECUTE, PLAN, VALIDATE, VALIDATE_SCRATCH_DIRECTORY
    from tests.support.fakes import RecordingApprovalGate, ScriptedChatModel

    ledger = "\n\n## REQUIREMENTS STATUS\n- R1 [{}] — Requirement R1 — Evidence: src/r1.py"
    texts = {"PLAN": "The plan." + ledger.format("Not Started").split(" — Evidence")[0],
             "EXECUTE": "Did it." + ledger.format("Implemented")}
    verdicts = {"pass": ("Verified", "VERDICT: PASS"), "fail": ("Failed", "VERDICT: FAIL execute — no"),
                "unchecked": ("Unverified", "VERDICT: FAIL execute — returns None")}
    replies = list(obs)
    scratch = tmp_path / VALIDATE_SCRATCH_DIRECTORY
    seen = []
    stages = []

    class Checking(ScriptedChatModel):
        def _next(self, messages, tools, max_output_tokens, reasoning_effort=None):
            if not replies:
                raise _OutOfScript
            stage = next(name for name in ("PLAN", "EXECUTE", "VALIDATE")
                         if f"You are the {name} stage" in str(messages[1]["content"]))
            stages.append(stage.lower())
            if stage == "VALIDATE":
                kind, wrote = replies.pop(0)
                put_back = sorted(p.name[len(EARLIER_CHECK_PREFIX):]
                                  for p in scratch.glob(EARLIER_CHECK_PREFIX + "*"))
                sent_back = str(messages).split("# Why this was sent back")
                told = len(sent_back) > 1 and "returns None" in sent_back[1]
                seen.append({"checks": put_back, "told_reason": told})
                scratch.mkdir(exist_ok=True)
                for name in wrote:
                    (scratch / name).write_text("print(1)\n", encoding="utf-8")
                status, line = verdicts[kind]
                text = "Checked." + ledger.format(status) + "\n\n" + line
            else:
                text = texts[stage]
            return CompletionResult(content=text, finish_reason="stop", usage=Usage())

    request = WorkflowRequest(prompt="add a retry helper", workspace=Workspace.at(tmp_path),
                              model=Checking([]), events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True))
    try:
        outcome = StagedWorkflow(CRAFT, (PLAN, EXECUTE, VALIDATE)).run(request)
    except _OutOfScript:
        return {"outcome": "out", "validate": seen, "stages": stages}
    return {"outcome": outcome.stop_reason, "validate": seen, "stages": stages}


@mirrors("logic.workflows.staged.StagedWorkflow.stream")
@mirrors("logic.workflows.staged._restore_checks")
@mirrors("logic.workflows.staged._recheck")
@SETTINGS
@given(obs=st.lists(st.tuples(st.sampled_from(["pass", "fail", "unchecked"]),
                              st.lists(st.sampled_from(["check_a.py", "check_b.py", "t.sh"]),
                                       unique=True, max_size=2).map(sorted)),
                    min_size=1, max_size=5))
@example(obs=[("unchecked", ["check_a.py"]), ("fail", ["check_b.py"]), ("pass", [])])
def test_staged_run_checks_and_recheck(model, tmp_path_factory, obs):
    """DR-068.c4 and c6: each Validate pass gets back the check scripts earlier passes kept,
    and a pass run again after one that checked nothing is told that pass's reason."""
    py = _staged_checks_run(tmp_path_factory.mktemp("ws"), obs)
    # The model's oracle has a step for every stage: Plan and Execute first, Execute after a
    # failing pass and after a second pass in a row that checked nothing.
    steps: list[dict] = [{}, {}]
    rechecked = False
    for kind, wrote in obs:
        steps.append({"passed": kind == "pass", "unchecked": kind == "unchecked", "wrote": wrote})
        if kind == "pass":
            break
        if kind == "unchecked" and not rechecked:
            rechecked = True
        else:
            rechecked = False
            steps.append({})
    lean = model("staged_checks_run", obs=steps)
    assert lean["outcome"] == py["outcome"]
    # Every stage the code ran, the model ran, in order: Execute too. When the script runs out,
    # the code's last call raises before it is recorded, where the model ran that stage on a
    # filler step.
    if py["outcome"] == "out":
        assert lean["stages"][: len(py["stages"])] == py["stages"]
        assert len(lean["stages"]) - len(py["stages"]) <= 1
    else:
        assert lean["stages"] == py["stages"]
    assert [{"checks": sorted(v["checks"]), "told_reason": v["told_reason"]}
            for v in lean["validate"]] == py["validate"]


@mirrors("logic.workflows.staged._StageStop.requested")
@mirrors("logic.workflows.staged._StageStop.cause")
@SETTINGS
@given(person=st.booleans(), expired=st.booleans(), reason=st.sampled_from(["", "ctrl-c"]))
def test_stage_stop(model, person, expired, reason):
    """#4: a stage's stop reads as requested when the person asked or the budget ran out; a
    person's stop wins, with its own reason."""
    from logic.common.cancel import CancelToken
    from logic.workflows.staged import TIME_BUDGET_REASON, _StageStop

    parent = CancelToken()
    if person:
        parent.request(reason)
    stop = _StageStop(parent, lambda: expired)
    lean = model("stage_stop", person=person, expired=expired)
    # Read from the Python side: a stop with no budget cause is the person's.
    py = "" if not stop.requested else (stop.cause or "person")
    assert py == lean
    assert stop.reason == (reason if person else TIME_BUDGET_REASON if expired else "")


@mirrors("logic.tiers.is_tier")
@mirrors("logic.tiers.normalise_tier")
@mirrors("logic.tiers.describe_tier")
@SETTINGS
@given(value=st.one_of(TIER_STRINGS, st.text(st.sampled_from(list("sparkcfoge \tSPARK\u212a\xa0\x1c\u0130")),
                                              max_size=8)))
def test_tier_strings(model, value):
    from logic.tiers import describe_tier, is_tier, normalise_tier

    assert model("tier_str", value=value) == {
        "is_tier": is_tier(value), "normalised": normalise_tier(value),
        "described": describe_tier(value)}


@mirrors("logic.tiers.TierSpec.rank")
@mirrors("logic.tiers.TierSpec.is_multi_stage")
@mirrors("logic.tiers.TIER_RANK")
def test_tier_specs(model):
    from logic.tiers import TIER_RANK, TIER_SPECS

    assert dict(TIER_RANK) == {s["name"]: s["rank"] for s in model("tier_specs")}
    assert model("tier_specs") == [{"name": name, "rank": spec.rank,
                                    "multi": spec.is_multi_stage}
                                   for name, spec in TIER_SPECS.items()]
