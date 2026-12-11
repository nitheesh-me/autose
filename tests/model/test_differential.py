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
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common.allowances import _pattern_from  # noqa: E402
from logic.errors import MalformedToolCallError, ProviderContextLengthError  # noqa: E402
from logic.inference.ollama_chat import OllamaChatModel  # noqa: E402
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
AVAILABLE = st.sampled_from([["plan", "execute"], ["design", "plan", "execute"]])


@mirrors("logic.workflows.verdict.derive_verdict")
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


PROGRAMS = st.sampled_from(["git", "gh", "npm", "uv", "python", "python3.12", "/usr/bin/python3",
                            "node", "rm", "sudo", "!", "coproc", "(git", "pytest", "ls", "make",
                            "docker", "cargo", "go", "nix", "poetry"])
ARGS = st.sampled_from(["status", "push", "run", "repo", "view", "delete", "-m", "pip",
                        "install", "pytest", "test", "-c", "--version", "rm", "-rf", ".", "exec",
                        "api", "foreach", "submodule", "tool", "shell", "x"])


@mirrors("logic.common.allowances._pattern_from")
@SETTINGS
@given(words=st.tuples(PROGRAMS, st.lists(ARGS, max_size=5)).map(lambda t: [t[0], *t[1]]))
def test_pattern_from(model, words):
    py, _reason = _pattern_from(words)
    assert model("pattern_from", words=words) == py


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


HINTS = st.lists(st.sampled_from(["exceed", "context", "token", "length", "maximum", "num_ctx",
                                  "too long", "tool call", "rate limit"]), max_size=3, unique=True)
CODES = st.sampled_from([400, 401, 413, 422, 429, 500, 502, 503])


def _classify(raise_for, code, hints):
    body = (" ".join(hints) or "error").encode()
    exc = urllib.error.HTTPError("http://x", code, "", {}, io.BytesIO(body))  # type: ignore[arg-type]
    try:
        raise_for(exc)
    except MalformedToolCallError:
        return "AutoSE.Retry.Classified.malformedToolCall"
    except ProviderContextLengthError:
        return "AutoSE.Retry.Classified.contextOverflow"
    return "AutoSE.Retry.Classified.other"


@mirrors("logic.inference.ollama_chat.OllamaChatModel._raise_for_http_error")
@SETTINGS
@given(code=CODES, hints=HINTS)
def test_classify_ollama(model, code, hints):
    assert model("classify_ollama", code=code, hints=hints) == _classify(
        OllamaChatModel._raise_for_http_error, code, hints)


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._raise_for_http_error")
@SETTINGS
@given(code=CODES, hints=HINTS)
def test_classify_openai(model, code, hints):
    assert model("classify_openai", code=code, hints=hints) == _classify(
        OpenAICompatibleChatModel._raise_for_http_error, code, hints)
