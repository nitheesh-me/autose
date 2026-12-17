"""The Lean model of when Execute may finish (`spec/AutoSEModel/AgentLoop/SelfCheck.lean`) and the
Python agree (DR-087, and DR-070's rewrite)."""

from __future__ import annotations

import itertools

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common import agent as A  # noqa: E402
from logic.errors import MalformedToolCallError  # noqa: E402
from logic.inference.openai_compatible import raise_for_unparsed_tool_call  # noqa: E402

from .conftest import mirrors  # noqa: E402

FACTS = ("code_changed", "unchecked", "failed", "satisfied", "denied", "gave_up")
REWRITE = ("requires_changes", "write_failed", "offered", "can_write", "stopped")


@mirrors("logic.common.agent._self_check_cause")
def test_self_check_cause(model):
    """Every combination of what the loop knows, on both sides of the limit."""
    for values in itertools.product([False, True], repeat=len(FACTS)):
        for rounds, limit in ((0, 0), (0, 6), (5, 6), (6, 6), (7, 6)):
            given_ = dict(zip(FACTS, values, strict=True), rounds=rounds, limit=limit)
            assert model("self_check_cause", **given_) == A._self_check_cause(**given_), given_


@mirrors("logic.common.agent._MAX_SELF_CHECK_ROUNDS")
def test_self_check_limit(model):
    assert model("self_check_limit") == A._MAX_SELF_CHECK_ROUNDS


@mirrors("logic.common.agent.BaseAgent._without_unproven_claims")
@pytest.mark.parametrize("unchecked", [False, True])
@pytest.mark.parametrize("failed", [False, True])
@pytest.mark.parametrize("answer", ["- R1 [Implemented] done", "- R1 [In Progress] half"])
def test_unproven_claims(model, unchecked, failed, answer):
    kept = model("self_check_keeps_claim", unchecked=unchecked, failed=failed)
    said = A.BaseAgent._without_unproven_claims(
        answer, ["a.py"] if unchecked else [], ("pytest", "1 failed") if failed else None)
    if kept or "[Implemented]" not in answer:
        assert said == answer
    else:
        assert "[Implemented]" not in said and "[In Progress]" in said


@mirrors("logic.common.agent._offers_rewrite")
def test_offers_rewrite(model):
    for values in itertools.product([False, True], repeat=len(REWRITE)):
        given_ = dict(zip(REWRITE, values, strict=True))
        assert model("offers_rewrite", **given_) == A._offers_rewrite(**given_), given_


WORDS = st.lists(st.sampled_from(["xml syntax error", "tool call", "parsing tool", "parse tool",
                                  "in call to tool", "rate limit", "context", "nope"]),
                 max_size=3, unique=True)


@mirrors("logic.inference.openai_compatible.raise_for_unparsed_tool_call")
@settings(max_examples=200, deadline=None)
@given(words=WORDS)
def test_unparsed_tool_call(model, words):
    try:
        raise_for_unparsed_tool_call("; ".join(words))
        raised = False
    except MalformedToolCallError:
        raised = True
    assert model("unparsed_tool_call", hints=words) == raised
