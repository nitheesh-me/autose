"""Differential tests for `logic.errors` against `AutoSEModel/Errors.lean` and
`AgentLoop/Malformed.lean`: what each typed error's constructor keeps (DR-009, DR-030, DR-039)."""

from __future__ import annotations

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.errors import (  # noqa: E402
    IterationBudgetExhausted,
    MalformedToolCallError,
    RunCancelled,
    StageExecutionError,
    TimeBudgetExhausted,
    WorkflowBoundExhausted,
)
from tests.model.conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=150, deadline=None)
TEXT = st.text(alphabet="ab :\n", max_size=6)
MAYBE = st.one_of(st.none(), TEXT)


def _given(**kwargs):
    """The keyword arguments that were drawn, so a default stays a default."""
    return {k: v for k, v in kwargs.items() if v is not None}


@mirrors("logic.errors.StageExecutionError.__init__")
@SETTINGS
@given(stage=TEXT, message=TEXT, recoverable=st.one_of(st.none(), st.booleans()))
def test_stage_error(model, stage, message, recoverable):
    exc = StageExecutionError(stage, message, **_given(recoverable=recoverable))
    assert model("errors_make", kind="stage", stage=stage, message=message,
                 **_given(recoverable=recoverable)) == {
        "text": str(exc), "stage": exc.stage, "detail": exc.detail,
        "recoverable": exc.recoverable}


@mirrors("logic.errors.WorkflowBoundExhausted.__init__")
@SETTINGS
@given(cls=st.sampled_from([WorkflowBoundExhausted, IterationBudgetExhausted,
                            TimeBudgetExhausted]),
       message=TEXT, stage=MAYBE, iterations=st.one_of(st.none(), st.integers(0, 9)))
def test_bound_exhausted(model, cls, message, stage, iterations):
    exc = cls(message, **_given(stage=stage, iterations=iterations))
    assert model("errors_make", kind="bound", message=message,
                 **_given(stage=stage, iterations=iterations)) == {
        "text": str(exc), "stage": exc.stage, "iterations": exc.iterations}


@mirrors("logic.errors.RunCancelled.__init__")
@SETTINGS
@given(message=TEXT, stage=MAYBE, reason=MAYBE)
def test_cancelled(model, message, stage, reason):
    exc = RunCancelled(message, **_given(stage=stage, reason=reason))
    assert model("errors_make", kind="cancelled", message=message,
                 **_given(stage=stage, reason=reason)) == {
        "text": str(exc), "stage": exc.stage, "reason": exc.reason}


@mirrors("logic.errors.MalformedToolCallError.__init__")
@SETTINGS
@given(message=TEXT, reason=MAYBE)
def test_malformed(model, message, reason):
    exc = MalformedToolCallError(message, **_given(reason=reason))
    assert model("errors_make", kind="malformed", message=message, **_given(reason=reason)) == {
        "text": str(exc), "reason": exc.reason}
