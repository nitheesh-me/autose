"""The Lean mirrors of five small parts of the loop agree with the Python.

Each test draws inputs with Hypothesis, runs them through the Python and through the Lean mirror
(`autose-model`'s `cheap_*` cases, `spec/AutoSEModel/Context/CheapJson.lean`), and compares:

* the omission notice `ContextBudget._fit` puts in front of the request (DR-004.c16,
  `AutoSE.Context.fitNoticed`), with the notice's size as a cost per notice;
* what `Session._record` keeps for display and what it stores (DR-004.c14,
  `AutoSE.AgentLoop.recordTurn`);
* `_wait`, with the clock and the cancel flag as oracles (DR-030.c24,
  `AutoSE.Pipeline.Wait.wait`);
* rich's `cell_len` on the test alphabet, `_clip_at_word` and the reason row under a discarded
  reply (DR-039.c10, `AutoSE.AgentLoop.Clip`);
* the `tool_call_malformed` event `BaseAgent._iterate` emits (DR-039.c12,
  `AutoSE.AgentLoop.Malformed.emitted`).

Not differentially tested, and why: `_fit`'s window-cache branch (`_window_start`), which the
model does not mirror; each test here makes a fresh `ContextBudget`, so every fit is a first fit.
"""

from __future__ import annotations

import math
import types

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402
from rich.cells import cell_len  # noqa: E402
from rich.console import Console  # noqa: E402

from logic.common import context as context_module  # noqa: E402
from logic.common.context import EVICTION_REFILL_FRACTION, ContextBudget  # noqa: E402
from logic.common.events import Event  # noqa: E402
from logic.common.memory import SessionMemory  # noqa: E402
from logic.common.tools import catalog_subset  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.errors import ContextBudgetError, MalformedToolCallError  # noqa: E402
from logic.inference.types import CompletionResult, Usage  # noqa: E402
from logic.session import Session, Turn  # noqa: E402
from logic.workflows import staged  # noqa: E402
from tui.activity import ActivityIndicator, _clip_at_word  # noqa: E402

from .conftest import mirrors  # noqa: E402
from .test_differential_agentloop import _Agent, _Fake, _Sink  # noqa: E402
from .test_differential_context import _fit_case  # noqa: E402

SETTINGS = settings(max_examples=300, deadline=None)


# -- DR-004.c16: the omission notice -------------------------------------------------------


class _NoticeEstimator:
    """Additive, like `_SizeEstimator`, plus a cost for the notice in front of a message."""

    def __init__(self, cost_general: int, cost_rounds: int) -> None:
        self.costs = {context_module._OMISSION_NOTICE: cost_general,
                      context_module._ROUNDS_OMISSION_NOTICE: cost_rounds}

    def _one(self, m: dict) -> int:
        content = m.get("content")
        extra = next((c for n, c in self.costs.items()
                      if isinstance(content, str) and content.startswith(n)), 0)
        return m["size"] + extra

    def estimate(self, messages):
        if isinstance(messages, dict):
            messages = [messages]
        return sum(self._one(m) for m in messages)


def _notice_of(messages: list[dict]) -> str | None:
    for m in messages:
        content = m.get("content")
        if not isinstance(content, str):
            continue
        if content.startswith(context_module._ROUNDS_OMISSION_NOTICE):
            return "rounds"
        if content.startswith(context_module._OMISSION_NOTICE):
            return "general"
    return None


_HISTORY_KEPT = (
    [{"role": "system", "size": 1, "label": "m0", "content": "m0"},
     {"role": "user", "size": 3, "label": "m1", "content": "m1"},
     {"role": "assistant", "size": 3, "label": "m2", "content": "m2"},
     {"role": "user", "size": 4, "label": "m3", "content": "m3"},
     {"role": "assistant", "size": 1, "label": "m4", "content": "m4"},
     {"role": "tool", "size": 40, "label": "m5", "content": "m5"},
     {"role": "assistant", "size": 1, "label": "m6", "content": "m6"},
     {"role": "tool", "size": 3, "label": "m7", "content": "m7"}],
    3, 30,
)


@mirrors("logic.common.context.ContextBudget._fit")
@SETTINGS
@given(case=_fit_case(), cost_general=st.integers(0, 30), cost_rounds=st.integers(0, 30))
# #81: the huge round is dropped, the history is kept whole: the rounds-only notice.
@example(case=_HISTORY_KEPT, cost_general=2, cost_rounds=2)
def test_fit_notice(model, case, cost_general, cost_rounds):
    messages, request_index, budget = case
    target = max(1, math.floor(budget * EVICTION_REFILL_FRACTION))
    fitter = ContextBudget(
        context_limit=10_000, reserved_output_tokens=0, safety_factor=1.0,
        estimator=_NoticeEstimator(cost_general, cost_rounds),
    )
    try:
        out = fitter._fit(messages, budget, request_index)
        py = {"labels": [m["label"] for m in out], "notice": _notice_of(out)}
    except ContextBudgetError:
        py = None
    lean = model(
        "cheap_fit_noticed",
        messages=[{k: m[k] for k in ("role", "size", "label")} for m in messages],
        request_index=request_index, budget=budget, target=target,
        cost_general=cost_general, cost_rounds=cost_rounds,
    )
    assert lean == py


# -- DR-004.c14: the answer shown is the turn's -------------------------------------------


@mirrors("logic.session.Session._record")
@SETTINGS
@given(turns=st.lists(st.tuples(st.sampled_from(["p", "a question"]),
                                st.text(alphabet="ab \n…", max_size=12), st.booleans()),
                      max_size=5),
       max_exchange=st.none() | st.integers(-1, 6), max_verbatim=st.none() | st.integers(-1, 3))
def test_record_shows_the_whole_answer(model, turns, max_exchange, max_verbatim):
    stub = types.SimpleNamespace(
        _turns=[], _usage=Usage(), persist=lambda: None,
        _memory=SessionMemory(max_verbatim=max_verbatim, max_exchange_chars=max_exchange),
        _emit=lambda kind, message="", **data: None,
    )
    for prompt, answer, succeeded in turns:
        Session._record(stub, Turn(prompt=prompt, answer=answer, tier="spark",  # type: ignore[arg-type]
                                   stop_reason="completed" if succeeded else "cancelled"))
    lean = model("cheap_record_turns",
                 turns=[{"prompt": p, "answer": a, "succeeded": ok} for p, a, ok in turns],
                 max_exchange=max_exchange, max_verbatim=max_verbatim)
    assert lean["shown"] == [t.answer for t in stub._turns]
    assert lean["exchanges"] == [[e.prompt, e.answer] for e in stub._memory.exchanges]


# -- DR-030.c24: the wait before a retry ---------------------------------------------------


class _OutOfOracle(Exception):
    pass


class _Clock:
    """`time` for `_wait`: the first reading is the start; then each check reads the cancel flag
    and, when it is false, the clock."""

    def __init__(self, start: int, checks: list[tuple[bool, int]]) -> None:
        self.start, self.checks = start, checks
        self.started, self.at, self.saw_stop = False, 0, False
        self.sleeps: list[int] = []

    @property
    def requested(self) -> bool:
        if self.at >= len(self.checks):
            raise _OutOfOracle
        self.saw_stop = self.checks[self.at][0]
        return self.saw_stop

    def monotonic(self) -> int:
        if not self.started:
            self.started = True
            return self.start
        now = self.checks[self.at][1]
        self.at += 1
        return now

    def sleep(self, seconds: int) -> None:
        self.sleeps.append(seconds)


@mirrors("logic.workflows.staged._wait")
@SETTINGS
@given(start=st.integers(0, 1000), seconds=st.integers(0, 400),
       checks=st.lists(st.tuples(st.booleans(), st.integers(0, 1500)), max_size=12))
@example(start=0, seconds=60_000,
         checks=[(False, 0), (False, 50), (False, 100), (False, 150), (True, 200)])
def test_wait(model, start, seconds, checks):
    # Time in milliseconds, so the slice is 50 and the arithmetic is exact.
    clock = _Clock(start, checks)
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(staged, "time", clock)
        patch.setattr(staged, "_WAIT_SLICE_SECONDS", 50)
        try:
            staged._wait(clock, seconds)  # type: ignore[arg-type]
            end = "stopped" if clock.saw_stop else "elapsed"
        except _OutOfOracle:
            end = "unknown"
    lean = model("cheap_wait", slice=50, start=start, seconds=seconds,
                 checks=[[s, t] for s, t in checks])
    assert lean == {"sleeps": clock.sleeps, "end": end}


# -- DR-039.c10: the reason row ------------------------------------------------------------

#: Characters whose cell width the model's table (`AutoSE.AgentLoop.Clip.charCells`) knows:
#: narrow, wide, zero-width, the joiner, VS16 and narrow-to-wide characters.
_ALPHABET = "ab ,;:é…中文👍😀❤#́‍️"
_TEXT = st.text(alphabet=_ALPHABET, max_size=40)
_WORDS = st.lists(st.text(alphabet=_ALPHABET.replace(" ", ""), min_size=1, max_size=12),
                  min_size=1, max_size=8).map(" ".join)


@SETTINGS
@given(text=_TEXT)
def test_cell_len(model, text):
    """The model's cell width is rich's, on the test alphabet."""
    assert model("cheap_cells", text=text) == cell_len(text)


@mirrors("tui.activity._clip_at_word")
@SETTINGS
@given(text=st.one_of(_TEXT, _WORDS), width=st.integers(1, 30))
def test_clip_at_word(model, text, width):
    assert model("cheap_clip", text=text, width=width) == _clip_at_word(text, width)


@mirrors("tui.activity.ActivityIndicator._on_tool_call_malformed")
@SETTINGS
@given(why=_WORDS, in_reason=st.booleans(), pad=st.sampled_from(["", " ", "\t ", "\n"]),
       console_width=st.integers(1, 60))
@example(why="unexpected token in the reply", in_reason=False, pad="", console_width=7)
def test_reason_row(model, why, in_reason, pad, console_width):
    """The row shows the event's reason when it has one, otherwise the runtime's error (the
    event's message), whitespace folded, cut to the row."""
    reason, message = (pad + why + pad, "the runtime's error") if in_reason else (pad, pad + why)
    indicator = ActivityIndicator(Console(width=console_width, color_system=None))
    printed = []
    indicator._print_above = printed.append  # type: ignore[method-assign]
    indicator.emit(Event("tool_call_malformed", message, {"attempt": 1, "reason": reason}))
    lean = model("cheap_reason_row", console_width=console_width, reason=reason, message=message)
    # The warning, then the reason row, unless the terminal is too narrow for one (#208).
    assert lean == (printed[1].plain if len(printed) > 1 else "")


# -- DR-039.c12: the event carries the reason ----------------------------------------------

_MESSAGE = st.text(alphabet="ab. \n\t\x0b\x1c\x85\xa0 　", max_size=300)


@mirrors("logic.common.agent.BaseAgent._iterate")
@mirrors("logic.errors.MalformedToolCallError")
@SETTINGS
@given(message=_MESSAGE, reason=st.none() | st.sampled_from(["", "kept repeating itself", "x"]))
def test_malformed_event(model, tmp_path_factory, message, reason):
    exc = (MalformedToolCallError(message) if reason is None
           else MalformedToolCallError(message, reason=reason))
    fake, sink = _Fake([exc, CompletionResult(content="Answer.", finish_reason="stop")]), _Sink()
    agent = _Agent(model=fake, tools=catalog_subset("read_file"),
                   workspace=Workspace(tmp_path_factory.mktemp("ws")), events=sink)
    agent.run("do it")
    (event,) = [e for e in sink.events if e.type == "tool_call_malformed"]
    args = {"message": message, "stage": event.data["stage"], "round": event.data["round"],
            "attempt": event.data["attempt"]}
    if reason is not None:
        args["reason"] = reason
    lean = model("cheap_malformed", **args)
    assert lean == {"message": event.message, "stage": event.data["stage"],
                    "round": event.data["round"], "attempt": event.data["attempt"],
                    "reason": event.data["reason"]}
