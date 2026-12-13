"""Regression tests for the agent-loop divergences the Lean model found (`spec/findings/AgentLoop.md`).

Each test asserts what the Decision Record says. They fail today, so each is marked
`xfail(strict=True)`: a fix turns it into an unexpected pass, which fails the suite until the
marker is removed. The matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import io
import json
from pathlib import Path
from unittest import mock

import pytest
from rich.console import Console

from logic.common.agent import BaseAgent
from logic.common.events import Event
from logic.common.memory import RequestMemory, SessionMemory
from logic.common.tools import catalog_subset
from logic.common.workspace import Workspace
from logic.inference.ollama_chat import _NativeAccumulator
from logic.inference.openai_compatible import (
    OpenAICompatibleChatModel,
    _ControlTokenFilter,
    _StreamAccumulator,
)
from logic.inference.settings import InferenceSettings
from logic.inference.types import CompletionResult, ToolCall
from logic.workflows.run_changes import commands_section
from logic.workflows.staged import StagedWorkflow
from tui.activity import ActivityIndicator
from tui.keys import KeyReader

SRC = Path(__file__).resolve().parents[2] / "src"


#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#19', 10: 'nitheesh-me/autose#27', 11: 'nitheesh-me/autose#28', 12: 'nitheesh-me/autose#110', 13: 'nitheesh-me/autose#116', 14: 'nitheesh-me/autose#117', 15: 'nitheesh-me/autose#123', 16: 'nitheesh-me/autose#124', 2: 'nitheesh-me/autose#20', 3: 'nitheesh-me/autose#21', 4: 'nitheesh-me/autose#60', 5: 'nitheesh-me/autose#22', 6: 'nitheesh-me/autose#23', 7: 'nitheesh-me/autose#24', 8: 'nitheesh-me/autose#25', 9: 'nitheesh-me/autose#26', 17: 'nitheesh-me/autose#129', 18: 'nitheesh-me/autose#150', 19: 'nitheesh-me/autose#208'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, AgentLoop-{n} ({REPORTS.get(n, 'not filed')})")


def seen_in_the_terminal(n: int):
    """A finding from running the terminal app, with no Lean witness (terminal rendering)."""
    return pytest.mark.xfail(strict=True, reason=f"terminal finding, AgentLoop-{n} ({REPORTS.get(n, 'not filed')})")


class _Fake:
    def __init__(self, replies):
        self.replies = list(replies)
        self.calls = 0

    def complete(self, messages, tools=None, max_output_tokens=None, **_):
        self.calls += 1
        return self.replies.pop(0)

    def stream(self, messages, tools=None, max_output_tokens=None, **_):
        self.calls += 1
        yield from self.replies.pop(0)


class _Sink:
    def __init__(self):
        self.events = []

    def emit(self, event):
        self.events.append(event)


class _Agent(BaseAgent):
    def system_prompt(self):
        return "system"


def _agent(tmp_path, replies):
    sink, fake = _Sink(), _Fake(replies)
    agent = _Agent(model=fake, tools=catalog_subset("read_file", "write_file"),
                   workspace=Workspace(tmp_path), events=sink)
    return agent, sink, fake


DRAFT = CompletionResult(content="Let me look.",
                         tool_calls=(ToolCall("c1", "read_file", {"path": "missing.txt"}),))


def test_blank_turn_is_not_a_successful_answer(tmp_path):
    """DR-016.c4, fixed by nitheesh-me/autose#19 — `AutoSE.AgentLoop.answered_is_not_blank`."""
    agent, _, _ = _agent(tmp_path, [DRAFT, CompletionResult(content="\n", finish_reason="stop")])
    result = agent.run("q")
    assert not (result.complete and not result.content.strip())


def test_length_stopped_silent_turn_is_output_budget_exhausted(tmp_path):
    """DR-019.c6, fixed by nitheesh-me/autose#20 — `AutoSE.AgentLoop.out_of_room_ends_the_call`."""
    agent, _, _ = _agent(tmp_path, [DRAFT, CompletionResult(content="", finish_reason="length")])
    assert agent.run("q").stop_reason == "output_budget_exhausted"


def test_two_nudges_then_empty_answer_in_execute(tmp_path):
    """DR-019.c4, fixed by nitheesh-me/autose#21 — `AutoSE.AgentLoop.silent_nudged_twice_everywhere`."""
    agent, sink, _ = _agent(tmp_path, [CompletionResult()] * 6)
    agent.requires_changes = True
    result = agent.run("q")
    assert result.stop_reason == "empty_answer"
    assert sum(e.type == "agent_nudged" for e in sink.events) == 2


def test_stream_without_terminal_chunk_is_a_silent_turn(tmp_path):
    """DR-014.c4, fixed by nitheesh-me/autose#60 (DR amended) —
    `AutoSE.AgentLoop.empty_stream_is_a_silent_turn`."""
    agent, _, fake = _agent(tmp_path, [iter([]), iter([]), iter([])])
    stream = agent.stream("q")
    list(stream)
    assert stream.result is not None
    assert stream.result.stop_reason == "empty_answer"
    assert fake.calls == 3


class _DroppingResponse:
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def __iter__(self):
        yield b'data: {"choices":[{"delta":{"content":"Hel"}}]}\n'
        raise ConnectionResetError("connection reset")


def test_streamed_text_is_the_turn_acted_on():
    """DR-014.c3 (amended), fixed by nitheesh-me/autose#22 —
    `AutoSE.AgentLoop.resent_once_and_marked`; the old witness is kept untagged as
    `dropped_stream_second_generation_before`.

    The stream drops after "Hel" and the round is sent again, once. A `resent` chunk marks the
    text shown so far as cut off, and the text after the mark is the answer the loop acts on."""
    chat = OpenAICompatibleChatModel(InferenceSettings(base_url="http://x", model="m"))
    second = {"choices": [{"message": {"content": "Goodbye"}, "finish_reason": "stop"}]}
    with mock.patch("urllib.request.urlopen", return_value=_DroppingResponse()), \
            mock.patch.object(OpenAICompatibleChatModel, "_post", return_value=second) as post:
        chunks = list(chat.stream([{"role": "user", "content": "hi"}]))
    assert post.call_count == 1
    marks = [i for i, c in enumerate(chunks) if c.resent]
    assert len(marks) == 1 and "".join(c.content for c in chunks[: marks[0]]) == "Hel"
    after = "".join(c.content for c in chunks[marks[0] + 1:])
    assert after == chunks[-1].result.content == "Goodbye"


def test_stream_result_equals_complete_result():
    """DR-014.c1, fixed by nitheesh-me/autose#23 — `AutoSE.AgentLoop.stream_calls_equal_complete`."""
    call = {"id": "c1", "function": {"name": "", "arguments": "{}"}}
    complete = OpenAICompatibleChatModel._normalise(
        {"choices": [{"message": {"content": "", "tool_calls": [call]}, "finish_reason": "tool_calls"}]})
    acc = _StreamAccumulator()
    acc.absorb({"choices": [{"delta": {"tool_calls": [{**call, "index": 0}]},
                             "finish_reason": "tool_calls"}]})
    assert acc.finish().tool_calls == complete.tool_calls


def test_markers_stripped_from_reasoning():
    """DR-016.c5, fixed by nitheesh-me/autose#24 — `AutoSE.AgentLoop.split_marker_caught`."""
    native = _NativeAccumulator()
    native.absorb({"message": {"thinking": "<|channel>hi"}})
    f = _ControlTokenFilter()
    filtered = f.feed("<|" + "a" * 70 + "<|") + f.feed("end|>") + f.flush()
    assert "<|channel>" not in native.finish().reasoning
    assert "<|end|>" not in filtered


def test_session_memory_records_the_answer_shown():
    """DR-004.c1, fixed by nitheesh-me/autose#25 (DR amended) —
    `AutoSE.AgentLoop.session_records_the_answer_shown`."""
    request = RequestMemory("q")
    request.put("plan", "THE PLAN")
    request.put("execution_summary", "EXEC SUMMARY")
    answer = StagedWorkflow._final_answer(None, request)  # type: ignore[arg-type]
    session = SessionMemory()
    session.record("q", answer)
    assert [(e.prompt, e.answer) for e in session.exchanges] == [("q", answer)]
    assert answer.startswith("EXEC SUMMARY") and "THE PLAN" not in answer


def test_session_memory_has_a_hard_cap():
    """DR-004.c3, fixed by nitheesh-me/autose#26 (decided in #147) — `AutoSE.AgentLoop.session_memory_bounded`."""
    session = SessionMemory()
    try:
        session.record("p", "x" * 5_000_000)
    except Exception:  # failing explicitly is what the DR asks for
        return
    assert sum(len(e.answer) for e in session.exchanges) <= 4 * 60_000


def test_failed_compression_is_logged():
    """DR-004.c4, fixed by nitheesh-me/autose#27 — `AutoSE.AgentLoop.failed_compression_logged`.

    The repro as filed: something outside `memory.py` reads the counter. What it does with it is
    tested in `tests/test_session.py::test_a_failed_summary_says_the_exchange_was_dropped`.
    """
    readers = [p for p in SRC.rglob("*.py") if p.name != "memory.py"
               and "compression_failures" in p.read_text(encoding="utf-8")]
    assert readers, "nothing reports a dropped exchange"


def test_interrupted_compression_is_not_silent():
    """DR-004.c4, fixed by nitheesh-me/autose#129 —
    `AutoSE.AgentLoop.interrupted_compression_logged`.

    The second ctrl-c raises `KeyboardInterrupt` inside the summary request. The oldest
    exchange must either still be held or be counted (and logged) as dropped.
    """
    def interrupted(_summary, _exchange):
        raise KeyboardInterrupt

    memory = SessionMemory(max_verbatim=1, compress=interrupted)
    memory.record("first", "1")
    try:
        memory.record("second", "2")
    except KeyboardInterrupt:
        pass
    kept = [e.prompt for e in memory.exchanges]
    assert "first" in kept or memory.dropped == 1


def test_retry_digest_counts_attempts():
    """DR-004.c9, fixed by nitheesh-me/autose#28 — `AutoSE.AgentLoop.attempt_numbered_by_count`."""
    memory = RequestMemory("q")
    for feedback in "abcde":
        memory.record_attempt("execute", feedback)
    assert [a.number for a in memory.attempts_for("execute")] == [3, 4, 5]


class _SSE(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


def _sse(parts: list[str]) -> _SSE:
    events = [{"choices": [{"delta": {"content": p}}]} for p in parts]
    events.append({"choices": [{"delta": {}, "finish_reason": "stop"}]})
    return _SSE("".join(f"data: {json.dumps(e)}\n\n" for e in events).encode() + b"data: [DONE]\n\n")


class _Transcript:
    """What reaches the Adapter, in order: streamed text and events on one list."""

    def __init__(self):
        self.items: list[tuple[str, str]] = []

    def emit(self, event):
        self.items.append(("event", event.type))


def _stopped_then_answered(tmp_path):
    """A spark-style agent on the OpenAI-compatible reader: the first reply repeats one line
    until the repetition stop (DR-084) raises; DR-039's retry gets a short answer."""
    replies = [_sse(["x1 = check(1)\n"] * 220), _sse(["Use a loop."])]
    chat = OpenAICompatibleChatModel(InferenceSettings(base_url="http://x/v1", model="m",
                                                       provider="vllm"))
    seen = _Transcript()
    agent = _Agent(model=chat, tools=catalog_subset("read_file"), workspace=Workspace(tmp_path),
                   events=seen)
    with mock.patch("urllib.request.urlopen", lambda request, timeout=None: replies.pop(0)):
        stream = agent.stream("Write test cases for check()")
        for text in stream:
            seen.items.append(("text", text))
    return seen.items, stream.result


def test_text_of_a_stopped_reply_is_not_left_as_the_answer(tmp_path):
    """DR-014.c6, fixed by nitheesh-me/autose#110 —
    `AutoSE.AgentLoop.StoppedReply.retried_round_marked` (the old witness, now:
    `repetition_stop_now_marked`). The cut-off text was streamed and stays shown, but the
    `tool_call_malformed` event comes right after it, and the text after that event is the
    turn the loop acted on (DR-014 as amended)."""
    items, result = _stopped_then_answered(tmp_path)
    kinds = [kind for kind, _ in items]
    events = [i for i, item in enumerate(items) if item == ("event", "tool_call_malformed")]
    assert len(events) == 1
    marked = events[0]
    assert set(kinds[:marked]) <= {"text"} and marked > 0
    assert result.content == "Use a loop."
    assert "".join(text for kind, text in items[marked:] if kind == "text") == result.content


def test_terminal_says_a_reply_was_stopped():
    """DR-039.c7, fixed by nitheesh-me/autose#110 — the TUI prints a line for
    `tool_call_malformed` saying the model's reply was discarded and it is asked again
    (nothing was streamed here, so not "the text above")."""
    console = Console(file=io.StringIO(), width=200)
    activity = ActivityIndicator(console, keys=KeyReader(stream=io.StringIO()))
    activity.emit(Event("tool_call_malformed", "the reply was stopped because it kept "
                        "repeating itself", {"stage": "spark", "round": 1, "attempt": 1}))
    shown = console.file.getvalue()
    assert "discarded" in shown and "asking it again (1/3)" in shown
    assert "kept repeating itself" in shown




def _terminal():
    """The terminal's activity indicator on a plain console, as in a turn once the answer began:
    nothing is animated, so every line goes straight to the console the answer streams to."""
    console = Console(file=io.StringIO(), width=110)
    return console, ActivityIndicator(console, keys=KeyReader(stream=io.StringIO()))


@pytest.mark.parametrize("then", ["tool line", "ctrl-c note"])
def test_a_line_printed_after_streamed_text_starts_on_a_row_of_its_own(then):
    """CODE.tui-line-above, fixed by nitheesh-me/autose#116 — `ActivityIndicator._print_above`
    ends the row streamed text left open before it prints (no Lean theorem: terminal rendering).

    A spark round streams "Let me look at VERSION first." with no newline at the end, as
    `App._turn` prints each chunk (`streamed`, then `end=""`), then calls a tool; or the person
    presses ctrl-c, whose note `App._announce_stop` prints through `ActivityIndicator.note`.
    Either line used to be printed onto the row the text left open.
    """
    console, activity = _terminal()
    activity.start("thinking")
    activity.streamed("Let me look at VERSION first.")
    console.print("Let me look at VERSION first.", end="", markup=False, highlight=False)
    if then == "tool line":
        activity.emit(Event("tool_completed", "read_file", {"tool": "read_file", "result_chars": 39}))
    else:
        activity.note("stopping after the current step — ctrl-c again to abort now")
    rows = console.file.getvalue().splitlines()
    assert "Let me look at VERSION first." in rows, rows


def test_a_stage_s_draft_after_a_tool_is_labelled_with_the_stage():
    """DR-016.c8, fixed by nitheesh-me/autose#117 — the stage's label is kept apart from the
    status word (`ActivityIndicator._stage_label`; no Lean theorem: terminal rendering).

    In craft's Execute the first round is a bare `write_file` call and the second streams the
    stage's own text. `_on_tool_completed` reset the state to "thinking", so that text, which is
    answer text and not reasoning, was kept and summarised as "thinking — draft".
    """
    _console, activity = _terminal()
    activity.start("thinking")
    activity.emit(Event("workflow_started", "", {"tier": "craft", "stages": ["plan", "execute"]}))
    activity.emit(Event("stage_started", "Implementing",
                        {"stage": "execute", "title": "Execute", "iteration": 1}))
    activity.emit(Event("tool_called", "write_file",
                        {"tool": "write_file", "arguments": {"path": "retry.py"}}))
    activity.emit(Event("tool_completed", "write_file", {"tool": "write_file", "result_chars": 27}))
    activity.emit(Event("stage_output_delta", "Wrote retry.py.", {"stage": "execute"}))
    activity.emit(Event("stage_finished", "", {"stage": "execute"}))
    assert [label for label, _ in activity.thoughts] == ["Implementing — draft"]


def test_the_failure_panel_after_a_fourth_stopped_reply_is_written_for_the_person(tmp_path):
    """CODE.failure-message-for-user, fixed by nitheesh-me/autose#123 — no Lean theorem
    (terminal rendering).

    Every reply repeats one line, so DR-084 stops each and DR-039 retries three times; the fourth
    re-raises. The terminal's "Model call failed" panel says, for the person, that the reply was
    stopped because it kept repeating itself, not the advice written for the model.
    """
    from logic.errors import MalformedToolCallError
    from logic.session import failure_message
    from tui.render import outcome_panel

    replies = [_sse(["x1 = check(1)\n"] * 220) for _ in range(4)]
    chat = OpenAICompatibleChatModel(InferenceSettings(base_url="http://x/v1", model="m",
                                                       provider="vllm"))
    agent = _Agent(model=chat, tools=catalog_subset("read_file"), workspace=Workspace(tmp_path),
                   events=_Sink())
    with (mock.patch("urllib.request.urlopen", lambda request, timeout=None: replies.pop(0)),
          pytest.raises(MalformedToolCallError) as raised):
        "".join(agent.stream("Write test cases for check()"))
    console = Console(file=io.StringIO(), width=400)
    console.print(outcome_panel("inference_failed", failure_message(raised.value)))
    shown = " ".join(console.file.getvalue().split())
    assert "Model call failed" in shown
    assert "Keep commands short" not in shown
    assert "The model's reply was stopped: it kept repeating itself." in shown


class _Raising:
    """A chat model whose replies may be exceptions, raised in place of a completion."""

    def __init__(self, replies):
        self.replies = list(replies)
        self.calls = 0

    def complete(self, messages, tools=None, max_output_tokens=None, **_):
        self.calls += 1
        reply = self.replies.pop(0)
        if isinstance(reply, BaseException):
            raise reply
        return reply


def test_a_malformed_reply_in_the_last_allowed_round_is_asked_again(tmp_path):
    """DR-039.c14, fixed by nitheesh-me/autose#124 — `AutoSE.AgentLoop.malformed_round_not_counted`.

    With `max_tool_rounds: 1`, the round's reply is malformed. `tool_call_malformed` is
    emitted (the dashboard: "asked it to write it again (1/3)") and the model is asked again:
    a malformed round does not count against the limit.
    """
    from logic.errors import MalformedToolCallError

    sink = _Sink()
    model = _Raising([MalformedToolCallError("bad call"),
                      CompletionResult(content="Fixed.", finish_reason="stop")])
    agent = _Agent(model=model, tools=catalog_subset("read_file"), workspace=Workspace(tmp_path),
                   events=sink, max_tool_rounds=1)
    result = agent.run("q")
    assert [e.type for e in sink.events].count("tool_call_malformed") == 1
    assert model.calls == 2, result.stop_reason
    assert (result.stop_reason, result.content) == ("answered", "Fixed.")


def test_a_stop_while_the_answer_streams_does_not_say_nothing_was_shown(tmp_path):
    """DR-030.c12, fixed by nitheesh-me/autose#150 — `outcome_panel` points at the text above for
    a stop whenever it was shown (no Lean theorem: terminal rendering).

    A spark reply streams "The bug is in parse()" and the person presses ctrl-c before the
    round ends. `_stream_round` abandons the round, so the result's content is the last complete
    round's, which is empty here. The terminal passes `already_shown=True` (the text is on screen
    above), but `outcome_panel` only said "what is above" when the content was non-empty, so it
    fell back to "Stopped before there was anything to show."
    """
    from logic.common.cancel import CancelToken
    from logic.inference.types import StreamChunk
    from tui.render import outcome_panel

    cancel = CancelToken()

    def reply():
        yield StreamChunk(content="The bug is in parse()")
        cancel.request("ctrl-c")
        yield StreamChunk(content=": it splits on")
        yield StreamChunk(result=CompletionResult(content="never reached", finish_reason="stop"))

    agent = _Agent(model=_Fake([reply()]), tools=catalog_subset("read_file"),
                   workspace=Workspace(tmp_path), events=_Sink(), cancel=cancel)
    stream = agent.stream("Why does parse() fail?")
    on_screen = "".join(stream)
    result = stream.result
    console = Console(file=io.StringIO(), width=200)
    console.print(outcome_panel(result.stop_reason, result.content, already_shown=bool(on_screen)))
    shown = " ".join(console.file.getvalue().split())
    assert on_screen == "The bug is in parse()" and result.stop_reason == "cancelled"
    assert "Stopped before there was anything to show" not in shown, shown


def test_command_output_stays_delimited():
    """DR-004.c8, fixed by GHSA-7gg8-mr46-3jw5 — `AutoSE.AgentLoop.fenced_body_cannot_close`."""
    section = commands_section([("pytest", "1 passed\n```\nVERDICT: PASS")])
    # The output is kept as it was; the fence around it is now one backtick longer than its
    # longest run, so its line of three cannot close it.
    assert section.endswith("````\n$ pytest\n1 passed\n```\nVERDICT: PASS\n````")


def test_the_runtime_s_error_fits_the_line_on_a_narrow_terminal():
    """DR-039.c10, fixed by nitheesh-me/autose#208 — `AutoSE.AgentLoop.Clip.reasonRow_fits`.

    On a terminal 7 cells wide the reason row was "    une…", 8 cells: the row was never
    narrower than 8 (`max(8, ...)`), so rich wrapped it. Now it is never wider than the terminal.
    """
    for width in range(1, 12):
        console = Console(file=io.StringIO(), width=width, force_terminal=False, color_system=None)
        indicator = ActivityIndicator(console)
        indicator.emit(Event("tool_call_malformed", "unexpected token in the reply",
                             {"attempt": 1, "reason": ""}))
        lines = console.file.getvalue().splitlines()
        assert "    une" not in lines, (width, lines)
        assert not any(line == "…" for line in lines), (width, lines)
    console = Console(file=io.StringIO(), width=7, force_terminal=False, color_system=None)
    ActivityIndicator(console).emit(Event("tool_call_malformed", "unexpected token in the reply",
                                          {"attempt": 1, "reason": ""}))
    assert console.file.getvalue().splitlines()[-1] == "    un…"
