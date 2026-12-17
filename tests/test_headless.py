"""The non-interactive JSON adapter (DR-027).

Doubles as the executable check on DR-002's central claim: a second adapter
over the same `Session` behaves identically, because neither contains
behaviour.
"""

from __future__ import annotations

import io
import json
from pathlib import Path

import pytest

from logic.inference.catalog import ModelInfo
from logic.inference.registry import Provider, register_provider
from tests.support.commands import SLEEP
from tests.support.fakes import ScriptedChatModel, answer, calls, tool_call
from tui.headless import EXIT_CONFIGURATION, EXIT_INCOMPLETE, EXIT_OK, run_headless

_MODEL = ModelInfo(name="gemma4:12b", context_length=262144, supports_tools=True)


@pytest.fixture
def endpoint(monkeypatch):
    """A discoverable runtime whose chat model each test scripts."""
    holder: dict = {"model": ScriptedChatModel([answer("hi")])}

    class _Catalog:
        def __init__(self, settings):
            pass

        def list_models(self):
            return (_MODEL,)

    register_provider(
        Provider(
            name="test-headless",
            chat_model=lambda settings: holder["model"],
            catalog=_Catalog,
            is_local=True,
        ),
        replace=True,
    )
    monkeypatch.setenv("AUTOSE_PROVIDER", "test-headless")
    monkeypatch.setenv("AUTOSE_MODEL", _MODEL.name)
    monkeypatch.setenv("AUTOSE_BASE_URL", "http://test/v1")
    # A stray user-level config must not steer the test.
    monkeypatch.setenv("AUTOSE_CONFIG", "")
    monkeypatch.delenv("AUTOSE_CONFIG", raising=False)
    return holder


def _run(endpoint, tmp_path, script, prompt="do the thing", **kwargs):
    endpoint["model"] = ScriptedChatModel(script)
    stream = io.StringIO()
    kwargs.setdefault("tier", "spark")
    code = run_headless(prompt, workspace=tmp_path, stream=stream, **kwargs)
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    return code, lines


def _final(lines):
    return lines[-1]


# -- the stream shape ---------------------------------------------------------


def test_every_line_is_one_json_object(endpoint, tmp_path):
    _, lines = _run(endpoint, tmp_path, [answer("done")])
    assert lines and all(isinstance(line, dict) for line in lines)


def test_the_stream_opens_by_naming_the_workspace_and_prompt(endpoint, tmp_path):
    _, lines = _run(endpoint, tmp_path, [answer("done")])

    assert lines[0]["type"] == "started"
    assert lines[0]["prompt"] == "do the thing"
    assert str(tmp_path) in lines[0]["workspace"]


def test_the_last_line_is_the_result(endpoint, tmp_path):
    _, lines = _run(endpoint, tmp_path, [answer("done")])

    result = _final(lines)
    assert result["type"] == "result"
    assert result["ok"] is True
    assert result["answer"] == "done"


def test_logic_events_are_forwarded_as_they_happen(endpoint, tmp_path):
    _, lines = _run(endpoint, tmp_path, [answer("done")])

    kinds = {line.get("event") for line in lines if line["type"] == "event"}
    assert "turn_started" in kinds
    assert "turn_finished" in kinds


def test_the_result_reports_token_usage(endpoint, tmp_path):
    _, lines = _run(
        endpoint, tmp_path, [answer("done", prompt_tokens=12, completion_tokens=3)]
    )

    assert _final(lines)["usage"] == {
        "prompt_tokens": 12,
        "completion_tokens": 3,
        "total_tokens": 15,
    }


# -- exit codes ----------------------------------------------------------------


def test_a_completed_turn_exits_zero(endpoint, tmp_path):
    code, _ = _run(endpoint, tmp_path, [answer("done")])
    assert code == EXIT_OK


def test_an_empty_prompt_is_a_usage_error(endpoint, tmp_path):
    code, lines = _run(endpoint, tmp_path, [answer("done")], prompt="   ")

    assert code == EXIT_CONFIGURATION
    assert lines[0]["kind"] == "usage"


def test_a_run_that_did_not_complete_exits_non_zero(endpoint, tmp_path):
    """DR-009: a bound being hit is never rendered as success — here, an exit code."""
    from logic.inference.types import CompletionResult

    empty = CompletionResult(content="", finish_reason="length")
    code, lines = _run(endpoint, tmp_path, [empty, empty, empty])

    assert code == EXIT_INCOMPLETE
    assert _final(lines)["ok"] is False
    assert _final(lines)["stop_reason"] != "completed"


def test_sigint_stops_the_run_and_still_writes_a_result_line(endpoint, tmp_path):
    """DR-030: a stopped piped run is still machine-readable, not a torn stream."""
    import signal

    from logic.inference.types import CompletionResult, ToolCall

    (tmp_path / "m.txt").write_text("x", encoding="utf-8")

    class _StopsItself(ScriptedChatModel):
        """Presses ctrl-c on itself after the first round, like an impatient user."""

        def __init__(self, script):
            super().__init__(script)
            self._rounds = 0

        def stream(self, messages, **kwargs):
            self._rounds += 1
            if self._rounds == 1:
                signal.raise_signal(signal.SIGINT)
            return super().stream(messages, **kwargs)

    reading = CompletionResult(
        content="looking",
        tool_calls=(ToolCall(id="c1", name="read_file", arguments={"path": "m.txt"}),),
    )
    endpoint["model"] = _StopsItself([reading] * 10)
    stream = io.StringIO()
    code = run_headless(
        "read everything",
        workspace=tmp_path,
        stream=stream,
        tier="spark",
        auto_approve=True,
        authorized_by="the test",
    )
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]

    assert code == EXIT_INCOMPLETE
    assert _final(lines)["type"] == "result"
    assert _final(lines)["stop_reason"] == "cancelled"
    assert _final(lines)["ok"] is False
    # The stop itself is on the wire, so a consumer can tell it from a failure.
    assert any(line.get("event") == "stop_requested" for line in lines)


def test_sigterm_ends_the_stream_with_one_error_line(endpoint, tmp_path):
    """DR-027, #34: a `kill` during the turn still leaves a complete stream:
    exactly one terminal line, an `error` naming the signal, and the exit is
    raised again so the shell sees the signal's status."""
    import signal

    from logic.inference.types import CompletionResult, ToolCall

    (tmp_path / "m.txt").write_text("x", encoding="utf-8")

    class _Killed(ScriptedChatModel):
        """Receives SIGTERM after the first round, like a supervisor's kill."""

        def __init__(self, script):
            super().__init__(script)
            self._rounds = 0

        def stream(self, messages, **kwargs):
            self._rounds += 1
            if self._rounds == 2:
                signal.raise_signal(signal.SIGTERM)
            return super().stream(messages, **kwargs)

    reading = CompletionResult(
        content="looking",
        tool_calls=(ToolCall(id="c1", name="read_file", arguments={"path": "m.txt"}),),
    )
    endpoint["model"] = _Killed([reading] * 10)
    stream = io.StringIO()
    with pytest.raises(SystemExit) as exited:
        run_headless("read everything", workspace=tmp_path, stream=stream, tier="spark")
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]

    assert exited.value.code == 128 + signal.SIGTERM
    assert [line["type"] for line in lines].count("result") == 0
    assert [line["type"] for line in lines].count("error") == 1
    assert _final(lines) == {
        "type": "error", "error": "terminated by SIGTERM", "kind": "terminated"
    }
    # The handler is gone again: a later SIGTERM is not this run's business.
    assert signal.getsignal(signal.SIGTERM) is signal.SIG_DFL


def test_an_unexpected_error_in_the_turn_still_ends_the_stream(endpoint, tmp_path, monkeypatch):
    """DR-027, #34: an exception that is not an AutoSEError is reported as the
    terminal `error` line, then raised again so its traceback is not lost."""
    from logic.session import Session

    def broken(self, prompt, *, tier=None, **_):
        raise RuntimeError("the disk went away")

    monkeypatch.setattr(Session, "run", broken)
    stream = io.StringIO()
    with pytest.raises(RuntimeError):
        run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]

    assert [line["type"] for line in lines] == ["started", "error"]
    assert _final(lines) == {
        "type": "error", "error": "the disk went away", "kind": "RuntimeError"
    }


def _ending(tmp_path, monkeypatch, *, run=None, close=None, result=None, raises=None):
    """Run headless with `Session.run`, `Session.close` or `_result` replaced;
    return the exit code (or the exception raised again) and the line types."""
    from logic.session import Session
    from tui import headless as headless_module

    if run is not None:
        monkeypatch.setattr(Session, "run", run)
    if close is not None:
        original = Session.close

        def closing(self):
            original(self)
            close()

        monkeypatch.setattr(Session, "close", closing)
    if result is not None:
        monkeypatch.setattr(headless_module, "_result", result)
    stream = io.StringIO()
    if raises is None:
        outcome = run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
    else:
        with pytest.raises(raises) as caught:
            run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
        outcome = caught.value
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    return outcome, lines


def _terminal_count(lines):
    return sum(line["type"] in ("result", "error") for line in lines)


def test_a_kill_while_the_session_closes_still_ends_the_stream(endpoint, tmp_path, monkeypatch):
    """DR-027, #34: a second SIGTERM while background commands are being stopped
    is still an ordinary exit, and the stream still gets its one error line."""
    import signal

    endpoint["model"] = ScriptedChatModel([answer("done")])
    outcome, lines = _ending(tmp_path, monkeypatch, raises=SystemExit,
                             close=lambda: signal.raise_signal(signal.SIGTERM))
    assert outcome.code == 128 + signal.SIGTERM
    assert _terminal_count(lines) == 1
    assert _final(lines)["kind"] == "terminated"
    assert signal.getsignal(signal.SIGTERM) is signal.SIG_DFL


def test_ctrl_c_while_the_session_closes_still_ends_the_stream(endpoint, tmp_path, monkeypatch):
    """DR-027, #34: an abort (a second ctrl-c) during close ends with the
    `interrupted` error line and exit 1, as one during the turn does."""
    endpoint["model"] = ScriptedChatModel([answer("done")])

    def abort():
        raise KeyboardInterrupt

    code, lines = _ending(tmp_path, monkeypatch, close=abort)
    assert code == EXIT_INCOMPLETE
    assert _terminal_count(lines) == 1
    assert _final(lines)["kind"] == "interrupted"


def test_close_failing_after_a_failed_turn_keeps_the_turn_s_error(endpoint, tmp_path, monkeypatch):
    """DR-027, #34: one terminal line, and it is about the first thing that went
    wrong; the later one is still raised so its traceback is not lost."""
    from logic.errors import InferenceTimeoutError

    def unreachable(self, prompt, *, tier=None, **_):
        raise InferenceTimeoutError("could not reach the inference backend")

    def broken():
        raise OSError("close failed")

    _, lines = _ending(tmp_path, monkeypatch, run=unreachable, close=broken, raises=OSError)
    assert _terminal_count(lines) == 1
    assert _final(lines)["kind"] == "InferenceTimeoutError"


def test_an_exception_with_a_hostile_str_still_ends_the_stream(endpoint, tmp_path, monkeypatch):
    """DR-027, #34: `str(exc)` is the exception's own code and may raise."""

    class Hostile(Exception):
        def __str__(self):
            raise ValueError("no")

    def broken(self, prompt, *, tier=None, **_):
        raise Hostile

    _, lines = _ending(tmp_path, monkeypatch, run=broken, raises=Hostile)
    assert _final(lines) == {"type": "error", "error": "Hostile", "kind": "Hostile"}


def test_a_base_exception_in_the_turn_still_ends_the_stream(endpoint, tmp_path, monkeypatch):
    """DR-027, #34: not only `Exception`s: a GeneratorExit gets its line too."""

    def broken(self, prompt, *, tier=None, **_):
        raise GeneratorExit

    _, lines = _ending(tmp_path, monkeypatch, run=broken, raises=GeneratorExit)
    assert _terminal_count(lines) == 1
    assert _final(lines)["kind"] == "GeneratorExit"


def test_building_the_result_line_failing_still_ends_the_stream(endpoint, tmp_path, monkeypatch):
    """DR-027, #34: if the result line cannot be built, the error line takes its place."""

    def broken(turn, session):
        raise RuntimeError("no result")

    endpoint["model"] = ScriptedChatModel([answer("done")])
    _, lines = _ending(tmp_path, monkeypatch, result=broken, raises=RuntimeError)
    assert _terminal_count(lines) == 1
    assert _final(lines) == {"type": "error", "error": "no result", "kind": "RuntimeError"}


def test_an_unexpected_error_starting_the_session_still_ends_the_stream(
    endpoint, tmp_path, monkeypatch
):
    """DR-027, #34: a stream that has started ends with its error line even
    when the session could not be built for a reason that is not AutoSE's."""
    from logic.session import Session

    def broken(*args, **kwargs):
        raise RuntimeError("setup broke")

    monkeypatch.setattr(Session, "from_setup", staticmethod(broken))
    stream = io.StringIO()
    with pytest.raises(RuntimeError):
        run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    assert [line["type"] for line in lines] == ["started", "error"]


class _InterruptingStream(io.StringIO):
    """A stdout where a ctrl-c lands in the middle of writing the first line
    whose type is *when*: the handler runs on the main thread, inside write."""

    def __init__(self, when):
        super().__init__()
        self.when = when
        self.fired = False

    def write(self, text):
        if not self.fired and f'"type": "{self.when}"' in text:
            self.fired = True
            half = len(text) // 2
            super().write(text[:half])
            import signal

            signal.raise_signal(signal.SIGINT)
            return super().write(text[half:]) + half
        return super().write(text)


def _run_with_watchdog(stream):
    """run_headless, failing the test (instead of hanging it) on a deadlock."""
    import faulthandler

    faulthandler.dump_traceback_later(20, exit=True)
    try:
        return run_headless("do the thing", workspace=Path(stream.workspace), stream=stream,
                            tier="spark")
    finally:
        faulthandler.cancel_dump_traceback_later()


@pytest.mark.parametrize("when", ["event", "result"])
def test_ctrl_c_while_a_line_is_written_neither_hangs_nor_splits_it(endpoint, tmp_path, when):
    """#34: the ctrl-c handler asks the turn to stop, which emits an event, which
    re-enters the writer on the same thread. It must not block on the writer's
    own lock, nor land inside the line being written; nothing follows the last."""
    endpoint["model"] = ScriptedChatModel([answer("done")])
    stream = _InterruptingStream(when)
    stream.workspace = str(tmp_path)
    _run_with_watchdog(stream)
    assert stream.fired
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    assert _terminal_count(lines) == 1
    assert lines[-1]["type"] == "result"
    stops = [i for i, line in enumerate(lines) if line.get("event") == "stop_requested"]
    if when == "event":
        assert len(stops) == 1
    else:
        assert stops == []


@pytest.mark.parametrize(
    ("raised", "kind", "code"),
    [
        ("sigterm", "terminated", 143),
        ("ctrl-c", "interrupted", 1),
    ],
)
def test_a_signal_while_setting_up_still_ends_the_stream(
    endpoint, tmp_path, monkeypatch, raised, kind, code
):
    """DR-027, #34: setting up can take seconds (discovery, resuming); a kill or a
    ctrl-c then still ends a stream that has started with its error line."""
    import signal

    from tui import headless as headless_module

    def slow_setup(config):
        signal.raise_signal(signal.SIGTERM if raised == "sigterm" else signal.SIGINT)

    monkeypatch.setattr(headless_module, "setup_from_config", slow_setup)
    stream = io.StringIO()
    if raised == "sigterm":
        with pytest.raises(SystemExit) as caught:
            run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
        assert caught.value.code == code
    else:
        assert run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark") == code
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    assert [line["type"] for line in lines] == ["started", "error"]
    assert lines[-1]["kind"] == kind
    assert signal.getsignal(signal.SIGTERM) is signal.SIG_DFL


def test_a_nested_write_is_never_lost_wherever_the_signal_lands():
    """#34: a signal handler can run between any two lines of the writer. Run it,
    with a nested write, at each line of `emit` in turn: every time, both lines
    are written whole, once each, and nothing follows the last line."""
    import sys

    from tui.headless import _writer

    code = None
    positions = set()

    def probe(frame, event, arg):
        nonlocal code
        if frame.f_code.co_name == "emit" and event == "line":
            code = frame.f_code
            positions.add(frame.f_lineno)
        return probe

    previous = sys.gettrace()
    sys.settrace(probe)
    try:
        _writer(io.StringIO())({"type": "event", "event": "first"})
    finally:
        sys.settrace(previous)
    assert code is not None

    for last in (False, True):
        for position in sorted(positions):
            out = io.StringIO()
            write = _writer(out)
            fired = False

            def inject(frame, event, arg, position=position, write=write):
                nonlocal fired
                if (
                    not fired
                    and event == "line"
                    and frame.f_code is code
                    and frame.f_lineno == position
                ):
                    fired = True
                    write({"type": "event", "event": "stop_requested"})
                return inject

            sys.settrace(inject)
            try:
                write({"type": "result" if last else "event", "event": "main"}, last=last)
            finally:
                sys.settrace(previous)
            assert fired, position
            lines = [json.loads(line) for line in out.getvalue().splitlines()]
            events = [line.get("event") for line in lines]
            if last:
                # Before the last line, or dropped after it: never after it.
                assert lines[-1]["type"] == "result", position
                assert events.count("stop_requested") <= 1, position
            else:
                assert sorted(events) == ["main", "stop_requested"], position


def test_a_result_line_the_stream_cannot_encode_still_ends_with_an_error(endpoint, tmp_path):
    """#34: on a pipe whose encoding cannot carry the answer (cp1252 on Windows,
    an emoji), the result line fails before any of it is written; the error
    line still follows, and the error is raised again."""
    endpoint["model"] = ScriptedChatModel([answer("done \U0001F600")])
    raw = io.BytesIO()
    stream = io.TextIOWrapper(raw, encoding="cp1252", errors="strict", write_through=True)
    with pytest.raises(UnicodeEncodeError):
        run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
    lines = [json.loads(line) for line in raw.getvalue().decode("cp1252").splitlines()]
    assert _terminal_count(lines) == 1
    assert _final(lines)["kind"] == "UnicodeEncodeError"


def test_resuming_a_session_that_does_not_exist_is_an_error(endpoint, tmp_path):
    code, lines = _run(endpoint, tmp_path, [answer("done")], resume="nope")

    assert code == EXIT_CONFIGURATION
    assert _final(lines)["kind"] == "no_session"


# -- changes -------------------------------------------------------------------


def test_a_change_is_reported_as_a_diff_not_as_raw_content(endpoint, tmp_path):
    (tmp_path / "m.py").write_text("value = 1\n", encoding="utf-8")
    _, lines = _run(
        endpoint,
        tmp_path,
        [
            calls(
                tool_call(
                    "edit_file",
                    path="m.py",
                    edits=[{"old_str": "value = 1", "new_str": "value = 2"}],
                )
            ),
            answer("done"),
        ],
    )

    (change,) = _final(lines)["changes"]
    assert change["path"] == "m.py"
    assert change["kind"] == "modified"
    assert change["added"] == 1 and change["removed"] == 1
    assert "-value = 1" in change["diff"]
    assert "before" not in change and "after" not in change


def test_files_changed_is_reported_alongside_the_diffs(endpoint, tmp_path):
    (tmp_path / "m.py").write_text("value = 1\n", encoding="utf-8")
    _, lines = _run(
        endpoint,
        tmp_path,
        [
            calls(
                tool_call(
                    "edit_file",
                    path="m.py",
                    edits=[{"old_str": "value = 1", "new_str": "value = 2"}],
                )
            ),
            answer("done"),
        ],
    )

    assert _final(lines)["files_changed"] == ["m.py"]


# -- approval posture -----------------------------------------------------------


def test_an_unattended_run_refuses_a_shell_call_by_default(endpoint, tmp_path):
    """DR-012 fails closed: no approval interface means refusal, not execution."""
    marker = tmp_path / "should-not-exist"
    _, lines = _run(
        endpoint,
        tmp_path,
        [
            calls(tool_call("run_command", command=f"touch {marker.name}")),
            answer("it was refused"),
        ],
    )

    assert not marker.exists()
    resolutions = [
        line for line in lines
        if line["type"] == "event" and line["event"] == "approval_resolved"
    ]
    assert resolutions and resolutions[0]["data"]["approved"] is False


def test_auto_approve_is_recorded_in_the_opening_line(endpoint, tmp_path):
    _, lines = _run(
        endpoint, tmp_path, [answer("done")], auto_approve=True, authorized_by="ci"
    )

    assert lines[0]["auto_approve"] is True


# -- the session it wrote --------------------------------------------------------


def test_a_headless_run_stores_its_session(endpoint, tmp_path):
    _, lines = _run(endpoint, tmp_path, [answer("done")])

    identifier = _final(lines)["session_id"]
    stored = tmp_path / ".autose" / "sessions" / f"{identifier}.json"
    assert stored.is_file()


def test_a_stored_session_can_be_resumed_by_a_later_headless_run(endpoint, tmp_path):
    _, first = _run(endpoint, tmp_path, [answer("the first answer")])
    identifier = _final(first)["session_id"]

    code, second = _run(
        endpoint, tmp_path, [answer("the second answer")], resume=identifier
    )

    assert code == EXIT_OK
    assert _final(second)["session_id"] == identifier
    resumed = [
        line for line in second
        if line["type"] == "event" and line["event"] == "session_resumed"
    ]
    assert resumed


def test_ctrl_c_in_the_history_summary_reports_the_drop_and_saves(endpoint, tmp_path):
    """#129: a second ctrl-c in the history summary request is a reported drop (before the
    `interrupted` error line), and the turn it came after is saved, so a resume sees it."""
    (tmp_path / ".autose").mkdir()
    (tmp_path / ".autose" / "config.yaml").write_text(
        "tuning:\n  session:\n    max_history_exchanges: 1\n", encoding="utf-8"
    )
    _, first = _run(endpoint, tmp_path, [answer("the first answer")], prompt="one")
    identifier = _final(first)["session_id"]
    code, second = _run(endpoint, tmp_path, [answer("the second answer"), KeyboardInterrupt()],
                        prompt="two", resume=identifier)
    assert code == EXIT_INCOMPLETE
    assert _final(second)["kind"] == "interrupted"
    dropped = [line for line in second
               if line["type"] == "event" and line["event"] == "history_dropped"]
    assert [line["data"]["error"] for line in dropped] == ["interrupted"]
    _, third = _run(endpoint, tmp_path, [answer("the third answer"), answer("summary")],
                    prompt="three", resume=identifier)
    resumed = [line for line in third
               if line["type"] == "event" and line["event"] == "session_resumed"]
    assert [line["data"]["turns"] for line in resumed] == [2]  # "one" and "two"


# -- robustness -------------------------------------------------------------------


def test_an_unserialisable_event_does_not_break_the_stream(endpoint, tmp_path, monkeypatch):
    """Every line must stay valid JSON even when an event will not encode."""
    import tui.headless as headless

    stream = io.StringIO()
    write = headless._writer(stream)

    class _Hostile:
        def __repr__(self):
            raise RuntimeError("nope")

    write({"type": "event", "data": {"bad": _Hostile()}})

    line = json.loads(stream.getvalue().strip())
    assert line["type"] == "warning"


def test_what_a_headless_run_started_in_the_background_is_stopped_at_the_end(
    endpoint, tmp_path, monkeypatch
):
    """DR-062: one prompt, one process — no server outlives the run."""
    from logic.common.tools import background

    monkeypatch.setattr(background, "FIRST_LOOK_SECONDS", 0.1)
    code, lines = _run(
        endpoint,
        tmp_path,
        [calls(tool_call("run_command", command=f"{SLEEP} &")), answer("started")],
        auto_approve=True,
        authorized_by="test",
    )

    assert code == EXIT_OK
    exited = [line for line in lines if line.get("event") == "process_exited"]
    assert exited and exited[0]["data"]["status"] == "stopped"


def test_the_error_stays_the_last_line_when_a_background_command_is_stopped(
    endpoint, tmp_path, monkeypatch
):
    """Stopping what the run started emits events of its own; they come
    before the error, which a script reads as the end of the stream."""
    from logic.common.tools import background
    from logic.errors import InferenceError

    monkeypatch.setattr(background, "FIRST_LOOK_SECONDS", 0.1)
    code, lines = _run(
        endpoint,
        tmp_path,
        [
            calls(tool_call("run_command", command=f"{SLEEP} &")),
            InferenceError("the runtime went away"),
        ],
        auto_approve=True,
        authorized_by="test",
    )

    assert code == EXIT_INCOMPLETE
    assert _final(lines)["type"] == "error"
    exited = [line for line in lines if line.get("event") == "process_exited"]
    assert exited and exited[0]["data"]["status"] == "stopped"


def test_nothing_is_written_after_the_last_line():
    """A background command's thread can tell its end after the result."""
    from tui.headless import _writer

    stream = io.StringIO()
    write = _writer(stream)
    write({"type": "result"}, last=True)
    write({"type": "event", "event": "process_ended"})

    assert [json.loads(line)["type"] for line in stream.getvalue().splitlines()] == ["result"]


def test_a_reply_stopped_for_repeating_itself_ends_with_words_for_the_person():
    """#123: the `error` line after the fourth stopped reply says why for the person, not the
    advice the model is given; a malformed call with no such words keeps the runtime's text."""
    from logic.errors import MalformedToolCallError
    from tui.headless import _failure

    stopped = MalformedToolCallError(
        "the reply was stopped because it kept repeating itself (x1 = check(1)). Keep "
        "commands short: generate many cases with a loop instead of writing each one out",
        reason="it kept repeating itself",
    )
    assert _failure(stopped) == ({
        "type": "error", "error": "The model's reply was stopped: it kept repeating itself.",
        "kind": "MalformedToolCallError",
    }, None)
    parse = MalformedToolCallError("XML syntax error on line 3")
    assert _failure(parse)[0]["error"] == "XML syntax error on line 3"


def test_a_sigint_as_the_headless_turn_starts_stops_it(endpoint, tmp_path, monkeypatch):
    """#96: the headless runner clears the stop before installing its SIGINT handler and starts
    the turn armed, so a SIGINT landing as the turn is asked for stops it (a `cancelled`
    result) instead of being wiped by the turn's own clear."""
    import signal

    from logic.session import Session

    run = Session.run

    def pressed_first(self, prompt, **kwargs):
        signal.raise_signal(signal.SIGINT)
        return run(self, prompt, **kwargs)

    monkeypatch.setattr(Session, "run", pressed_first)
    code, lines = _run(endpoint, tmp_path, [answer("done")] * 2)
    assert _final(lines)["stop_reason"] == "cancelled", lines
    assert code == EXIT_INCOMPLETE


def test_a_resent_stream_is_an_event_line_with_its_words(endpoint, tmp_path):
    """#22: `--json` writes `stream_resent` as an event line saying the text was cut off."""
    from logic.inference.types import StreamChunk

    class _Dropped(ScriptedChatModel):
        def stream(self, messages, **kwargs):
            self.requests.append({"messages": messages})
            yield StreamChunk(content="Let me")
            yield StreamChunk(resent=True)
            yield StreamChunk(content="done")
            yield StreamChunk(result=answer("done"))

    endpoint["model"] = _Dropped([])
    stream = io.StringIO()
    run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    (resent,) = [line for line in lines if line.get("event") == "stream_resent"]
    assert "the text above was cut off, and the answer below replaces it" in resent["message"]
    assert _final(lines)["answer"] == "done"
