"""A ctrl-c that lands while the main thread is inside the stop flag (#96).

A Python signal handler runs on the main thread, between bytecodes. The TUI's ctrl-c handler
(`stop_on_interrupt`) calls `CancelToken.request`, so if the signal lands while the main thread
is itself inside the token, holding a lock that `request` needs, the handler waits for a lock
that is never released: the run hangs and the graceful stop DR-030 promises is lost.

These tests make that landing deterministic instead of a matter of timing. A trace function
counts the line events inside one `CancelToken` method, callees included (so the lock inside
`threading.Event` counts too), and raises SIGINT at the n-th; the script does that for every n
until the method runs out of lines. It runs in a child process with a watchdog, so a hang fails
the test after a few seconds instead of hanging the suite.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

SRC = Path(__file__).resolve().parents[1] / "src"

_SCRIPT = r"""
import faulthandler, json, signal, sys
sys.path.insert(0, sys.argv[1])
from logic.common.cancel import CancelToken
from tui.interrupt import stop_on_interrupt

method, stray = sys.argv[2], sys.argv[3] == "stray"
code = CancelToken.reason.fget.__code__ if method == "reason" else getattr(CancelToken, method).__code__
faulthandler.dump_traceback_later(8, exit=True)

results, n = [], 0
while True:
    n += 1
    token = CancelToken()
    if stray:
        token.request("pressed before the turn")
    state = {"count": 0, "depth": 0, "fired": False}

    def local(frame, event, arg):
        if event == "line" and not state["fired"]:
            state["count"] += 1
            if state["count"] == n:
                state["fired"] = True
                signal.raise_signal(signal.SIGINT)  # a ctrl-c lands here
        elif event == "return":
            state["depth"] -= 1
        return local

    def tracer(frame, event, arg):
        if event == "call" and (frame.f_code is code or state["depth"] > 0):
            state["depth"] += 1
            return local
        return None

    with stop_on_interrupt(lambda: token.request("ctrl-c")):
        sys.settrace(tracer)
        try:
            if method == "reason":
                token.reason
            else:
                getattr(token, method)()
        finally:
            sys.settrace(None)
    if not state["fired"]:
        break
    results.append({"n": n, "requested": token.requested, "reason": token.reason})
print(json.dumps(results))
"""


def _land_a_ctrl_c_on_every_line(method: str, stray: bool) -> list[dict]:
    done = subprocess.run(
        [sys.executable, "-I", "-c", _SCRIPT, str(SRC), method, "stray" if stray else "armed"],
        capture_output=True, text=True, timeout=60,
    )
    assert done.returncode == 0, (
        f"a ctrl-c inside CancelToken.{method} hung the run:\n{done.stderr[-2000:]}"
    )
    results = json.loads(done.stdout)
    assert results, "the ctrl-c was never injected"
    return results


@pytest.mark.parametrize("stray", [False, True], ids=["armed", "after-a-stray-stop"])
def test_a_ctrl_c_during_clear_never_hangs_and_leaves_a_whole_state(stray):
    """#96: every turn calls `clear()` as it starts, under the ctrl-c handler. A ctrl-c on any
    of its lines returns, and leaves the token either cleared (it landed before the clear took
    effect, like a press before the turn: DR-030.c8) or holding this stop and its reason."""
    for result in _land_a_ctrl_c_on_every_line("clear", stray):
        assert (result["requested"], result["reason"]) in {(False, ""), (True, "ctrl-c")}, result


def test_a_ctrl_c_while_the_reason_is_read_is_recorded():
    """#96: the stop's reason is read on the main thread (`BaseAgent._cancelled`). A ctrl-c on
    any line of that read returns, and the stop stands with its reason."""
    for result in _land_a_ctrl_c_on_every_line("reason", stray=False):
        assert (result["requested"], result["reason"]) == (True, "ctrl-c"), result


_RECORDER_SCRIPT = r"""
import faulthandler, json, signal, sys
sys.path.insert(0, sys.argv[1])
from logic.common.cancel import CancelToken
from logic.common.events import Event
from logic.common.trace import TraceRecorder
from tui.interrupt import stop_on_interrupt

method = sys.argv[2]
code = getattr(TraceRecorder, method).__code__
faulthandler.dump_traceback_later(8, exit=True)

results, n = [], 0
while True:
    n += 1
    token, recorder = CancelToken(), TraceRecorder()
    if method != "start":
        recorder.start()

    def request_stop():
        # What `Session.request_stop` does: ask, then emit `stop_requested` to its sinks.
        first = token.request("ctrl-c")
        if first:
            recorder.emit(Event("stop_requested", "ctrl-c", {"reason": "ctrl-c"}))
        return first

    state = {"count": 0, "depth": 0, "fired": False}

    def local(frame, event, arg):
        if event == "line" and not state["fired"]:
            state["count"] += 1
            if state["count"] == n:
                state["fired"] = True
                signal.raise_signal(signal.SIGINT)
        elif event == "return":
            state["depth"] -= 1
        return local

    def tracer(frame, event, arg):
        if event == "call" and (frame.f_code is code or state["depth"] > 0):
            state["depth"] += 1
            return local
        return None

    with stop_on_interrupt(request_stop):
        sys.settrace(tracer)
        try:
            if method == "emit":
                recorder.emit(Event("tool_called", "read_file",
                                    {"tool": "read_file", "call_id": "c1", "arguments": {"path": "a.py"}}))
            else:
                getattr(recorder, method)()
        finally:
            sys.settrace(None)
    if not state["fired"]:
        break
    trace = recorder.finish() if method != "finish" else None
    kinds = [step.get("kind") or step.get("type") for step in trace.to_dict()["steps"]] if trace else []
    results.append({"n": n, "requested": token.requested, "kinds": kinds})
print(json.dumps(results))
"""


@pytest.mark.parametrize("method", ["emit", "start", "finish"])
def test_a_ctrl_c_inside_the_trace_recorder_never_hangs(method):
    """#96, the same fault one sink further: the handler's `Session.request_stop` emits
    `stop_requested`, and every sink of the session gets it, the turn's `TraceRecorder` among
    them, whose lock the main thread holds while it records each event of the turn. A ctrl-c on
    any line of `emit`, `start` or `finish` returns, and one that lands while an event is being
    recorded is in the trace too. (One landing in `start` before the new trace is begun is not
    recorded, as a stop before the turn is not.)"""
    done = subprocess.run(
        [sys.executable, "-I", "-c", _RECORDER_SCRIPT, str(SRC), method],
        capture_output=True, text=True, timeout=60,
    )
    assert done.returncode == 0, (
        f"a ctrl-c inside TraceRecorder.{method} hung the run:\n{done.stderr[-2000:]}"
    )
    results = json.loads(done.stdout)
    assert results, "the ctrl-c was never injected"
    for result in results:
        assert result["requested"], result
        if method == "emit":
            assert {"stop_requested", "tool"} <= set(result["kinds"]), result
