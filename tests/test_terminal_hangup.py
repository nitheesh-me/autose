"""Closing the terminal window ends the app, even at its prompt (DR-062, #95).

These run the real `autose` on a pseudo-terminal: the line editor, the signal
handlers and the hang-up are all the real ones. Before #95, closing the
terminal while the app waited at its prompt left it at 100% CPU for ever,
deaf to SIGTERM, with the `finally` that stops what it started never run.
"""

from __future__ import annotations

import os
import select
import signal
import subprocess
import sys
import threading
from pathlib import Path

import pytest

pty = pytest.importorskip("pty")

SRC = Path(__file__).resolve().parents[1] / "src"
PROMPT = "›".encode()  # the app's prompt glyph, printed just before input()
WITHIN_SECONDS = 10.0


def _start_app(tmp_path: Path) -> tuple[int, int]:
    """Fork the app onto a new pseudo-terminal; return its pid and the master fd."""
    home = tmp_path / "home"
    workspace = tmp_path / "workspace"
    home.mkdir()
    workspace.mkdir()
    env = {
        "PATH": os.environ.get("PATH", ""),
        "HOME": str(home),
        "XDG_CONFIG_HOME": str(home / ".config"),
        "XDG_DATA_HOME": str(home / ".local" / "share"),
        "XDG_STATE_HOME": str(home / ".local" / "state"),
        "TERM": "xterm",
        "PYTHONPATH": str(SRC),
        # Nothing listens here: the app reaches its prompt without a model.
        "AUTOSE_PROVIDER": "openai-compatible",
        "AUTOSE_BASE_URL": "http://127.0.0.1:9/v1",
        "AUTOSE_MODEL": "demo-model",
        "AUTOSE_API_KEY": "x",
    }
    pid, master = pty.fork()
    if pid == 0:  # pragma: no cover - the child
        os.chdir(workspace)
        os.execve(sys.executable, [sys.executable, "-m", "tui.cli", "--tier", "spark"], env)
    return pid, master


def _read_until_prompt(master: int, seconds: float = 30.0) -> None:
    """Read the app's output until its prompt, failing (not hanging) otherwise."""
    seen = b""
    while PROMPT not in seen:
        ready, _, _ = select.select([master], [], [], seconds)
        assert ready, f"no prompt within {seconds} s: {seen[-500:]!r}"
        try:
            chunk = os.read(master, 4096)
        except OSError:  # EIO: the app ended and the terminal is gone
            chunk = b""
        assert chunk, f"the app ended before its prompt: {seen[-500:]!r}"
        seen += chunk


def _wait_for_line_editor(master: int, seconds: float = 10.0) -> None:
    """Wait until readline has the terminal (canonical mode off).

    The prompt glyph is printed just before `input()`; readline sets the
    terminal up after it. A ctrl-d or a signal sent in between races that set-up,
    so the tests wait for it. There is no event to wait on, only the mode: check
    it each time the app writes, or every 50 ms, until the deadline.
    """
    import termios
    import time

    deadline = time.monotonic() + seconds
    while termios.tcgetattr(master)[3] & termios.ICANON:
        left = deadline - time.monotonic()
        assert left > 0, f"readline did not take the terminal within {seconds} s"
        ready, _, _ = select.select([master], [], [], min(left, 0.05))
        if ready:
            try:
                os.read(master, 4096)
            except OSError:
                return


def _status_within(pid: int, seconds: float) -> int | None:
    """The child's wait status, or None if it is still running after *seconds*."""
    result: list[int] = []

    def reap() -> None:
        result.append(os.waitpid(pid, 0)[1])

    reaper = threading.Thread(target=reap, daemon=True)
    reaper.start()
    reaper.join(seconds)
    if result:
        return result[0]
    os.kill(pid, signal.SIGKILL)  # still running: do not leave it spinning
    reaper.join(seconds)
    return None


@pytest.fixture
def app(tmp_path):
    pid, master = _start_app(tmp_path)
    try:
        _read_until_prompt(master)
        _wait_for_line_editor(master)
        yield pid, master
    finally:
        try:
            os.close(master)
        except OSError:
            pass
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass


def test_closing_the_terminal_at_the_prompt_ends_the_app(app):
    """DR-062, #95: a closed terminal window (SIGHUP) is an ordinary exit."""
    pid, master = app
    os.close(master)  # the window is closed: the kernel sends SIGHUP
    status = _status_within(pid, WITHIN_SECONDS)
    assert status is not None, "the app was still running after its terminal closed"
    assert os.waitstatus_to_exitcode(status) == 128 + signal.SIGHUP


def test_sigterm_at_the_prompt_ends_the_app_once(app):
    """DR-062: on a live terminal a SIGTERM is still an ordinary exit, 143."""
    pid, _ = app
    os.kill(pid, signal.SIGTERM)
    status = _status_within(pid, WITHIN_SECONDS)
    assert status is not None, "the app was still running after SIGTERM"
    assert os.waitstatus_to_exitcode(status) == 128 + signal.SIGTERM


def test_ctrl_d_at_the_prompt_still_exits_cleanly(app):
    """The line editor is untouched while no signal arrives: ctrl-d exits 0."""
    pid, master = app
    os.write(master, b"\x04")
    status = _status_within(pid, WITHIN_SECONDS)
    assert status is not None, "the app was still running after ctrl-d"
    assert os.waitstatus_to_exitcode(status) == 0


SLOW_C_CALL = """
import ctypes, sys
from logic.common.processes import exit_cleanly_on_termination
from tui.interrupt import release_input_on_termination
from tui.keys import KeyReader

reader = KeyReader(sys.stdin)
reader.start()                      # cbreak, as during a turn
with exit_cleanly_on_termination(), release_input_on_termination():
    try:
        print("ready", flush=True)
        # A C call that retries its own wait on EINTR and holds the main thread
        # past the watcher's half second, as a DNS lookup can.
        ctypes.CDLL(None).system(b"sleep 2")
    finally:
        reader.stop()
"""


def test_a_slow_call_on_a_live_terminal_still_restores_it():
    """#95: the watcher only replaces a terminal that has hung up. On a live one
    a slow SIGTERM is left to the handler, so the terminal can still be put back
    out of cbreak mode; swapped, the user's shell would be left without echo."""
    termios = pytest.importorskip("termios")
    master, slave = pty.openpty()
    try:
        child = subprocess.Popen(
            [sys.executable, "-c", SLOW_C_CALL],
            stdin=slave,
            stdout=subprocess.PIPE,
            env={**os.environ, "PYTHONPATH": str(SRC)},
        )
        try:
            assert child.stdout is not None
            assert child.stdout.readline().strip() == b"ready"
            threading.Event().wait(0.3)  # let it get inside the slow call
            child.send_signal(signal.SIGTERM)
            assert child.wait(WITHIN_SECONDS) == 128 + signal.SIGTERM
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
            if child.stdout is not None:
                child.stdout.close()
        lflag = termios.tcgetattr(slave)[3]
        assert lflag & termios.ECHO, "the terminal was left without echo"
        assert lflag & termios.ICANON, "the terminal was left in cbreak mode"
    finally:
        os.close(master)
        os.close(slave)
