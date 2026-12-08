"""Closing the terminal window ends the app, even at its prompt (DR-062, #95).

These run the real `autose` on a pseudo-terminal: the line editor, the signal
handlers and the hang-up are all the real ones. Before #95, closing the
terminal while the app waited at its prompt left it at 100% CPU for ever,
deaf to SIGTERM, with the `finally` that stops what it started never run.
"""

from __future__ import annotations

import os
import signal
import sys
import threading
from pathlib import Path

import pytest

pty = pytest.importorskip("pty")

SRC = Path(__file__).resolve().parents[1] / "src"
PROMPT = b"ctrl-d exits"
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


def _read_until_prompt(master: int) -> None:
    seen = b""
    while PROMPT not in seen:
        chunk = os.read(master, 4096)
        assert chunk, f"the app ended before its prompt: {seen[-500:]!r}"
        seen += chunk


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
