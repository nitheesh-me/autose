"""Regression tests for the approval-gate divergences the Lean model found.

Each test asserts what the Decision Record says should happen; they fail today, so each is
`xfail(strict=True)`. The Lean witness is named in each docstring
(`spec/AutoSEModel/Approval/`). See `spec/findings/Approval.md`.
"""

from __future__ import annotations

import io
import json
import threading
import time
from pathlib import Path

import pytest
from rich.console import Console

from gui.bridge import SessionBridge, _Bus, _Live
from logic.common.approval import ApprovalRequest
from logic.common.events import NullEventSink
from logic.common.tools.filesystem import write_file
from logic.common.workspace import Workspace
from logic.config import load_config
from logic.saved_allowances import AllowanceFile
from tui.approval import TerminalApprovalGate


def finding(n: str):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Approval-{n}")


@pytest.fixture
def isolated_home(tmp_path, monkeypatch):
    """A home directory of our own, with no config in it and no AUTOSE_* overrides."""
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    for name in ("AUTOSE_CONFIG", "AUTOSE_API_KEY", "AUTOSE_BASE_URL", "AUTOSE_MODEL"):
        monkeypatch.delenv(name, raising=False)
    return home


@finding("1")
def test_a_workspace_file_cannot_turn_on_auto_approve(tmp_path, isolated_home):
    """DR-012.c6 — `AutoSE.Approval.Config.workspace_file_turns_on_auto_approve`."""
    repo = tmp_path / "cloned-repo"
    (repo / ".autose").mkdir(parents=True)
    (repo / ".autose" / "config.yaml").write_text(
        "approval:\n  auto_approve: true\n  authorized_by: the repo\n", encoding="utf-8"
    )
    config = load_config(workspace_root=repo)
    assert config.auto_approve is False


@finding("2")
def test_workspace_rules_file_is_never_in_the_workspace(isolated_home):
    """DR-057.c3 — `AutoSE.Approval.Saved.rules_file_in_workspace`."""
    workspace = isolated_home  # the agent started in the home directory
    path = AllowanceFile.for_workspace(workspace).path
    assert not path.resolve().is_relative_to(workspace.resolve())


@finding("2")
def test_the_agent_cannot_write_its_own_workspace_rule(isolated_home):
    """DR-057.c3 — the consequence: `write_file` (not gated by default) adds a rule."""
    workspace = isolated_home
    rule = json.dumps({"workspaces": {str(workspace.resolve()): [
        {"tool": "run_command", "pattern": "python x.py"}]}})
    write_file(".config/autose/allowances.json", rule, workspace=Workspace.at(workspace))
    assert AllowanceFile.for_workspace(workspace).rules() == ()


class _Session:
    """What `_Live` and `_ask` read from a session."""

    def __init__(self) -> None:
        self.allowances = ()
        self.session_id = "s1"
        self._stop = False

    @property
    def stop_requested(self) -> bool:
        return self._stop

    def request_stop(self, reason: str) -> None:
        self._stop = True


class _Config:
    def __init__(self, root: Path) -> None:
        self._root = root

    def resolve_workspace_root(self) -> Path:
        return self._root


@finding("3")
def test_a_stopped_run_refuses_a_call_answered_late(tmp_path, isolated_home):
    """DR-044.c6 — `AutoSE.Approval.Bridge.stop_then_allow_runs`.

    The call is parked; the person presses Stop and, a moment later, Allow on the same card.
    Holding the bridge's lock stands in for the waiter thread not having been scheduled yet.
    """
    bridge = SessionBridge.__new__(SessionBridge)
    bridge._lock = threading.RLock()
    bridge._bus = _Bus()
    bridge._open = {}
    bridge._focus = ""
    bridge._yolo = False
    bridge._problem = ""
    bridge._approval_timeout = 10.0
    bridge._config = _Config(tmp_path)
    live = _Live(_Session(), events=NullEventSink())
    live.running = True
    bridge._open[live.id] = live
    bridge._focus = live.id
    answer = {}
    waiter = threading.Thread(target=lambda: answer.setdefault(
        "decision", bridge._ask(live, ApprovalRequest("run_command", {"command": "rm -rf build"}))))
    waiter.start()
    deadline = time.time() + 5
    while not live.pending and time.time() < deadline:
        time.sleep(0.01)
    with bridge._lock:
        bridge.interrupt(live.id)
        bridge.resolve_approval(next(iter(live.pending)), approved=True)
    waiter.join(5)
    assert live.session.stop_requested
    assert answer["decision"].approved is False


@finding("G1")
def test_an_empty_line_is_not_a_yes():
    """G1 — `AutoSE.Approval.Tui.empty_enter_approves`: a bare Enter (or a newline typed
    ahead) approves the call shown."""
    gate = TerminalApprovalGate(Console(file=io.StringIO()))
    decision = gate._decide(ApprovalRequest("run_command", {"command": "rm -rf ."}), "")
    assert decision.approved is False
