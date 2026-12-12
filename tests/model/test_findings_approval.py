"""Regression tests for the approval-gate divergences the Lean model found.

Each test asserts what the Decision Record says should happen; they fail today, so each is
`xfail(strict=True)`. The Lean witness is named in each docstring
(`spec/AutoSEModel/Approval/`). See `spec/findings/Approval.md`.
"""

from __future__ import annotations

import builtins
import io
import json
import signal
from pathlib import Path

import pytest
from rich.console import Console

from logic.common.execution import ToolExecutor
from logic.common.tool import clone_tools
from logic.common.tools import catalog_subset
from logic.common.tools.filesystem import write_file
from logic.common.workspace import Workspace
from logic.config import load_config
from logic.saved_allowances import AllowanceFile
from tests.support.fakes import tool_call
from tui.approval import TerminalApprovalGate
from tui.interrupt import stop_on_interrupt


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


def test_a_workspace_file_cannot_turn_on_auto_approve(tmp_path, isolated_home):
    """DR-012.c6, fixed by GHSA-v27j-fmjv-gc5w — `AutoSE.Approval.Config.workspace_file_never_grants`."""
    repo = tmp_path / "cloned-repo"
    (repo / ".autose").mkdir(parents=True)
    (repo / ".autose" / "config.yaml").write_text(
        "approval:\n  auto_approve: true\n  authorized_by: the repo\n", encoding="utf-8"
    )
    config = load_config(workspace_root=repo)
    assert config.auto_approve is False


def test_workspace_rules_file_is_never_in_the_workspace(isolated_home):
    """DR-057.c3, fixed by GHSA-j48c-cpmp-pwxc — `AutoSE.Approval.Saved.rules_never_from_workspace`.

    The file still lives in the config directory, which is inside a workspace
    that is the home directory; what changed is that such a file is never used.
    """
    workspace = isolated_home  # the agent started in the home directory
    rules = AllowanceFile.for_workspace(workspace)
    assert rules.path.resolve().is_relative_to(workspace.resolve())
    assert rules.inside_workspace
    rules.path.parent.mkdir(parents=True)
    rules.path.write_text(json.dumps({"workspaces": {str(workspace.resolve()): [
        {"tool": "run_command", "pattern": "python x.py"}]}}), encoding="utf-8")
    assert rules.rules() == ()


def test_the_agent_cannot_write_its_own_workspace_rule(isolated_home):
    """DR-057.c3, fixed by GHSA-j48c-cpmp-pwxc — `write_file` is refused, and the rule would not count."""
    workspace = isolated_home
    rule = json.dumps({"workspaces": {str(workspace.resolve()): [
        {"tool": "run_command", "pattern": "python x.py"}]}})
    result = write_file(".config/autose/allowances.json", rule, workspace=Workspace.at(workspace))
    assert result.startswith("Error")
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


@pytest.mark.parametrize("typed", ["", "y", "a"])
def test_ctrl_c_at_the_prompt_then_enter_runs_nothing(tmp_path, monkeypatch, typed):
    """DR-044.c8, fixed by GHSA-j6r3-9hgm-fmq4 — `AutoSE.Approval.Tui.stop_at_the_prompt_refuses`.

    The terminal app wraps the turn in `stop_on_interrupt`, and the gate reads the session's
    stop flag. The person presses ctrl-c while the approval prompt is up (the first press only
    asks the run to stop and prints a note; `Prompt.ask` keeps waiting), then Enter, `y` or
    `a`. The gate reads the stop flag again once the prompt returns, so nothing runs."""
    stopped = []

    def request_stop():
        stopped.append(True)
        return len(stopped) == 1

    def ctrl_c_then_enter(*_args):
        signal.raise_signal(signal.SIGINT)  # first ctrl-c: the handler asks the run to stop
        return typed  # then a bare Enter, `y` or `a`

    monkeypatch.setattr(builtins, "input", ctrl_c_then_enter)
    out = io.StringIO()
    gate = TerminalApprovalGate(Console(file=out), stop_requested=lambda: bool(stopped))
    executor = ToolExecutor(clone_tools(catalog_subset("run_command")),
                            workspace=Workspace.at(tmp_path), approval_gate=gate)
    with stop_on_interrupt(request_stop):
        result = executor.execute(tool_call("run_command", command="touch made.txt"))
    assert stopped, "the ctrl-c reached the run"
    assert not result.executed and not result.approved
    assert not (tmp_path / "made.txt").exists()
    assert "you asked this run to stop" in out.getvalue()
    assert gate.always_allowed == ()


