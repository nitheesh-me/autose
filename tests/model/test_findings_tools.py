"""Regression tests for the tool-layer divergences the Lean model found (`spec/findings/Tools.md`).

Each test asserts what the Decision Record says. They fail today, so each is marked
`xfail(strict=True)`: a fix turns it into an unexpected pass, which fails the suite until the
marker is removed. The matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import ast
import subprocess
from pathlib import Path

import pytest

from logic.common.agent import BaseAgent
from logic.common.approval import AutoApproveGate
from logic.common.events import RecordingEventSink
from logic.common.execution import ToolExecutor
from logic.common.tool_output import BoundedToolOutput
from logic.common.tools import catalog_subset
from logic.common.tools.git import git_diff
from logic.common.workspace import Workspace
from logic.inference.types import ToolCall
from logic.workflows.stages import STAGES
from tests.support.fakes import (
    RecordingApprovalGate,
    ScriptedChatModel,
    answer,
    calls,
    tool_call,
)

SRC = Path(__file__).resolve().parents[2] / "src"


def finding(n: int):
    return pytest.mark.xfail(strict=True, raises=AssertionError, reason=f"model finding, Tools-{n}")


@finding(1)
def test_preview_keeps_head_and_tail_under_a_small_cap():
    """DR-011.c2 — `AutoSE.Tools.Output.small_cap_preview_has_no_head_or_tail`."""
    out, _ = BoundedToolOutput(max_chars=100).apply("run_command", {}, "@" * 300)
    assert out.startswith("@") and out.endswith("@")
    assert len(out) <= 100


class _Stage(BaseAgent):
    name = "test-stage"

    def system_prompt(self) -> str:
        return "You are a test stage."


@finding(2)
def test_a_denied_command_does_not_clear_the_failed_write_record(tmp_path):
    """DR-070.c5 — `AutoSE.Tools.FailedWrite.denied_command_clears_record`."""
    (tmp_path / "t.py").write_text("a\n")
    bad = calls(tool_call("edit_file", path="t.py", edits=[{"old_str": "zzz", "new_str": "y"}]))
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel([bad, calls(tool_call("run_command", command="echo hi")), bad,
                                 answer("done")]),
        tools=catalog_subset("edit_file", "run_command"),
        workspace=Workspace.at(tmp_path), events=events,
        approval_gate=RecordingApprovalGate(default=False),
    )
    agent.run("go")
    runs = sum(1 for e in events.of_type("tool_called") if e.data.get("tool") == "edit_file")
    assert runs == 1  # the second send is refused: nothing ran, no write succeeded


def _run_in_stage(stage: str, root: Path, command: str) -> None:
    executor = ToolExecutor(catalog_subset(*STAGES[stage].tool_names),
                            workspace=Workspace(root), approval_gate=AutoApproveGate(authorized_by="test"))
    executor.execute(ToolCall(id="c", name="run_command", arguments={"command": command}))


@finding(3)
def test_design_stage_writes_only_decision_records(tmp_path):
    """DR-008.c3 — `AutoSE.Tools.Stages.design_stage_can_write_anywhere`."""
    _run_in_stage("design", tmp_path, "echo x > notes.md")
    assert not (tmp_path / "notes.md").exists()


@finding(4)
def test_plan_stage_is_read_only(tmp_path):
    """DR-008.c4 — `AutoSE.Tools.Stages.plan_stage_not_read_only`."""
    _run_in_stage("plan", tmp_path, "echo x > app.py")
    assert not (tmp_path / "app.py").exists()


@pytest.mark.xfail(strict=True, raises=AssertionError,
                   reason="model finding, nitheesh-me/autose#16")
def test_validate_stage_has_no_write_tool():
    """DR-008.c6 — `AutoSE.Tools.Stages.validate_has_write_file`."""
    assert not STAGES["validate"].can_write


@finding(5)
def test_git_pathspec_cannot_name_a_file_outside_the_workspace(tmp_path):
    """DR-025.c3 — `AutoSE.Tools.Git.pathspec_magic_escapes`."""
    repo = tmp_path / "repo"
    (repo / "ws").mkdir(parents=True)
    git = ["git", "-c", "user.email=a@b", "-c", "user.name=a"]
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
    (repo / "secret.txt").write_text("secret\n")
    (repo / "ws" / "a.txt").write_text("a\n")
    subprocess.run(["git", "add", "."], cwd=repo, check=True)
    subprocess.run([*git, "commit", "-qm", "init"], cwd=repo, check=True)
    (repo / "secret.txt").write_text("changed\n")
    result = git_diff(":/secret.txt", workspace=Workspace(repo / "ws"))
    assert "secret" not in result


def _unstripped_sites() -> list[str]:
    found = []
    for path in sorted(SRC.rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and ast.unparse(node.func) in (
                    "subprocess.run", "subprocess.Popen"):
                if not any(k.arg == "env" for k in node.keywords) and \
                        "taskkill" not in ast.unparse(node):
                    found.append(f"{path.name}:{node.lineno}")
            elif isinstance(node, ast.Attribute) and ast.unparse(node) == "webbrowser.open":
                found.append(f"{path.name}:{node.lineno}")
    return found


@finding(6)
def test_every_child_gets_the_stripped_environment():
    """DR-073.c1 / DR-073.c3 — `AutoSE.Tools.Env.browser_inherits`."""
    assert _unstripped_sites() == []
