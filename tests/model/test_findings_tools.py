"""Regression tests for the tool-layer divergences the Lean model found (`spec/findings/Tools.md`).

Each test asserts what the Decision Record says. They fail today, so each is marked
`xfail(strict=True)`: a fix turns it into an unexpected pass, which fails the suite until the
marker is removed. The matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

from logic.common.agent import BaseAgent
from logic.common.approval import AutoApproveGate
from logic.common.events import RecordingEventSink
from logic.common.execution import ToolExecutor
from logic.common.tool_output import BoundedToolOutput
from logic.common.tools import catalog_subset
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


#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#57', 2: 'nitheesh-me/autose#58', 3: 'nitheesh-me/autose#59', 4: 'nitheesh-me/autose#59', 7: 'nitheesh-me/autose#71', 8: 'nitheesh-me/autose#72', 9: 'nitheesh-me/autose#73', 10: 'nitheesh-me/autose#74'}
# Tools-5 and Tools-6 are reported privately.


def finding(n: int):
    return pytest.mark.xfail(strict=True, raises=AssertionError, reason=f"model finding, Tools-{n} ({REPORTS.get(n, 'not filed')})")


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


def test_a_denied_command_does_not_clear_the_failed_write_record(tmp_path):
    """DR-070.c5, fixed by nitheesh-me/autose#58 — `AutoSE.Tools.FailedWrite.record_cleared_only_by_what_can_change_files`."""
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




@finding(7)
def test_a_lookalike_space_gets_a_note():
    """DR-085.c20 — `AutoSE.Tools.Slips.thin_space_unnoted`."""
    from logic.common.tools.invisible import invisible_note

    assert invisible_note("price: 100") != ""  # U+2009 THIN SPACE looks like a space
    assert "U+2009" in invisible_note("a b‎​⁠﻿")


@finding(8)
def test_an_append_is_not_checked(tmp_path):
    """DR-085.c13 — `AutoSE.Tools.Slips.first_append_checked`."""
    from logic.common.tools.filesystem import write_file

    first = write_file("agent.py", "def answer(\n", append=True, workspace=Workspace(tmp_path))
    assert "no longer parses" not in first


@finding(9)
def test_unparseable_edits_text_says_where_it_breaks(tmp_path):
    """DR-085.c15 — `AutoSE.Tools.Slips.trailing_text_unlocated`."""
    from logic.common.tools.editing import edit_file

    (tmp_path / "x.py").write_text("a = 1\n")
    out = edit_file("x.py", '[{"old_str": "a = 1", "new_str": "a = 2"}] then',
                    workspace=Workspace(tmp_path))
    assert out.startswith("Error") and "at character" in out


@finding(10)
def test_a_moved_background_command_says_so(tmp_path):
    """DR-085.c22 — `AutoSE.Tools.Slips.background_move_unsaid`."""
    from logic.common.processes import ProcessManager
    from logic.common.tools.shell import run_command

    root = tmp_path / "runs" / "ws"
    root.mkdir(parents=True)
    manager = ProcessManager()
    try:
        out = run_command("sleep 3", cwd=str(tmp_path / "other" / "ws"), background=True,
                          workspace=Workspace(root), processes=manager)
    finally:
        manager.stop_all()
    assert "Started in the background" in out
    assert "Ran in the workspace root" in out
