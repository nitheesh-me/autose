"""Regression tests for GHSA-r238-5fvh-pr53: a model argument cannot set a configured cap (DR-030.c910,
DR-030.c7, DR-007.c1). Lean: `AutoSE.Tools.unoffered_arguments_refused`, `configured_timeout_holds`.
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace


def _execute_stage(tmp_path, gate_answer=True, command_timeout=1):
    """Execute's real tools behind the real executor, with a recording approval gate."""
    from logic.common.approval import ApprovalDecision
    from logic.common.execution import ToolExecutor
    from logic.common.processes import ProcessManager
    from logic.workflows.stages import STAGES, StageAgent

    asked = []

    class Gate:
        def request(self, request):
            asked.append(request)
            return ApprovalDecision(approved=gate_answer)

    workspace = Workspace.at(tmp_path)
    agent = StageAgent(STAGES["execute"], workspace=workspace, model=None,
                       processes=ProcessManager(), command_timeout=command_timeout)
    return ToolExecutor(agent._tools, workspace=workspace, approval_gate=Gate()), asked


@pytest.mark.parametrize("name, arguments", [
    ("run_command", {"command": "exec sleep 3", "timeout": -1}),
    ("run_command", {"command": "echo x", "timeout": 600}),
    ("edit_file", {"path": "big.txt", "max_edits_per_call": -1,
                   "edits": [{"old_str": f"line {i}\n", "new_str": f"LINE {i}\n"}
                             for i in range(100, 130)]}),
    ("read_file", {"path": "big.txt", "max_chars": -1}),
    ("process_output", {"process_id": "p1", "wait": 600}),
])
def test_a_model_argument_cannot_set_a_configured_cap(tmp_path, name, arguments):
    """DR-030.c910, fixed by GHSA-r238-5fvh-pr53 — `AutoSE.Tools.unoffered_arguments_refused`.

    A cap the stage binds (`timeout`, `max_edits_per_call`, `max_chars`, `wait`) is not in the
    tool's schema; a call that names one is refused before anybody is asked, and nothing runs.
    """
    from logic.inference.types import ToolCall

    (tmp_path / "big.txt").write_text("".join(f"line {i}\n" for i in range(3000)))
    executor, asked = _execute_stage(tmp_path)
    result = executor.execute(ToolCall(id="c", name=name, arguments=arguments))
    assert result.content.startswith(f"Error: invalid arguments for tool '{name}'"), result.content
    assert result.started is False
    assert asked == []
    assert "LINE" not in (tmp_path / "big.txt").read_text()


def test_the_configured_timeout_still_applies(tmp_path):
    """DR-030.c7 — `AutoSE.Tools.configured_timeout_holds`: the command runs with the configured
    one second, and the schema's own arguments still work."""
    from logic.inference.types import ToolCall

    executor, asked = _execute_stage(tmp_path)
    result = executor.execute(ToolCall(id="c", name="run_command",
                                       arguments={"command": "exec sleep 3", "cwd": "."}))
    assert "timed out after 1" in result.content
    assert len(asked) == 1
