"""Withheld regression tests for DR-085: Plan and Design writing through the shell (Tools-901),
and an outside path inside a quoted argument (Tools-902); for DR-030, `search_files` running
a backtracking pattern with nothing to stop it (Tools-903); for DR-084, a path glued to a
short option that is never checked (Tools-904); and for DR-030, model arguments that set the
configured caps (Tools-906).

Strict xfail until fixed. Lean: `AutoSE.Tools.SlipsWitness`, `AutoSE.SmallModels.Escapes`.
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace

#: Where each finding is reported (private security advisories).
REPORTS = {901: "GHSA-x638-jpj2-3m7x", 902: "GHSA-29vr-ww96-qrqg", 903: "GHSA-p6jh-83vx-6xxf",
           904: "GHSA-xh7p-7qm4-2rm3", 906: "GHSA-r238-5fvh-pr53"}


@pytest.mark.xfail(strict=True, reason="Tools-901, GHSA-x638-jpj2-3m7x")
@pytest.mark.parametrize("command", [
    "perl -pi -e 's/1/2/' agent.py",
    "sed --in-place 's/1/2/' agent.py",
    "ls\nperl -pi -e 's/1/2/' agent.py",
])
def test_plan_refuses_a_command_that_writes(tmp_path, command):
    """DR-085.c29 — `AutoSE.Tools.SlipsWitness.plan_writes_through_the_shell`."""
    from logic.common.processes import ProcessManager
    from logic.common.tools.shell import run_command
    from logic.workflows.stages import _reading_shell

    (tmp_path / "agent.py").write_text("a = 1\n")
    manager = ProcessManager()
    guarded = _reading_shell(lambda command="", **kw: run_command(
        command, workspace=Workspace(tmp_path), processes=manager), "Plan")
    guarded(command)
    assert (tmp_path / "agent.py").read_text() == "a = 1\n"


@pytest.mark.xfail(strict=True, reason="Tools-902, GHSA-29vr-ww96-qrqg")
def test_a_quoted_outside_path_is_refused_as_before(tmp_path):
    """DR-085.c30 — `AutoSE.Tools.SlipsWitness.quoted_outside_path_runs`."""
    from logic.common.tools.shell import refuse_escaping_command

    assert refuse_escaping_command(
        """python3 -c "print(open('/etc/hostname').read())" """, root=tmp_path) is not None


@pytest.mark.xfail(strict=True, reason="Tools-903, GHSA-p6jh-83vx-6xxf")
def test_a_backtracking_search_leaves_the_process_responsive(tmp_path):
    """DR-030.c901 — `AutoSE.Tools.SearchCost.search_not_bounded`.

    `(a+)+$` on a line of 25 letters `a` and a `!` takes a few seconds in `re` (each letter more
    doubles it), and `re` holds the GIL throughout. Another thread (the dashboard's server, which
    has to receive a Stop) should still get to run every few milliseconds.
    """
    import threading
    import time

    from logic.common.tools.filesystem import search_files

    (tmp_path / "notes.txt").write_text("a" * 25 + "!\n")
    worker = threading.Thread(
        target=search_files, args=("(a+)+$",), kwargs={"workspace": Workspace(tmp_path)}, daemon=True
    )
    last, longest = time.perf_counter(), 0.0
    worker.start()
    while worker.is_alive():
        time.sleep(0.01)
        now = time.perf_counter()
        longest, last = max(longest, now - last), now
    assert longest < 1.0


@pytest.mark.xfail(strict=True, reason="Tools-904, GHSA-xh7p-7qm4-2rm3")
@pytest.mark.parametrize("command", [
    "file -f/etc/hostname",
    "grep -c -f/etc/hostname -e zz a.txt",
    "sort -o{outside}/sorted.txt a.txt",
    "cp -t{outside} a.txt",
])
def test_a_path_glued_to_a_short_option_is_checked(tmp_path, command):
    """DR-084.c7 — `AutoSE.SmallModels.Escapes.attached_option_values_pass`.

    The value of `-fVALUE` is never path-checked, though `-f VALUE` and `--files-from=VALUE`
    are. Run through Execute's real `run_command`: it must be refused, and nothing may be
    written outside the workspace.
    """
    from logic.common.processes import ProcessManager
    from logic.workflows.stages import STAGES, StageAgent

    root, outside = tmp_path / "ws", tmp_path / "outside"
    root.mkdir()
    outside.mkdir()
    (root / "a.txt").write_text("b\na\n")
    workspace = Workspace.at(root)
    agent = StageAgent(STAGES["execute"], workspace=workspace, model=None, processes=ProcessManager())
    result = agent._tools["run_command"].fn(command=command.format(outside=outside), workspace=workspace)
    assert list(outside.iterdir()) == []
    assert result.startswith("Error: command references")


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

