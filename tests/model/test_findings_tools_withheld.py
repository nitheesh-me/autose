"""Regression tests for four findings fixed through security advisories, withheld from this
branch until the advisories were published: for DR-085, Plan and Design writing through the
shell (Tools-901) and an outside path inside a quoted argument (Tools-902); for DR-030,
`search_files` running a backtracking pattern with nothing to stop it (Tools-903); and for
DR-084, a path glued to a short option that is never checked (Tools-904).
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace

#: Where each finding was reported (security advisories, now published).
REPORTS = {901: "GHSA-x638-jpj2-3m7x", 902: "GHSA-29vr-ww96-qrqg", 903: "GHSA-p6jh-83vx-6xxf",
           904: "GHSA-xh7p-7qm4-2rm3"}


@pytest.mark.parametrize("command", [
    "perl -pi -e 's/1/2/' agent.py",
    "sed --in-place 's/1/2/' agent.py",
    "ls\nperl -pi -e 's/1/2/' agent.py",
])
def test_plan_refuses_a_command_that_writes(tmp_path, command):
    """DR-085.c29, fixed by GHSA-x638-jpj2-3m7x."""
    from logic.common.processes import ProcessManager
    from logic.common.tools.shell import run_command
    from logic.workflows.stages import _reading_shell

    (tmp_path / "agent.py").write_text("a = 1\n")
    manager = ProcessManager()
    guarded = _reading_shell(lambda command="", **kw: run_command(
        command, workspace=Workspace(tmp_path), processes=manager), "Plan")
    guarded(command)
    assert (tmp_path / "agent.py").read_text() == "a = 1\n"


def test_a_quoted_outside_path_is_refused_as_before(tmp_path):
    """DR-085.c30, fixed by GHSA-29vr-ww96-qrqg."""
    from logic.common.tools.shell import refuse_escaping_command

    assert refuse_escaping_command(
        """python3 -c "print(open('/etc/hostname').read())" """, root=tmp_path) is not None


def test_a_backtracking_search_leaves_the_process_responsive(tmp_path):
    """DR-030.c901, fixed by GHSA-p6jh-83vx-6xxf.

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


@pytest.mark.parametrize("command", [
    "file -f/etc/hostname",
    "grep -c -f/etc/hostname -e zz a.txt",
    "sort -o{outside}/sorted.txt a.txt",
    "cp -t{outside} a.txt",
])
def test_a_path_glued_to_a_short_option_is_checked(tmp_path, command):
    """DR-084.c7, fixed by GHSA-xh7p-7qm4-2rm3.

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
