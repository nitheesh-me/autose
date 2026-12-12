"""Withheld regression tests for DR-085: Plan and Design writing through the shell (Tools-901),
and an outside path inside a quoted argument (Tools-902); for DR-030, `search_files` running
a backtracking pattern with nothing to stop it (Tools-903); and for DR-084, a path glued to a
short option that is never checked (Tools-904).

Strict xfail until fixed. Lean: `AutoSE.Tools.SlipsWitness`, `AutoSE.SmallModels.Escapes`.
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace

#: Where each finding is reported (private security advisories).
REPORTS = {901: "GHSA-x638-jpj2-3m7x", 902: "GHSA-29vr-ww96-qrqg", 903: "GHSA-p6jh-83vx-6xxf",
           904: "GHSA-xh7p-7qm4-2rm3"}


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


@pytest.mark.parametrize("command", [
    "file -f/etc/hostname",
    "grep -c -f/etc/hostname -e zz a.txt",
    "grep -cf/etc/hostname a.txt",
    "sort -o{outside}/sorted.txt a.txt",
    "cp -t{outside} a.txt",
    "cp -t../outside a.txt",
    "sort -o~/sorted.txt a.txt",
])
@pytest.mark.parametrize("background", [False, True])
def test_a_path_glued_to_a_short_option_is_checked(tmp_path, command, background):
    """DR-084.c910, fixed by GHSA-xh7p-7qm4-2rm3 — `AutoSE.SmallModels.Escapes.glued_option_values_checked`.

    The value of `-fVALUE` was never path-checked, though `-f VALUE` and `--files-from=VALUE`
    were. Run through Execute's real `run_command`, in the foreground and the background: it
    is refused, and nothing is written outside the workspace.
    """
    from logic.common.processes import ProcessManager
    from logic.workflows.stages import STAGES, StageAgent

    root, outside = tmp_path / "ws", tmp_path / "outside"
    root.mkdir()
    outside.mkdir()
    (root / "a.txt").write_text("b\na\n")
    workspace = Workspace.at(root)
    agent = StageAgent(STAGES["execute"], workspace=workspace, model=None, processes=ProcessManager())
    result = agent._tools["run_command"].fn(
        command=command.format(outside=outside), background=background, workspace=workspace)
    assert list(outside.iterdir()) == []
    assert result.startswith("Error: command references")


@pytest.mark.parametrize("command", [
    "grep cd -f/etc/hostname a.txt",
    "cat cd /etc/hostname",
    "sort cd -o/tmp/x a.txt",
    'file -f"/etc/hostname" \\',
    'cat "/etc/hostname" \\',
    "file -f/e\\\ntc/hostname",
    "tar -C/ -xf a.tar",
    "cp -t/ a.txt", "mv -t/ a.txt", "unzip -d/ a.zip", "cut -d/ -f2 a.txt",
    "file < cd -f/etc/hostname", "echo x > cd -f/etc/hostname", "sort <cd -o/tmp/x a.txt",
    'file -f"/e"tc/hostname \\', 'cat "/e"tc/hostname \\',
    'grep "(" cd -f/etc/hostname a.txt', 'grep ";" cd -f/etc/hostname a.txt',
    'grep "|" cd -f/etc/hostname a.txt', 'grep "&&" cd -f/etc/hostname a.txt',
    "cat /e\\tc/hostname \\", 'cat "x" /e\\tc/hostname \\',
])
def test_review_round_1_forms_are_refused(tmp_path, command):
    """DR-084.c910, found by the fix's review: a word after a `cd` that is only an argument or a
    file name, a command whose quotes do not balance, a path split by a backslash-newline, and a
    glued `/` after any option."""
    from logic.common.tools.shell import refuse_escaping_command

    assert refuse_escaping_command(command, root=tmp_path, cwd=tmp_path) is not None


@pytest.mark.parametrize("command", [
    "ls -la", "head -n5 a.txt", "sort -o./sorted.txt a.txt", "gcc -I./inc -c a.c",
    "grep -e/api a.txt", "cp -tsub a.txt", "tar -cf./a.tar a.txt",
    "cd sub && ls", "ls && cd sub", "echo hi # don't",
])
def test_a_glued_value_inside_the_workspace_is_not_refused(tmp_path, command):
    """DR-084.c910: a glued value is judged like any other path, by where it lands; `/api` names
    nothing on the machine, as `grep "/api"` did not."""
    from logic.common.tools.shell import refuse_escaping_command

    (tmp_path / "sub").mkdir()
    assert refuse_escaping_command(command, root=tmp_path, cwd=tmp_path) is None
