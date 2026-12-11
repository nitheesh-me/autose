"""Withheld regression tests for DR-085: Plan and Design writing through the shell (Tools-901),
and an outside path inside a quoted argument (Tools-902); and for DR-030, `search_files` running
a backtracking pattern with nothing to stop it (Tools-903).

Strict xfail until fixed. Lean: `AutoSE.Tools.SlipsWitness`.
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace

#: Where each finding is reported (private security advisories).
REPORTS = {901: "GHSA-x638-jpj2-3m7x", 902: "GHSA-29vr-ww96-qrqg", 903: "GHSA-p6jh-83vx-6xxf"}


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
