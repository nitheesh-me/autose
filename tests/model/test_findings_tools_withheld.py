"""Withheld regression tests for DR-085: Plan and Design writing through the shell (Tools-901),
and an outside path inside a quoted argument (Tools-902); for DR-030, `search_files` running
a backtracking pattern with nothing to stop it (Tools-903); for DR-084, a path glued to a
short option that is never checked (Tools-904); and for DR-051, `list_files` and `search_files`
reading past the workspace (Tools-905).

Strict xfail until fixed. Lean: `AutoSE.Tools.SlipsWitness`, `AutoSE.SmallModels.Escapes`.
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace

#: Where each finding is reported (private security advisories).
REPORTS = {901: "GHSA-x638-jpj2-3m7x", 902: "GHSA-29vr-ww96-qrqg", 903: "GHSA-p6jh-83vx-6xxf",
           904: "GHSA-xh7p-7qm4-2rm3", 905: "GHSA-3pfj-322f-pvrm"}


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


def _outside_layout(tmp_path):
    """A workspace `ws` beside a folder `outside` holding a marker, linked from inside twice."""
    root, outside = tmp_path / "ws", tmp_path / "outside"
    (root / "sub").mkdir(parents=True)
    outside.mkdir()
    (outside / "secret.txt").write_text("MARKER-OUTSIDE secret\n")
    (root / "sub" / "a.txt").write_text("inside secret\n")
    (root / "leak.txt").symlink_to(outside / "secret.txt")
    (root / "linkdir").symlink_to(outside, target_is_directory=True)
    return Workspace.at(root), outside


@pytest.mark.parametrize("directory, pattern, recursive", [
    (".", "../*", False),
    (".", "../outside/*", True),
    ("sub", "../../*", False),
    (".", "linkdir/*", False),
    (".", "linkdir/*", True),
    (".", "{outside}/*", False),
    (".", "sub/../../outside/*", False),
])
def test_list_files_stays_inside(tmp_path, directory, pattern, recursive):
    """DR-051.c910, fixed by GHSA-3pfj-322f-pvrm — `AutoSE.Tools.Listing.listing_stays_inside`.

    A pattern that climbs out, is absolute, or goes through a symlinked folder lists nothing
    outside the workspace.
    """
    from logic.common.tools.filesystem import list_files

    workspace, outside = _outside_layout(tmp_path)
    result = list_files(directory, pattern.format(outside=outside), recursive, workspace=workspace)
    assert "secret.txt" not in result
    assert result.startswith(("Error: pattern must stay inside", "No files matching")), result


def test_search_files_skips_a_link_to_outside(tmp_path):
    """DR-051.c910, fixed by GHSA-3pfj-322f-pvrm: a symlinked file whose target is outside is not
    read; the workspace's own match is still found."""
    from logic.common.tools.filesystem import search_files

    workspace, _ = _outside_layout(tmp_path)
    result = search_files("secret", workspace=workspace)
    assert "MARKER-OUTSIDE" not in result
    assert "sub/a.txt:1: inside secret" in result


@pytest.mark.parametrize("pattern, recursive, shown", [
    ("*", False, "leak.txt\nlinkdir\nsub"),
    ("*.txt", True, "leak.txt\nsub/a.txt"),
    ("sub/*", False, "sub/a.txt"),
    ("**/a.txt", False, "sub/a.txt"),
])
def test_list_files_inside_is_unchanged(tmp_path, pattern, recursive, shown):
    """Listings inside the workspace are as before; a link is still listed by name."""
    from logic.common.tools.filesystem import list_files

    workspace, _ = _outside_layout(tmp_path)
    assert list_files(".", pattern, recursive, workspace=workspace) == shown


def test_a_pattern_led_by_a_tilde_is_an_ordinary_name(tmp_path):
    """`glob` does not expand `~`: `~$report.docx` (a Word lock file) is listed."""
    from logic.common.tools.filesystem import list_files

    workspace, _ = _outside_layout(tmp_path)
    (workspace.root / "~$report.docx").write_text("x")
    assert list_files(".", "~$*", workspace=workspace) == "~$report.docx"


def test_kept_check_scripts_skip_a_link_to_outside(tmp_path):
    """GHSA-3pfj-322f-pvrm, review: Validate's kept checks do not read through a link."""
    from logic.workflows.staged import VALIDATE_SCRATCH_DIRECTORY, _keep_checks

    workspace, outside = _outside_layout(tmp_path)
    scratch = workspace.root / VALIDATE_SCRATCH_DIRECTORY
    scratch.mkdir()
    (scratch / "check.py").write_text("print(1)\n")
    (scratch / "leak.py").symlink_to(outside / "secret.txt")
    kept: dict[str, str] = {}
    _keep_checks(workspace, kept)
    assert kept == {"check.py": "print(1)\n"}


def test_search_files_reads_a_link_inside(tmp_path):
    """A link whose target is inside is still searched."""
    from logic.common.tools.filesystem import search_files

    workspace, _ = _outside_layout(tmp_path)
    (workspace.root / "inner.txt").symlink_to(workspace.root / "sub" / "a.txt")
    assert "inner.txt:1: inside secret" in search_files("secret", workspace=workspace)


def test_a_folder_swapped_for_a_link_after_the_check_is_not_read(tmp_path, monkeypatch):
    """GHSA-3pfj-322f-pvrm, review: the file opened must be the one that was checked. Here the
    folder `sub` becomes a link to the outside folder between the check and the open."""
    import os as os_module

    from logic.common.tools import filesystem

    workspace, outside = _outside_layout(tmp_path)
    (outside / "a.txt").write_text("MARKER-OUTSIDE\n")
    real_open = os_module.open

    def swapping_open(path, flags, *args, **kwargs):
        sub = workspace.root / "sub"
        if not sub.is_symlink():
            sub.rename(workspace.root / "sub-was")
            sub.symlink_to(outside, target_is_directory=True)
        return real_open(path, flags, *args, **kwargs)

    monkeypatch.setattr(filesystem.os, "open", swapping_open)
    assert filesystem.read_inside(workspace.root / "sub" / "a.txt", workspace) is None


def test_a_folder_swapped_right_after_the_first_check_is_not_read(tmp_path, monkeypatch):
    """Review round 3: the swap happens just after the path is first resolved, before the open."""
    from logic.common.tools import filesystem

    workspace, outside = _outside_layout(tmp_path)
    (outside / "a.txt").write_text("MARKER-OUTSIDE\n")
    real_resolve = type(workspace).resolve
    calls = []

    def swapping_resolve(self, path):
        result = real_resolve(self, path)
        calls.append(path)
        sub = self.root / "sub"
        if len(calls) == 1 and not sub.is_symlink():
            sub.rename(self.root / "sub-was")
            sub.symlink_to(outside, target_is_directory=True)
        return result

    monkeypatch.setattr(type(workspace), "resolve", swapping_resolve)
    assert filesystem.read_inside(workspace.root / "sub" / "a.txt", workspace) is None


def test_a_pipe_is_not_opened(tmp_path):
    """Review round 3: a FIFO in the workspace is skipped, not waited on."""
    import os as os_module

    from logic.common.tools.filesystem import read_inside, search_files

    workspace, _ = _outside_layout(tmp_path)
    os_module.mkfifo(workspace.root / "pipe")
    assert read_inside(workspace.root / "pipe", workspace) is None
    assert "sub/a.txt:1: inside secret" in search_files("secret", workspace=workspace)


def test_a_kept_check_that_is_not_utf8_is_not_kept(tmp_path):
    """Review round 3: as before the fix, a check script that is not UTF-8 is skipped."""
    from logic.workflows.staged import VALIDATE_SCRATCH_DIRECTORY, _keep_checks

    workspace, _ = _outside_layout(tmp_path)
    scratch = workspace.root / VALIDATE_SCRATCH_DIRECTORY
    scratch.mkdir()
    (scratch / "bad.py").write_bytes(b"\xff\xfe x = 1\n")
    kept: dict[str, str] = {}
    _keep_checks(workspace, kept)
    assert kept == {}


def test_a_link_present_only_while_opening_is_not_read(tmp_path, monkeypatch):
    """Review round 4: `sub` is a link outside only while the file is opened, and the real
    folder is back for every later check; the opened file itself decides."""
    import os as os_module

    from logic.common.tools import filesystem

    workspace, outside = _outside_layout(tmp_path)
    (outside / "a.txt").write_text("MARKER-OUTSIDE\n")
    sub, kept = workspace.root / "sub", workspace.root / "sub-real"
    real_open = os_module.open

    def open_through_a_link(path, flags, *args, **kwargs):
        sub.rename(kept)
        sub.symlink_to(outside, target_is_directory=True)
        try:
            return real_open(path, flags, *args, **kwargs)
        finally:
            sub.unlink()
            kept.rename(sub)

    monkeypatch.setattr(filesystem.os, "open", open_through_a_link)
    assert filesystem.read_inside(sub / "a.txt", workspace) is None


def test_read_inside_reads_newlines_as_read_text_does(tmp_path):
    from logic.common.tools.filesystem import read_inside

    workspace, _ = _outside_layout(tmp_path)
    (workspace.root / "crlf.py").write_bytes(b"a = 1\r\nb = 2\r\n")
    assert read_inside(workspace.root / "crlf.py", workspace) == "a = 1\nb = 2\n"


def test_read_inside_refuses_a_descriptor_the_system_places_outside(tmp_path, monkeypatch):
    """Review round 5: the descriptor's own path decides, compared as text."""
    from logic.common.tools import filesystem

    workspace, outside = _outside_layout(tmp_path)
    monkeypatch.setattr(filesystem, "_descriptor_path", lambda fd: str(outside / "secret.txt"))
    assert filesystem.read_inside(workspace.root / "sub" / "a.txt", workspace) is None


def test_read_inside_falls_back_to_resolving_again(tmp_path, monkeypatch):
    """Review round 5: where the system cannot say, the path resolved after the open decides."""
    from logic.common.tools import filesystem

    workspace, _ = _outside_layout(tmp_path)
    monkeypatch.setattr(filesystem, "_descriptor_path", lambda fd: None)
    assert filesystem.read_inside(workspace.root / "sub" / "a.txt", workspace) == "inside secret\n"


def test_the_fallback_refuses_a_file_swapped_while_opening(tmp_path, monkeypatch):
    """Review round 6: with no descriptor path, `sub` is a link outside during the open only;
    the path resolved again names another file, so nothing is read."""
    import os as os_module

    from logic.common.tools import filesystem

    workspace, outside = _outside_layout(tmp_path)
    (outside / "a.txt").write_text("MARKER-OUTSIDE\n")
    sub, kept = workspace.root / "sub", workspace.root / "sub-real"
    real_open = os_module.open

    def open_through_a_link(path, flags, *args, **kwargs):
        sub.rename(kept)
        sub.symlink_to(outside, target_is_directory=True)
        try:
            return real_open(path, flags, *args, **kwargs)
        finally:
            sub.unlink()
            kept.rename(sub)

    monkeypatch.setattr(filesystem, "_descriptor_path", lambda fd: None)
    monkeypatch.setattr(filesystem.os, "open", open_through_a_link)
    assert filesystem.read_inside(sub / "a.txt", workspace) is None

