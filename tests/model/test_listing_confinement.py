"""Regression tests for GHSA-3pfj-322f-pvrm: `list_files` and `search_files` stay inside the workspace
(DR-051.c910). Lean: `AutoSE.Tools.Listing.listing_stays_inside`.
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace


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
