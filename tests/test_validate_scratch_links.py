"""A `.autose-scratch` that is a link is never the validate stage's scratch
directory (GHSA-5944-p5v6-v4x2).

`_remove_scratch` used to run `shutil.rmtree(workspace.resolve(".autose-scratch"))`.
`resolve` follows links, so a link committed in a repository, or made by a command
during Execute (`ln -s src .autose-scratch`), had the cleanup delete its target:
files no change journal recorded, so `/undo` could not bring them back. The same
alias moved the directory `validate_scratch_guard` confines Validate's writes to.
"""

from __future__ import annotations

import os

import pytest

from logic.common.workspace import Workspace
from logic.workflows.staged import _keep_checks, _remove_scratch, _restore_checks
from logic.workflows.stages import (
    VALIDATE_SCRATCH_DIRECTORY,
    scratch_is_link,
    validate_scratch_guard,
)

needs_symlinks = pytest.mark.skipif(
    not hasattr(os, "symlink") or os.name == "nt", reason="needs POSIX symlinks"
)


def _workspace_with_victim(tmp_path):
    root = tmp_path / "ws"
    victim = root / "src"
    victim.mkdir(parents=True)
    (victim / "app.py").write_text("x = 1\n", encoding="utf-8")
    return root, victim


@needs_symlinks
def test_cleanup_leaves_a_linked_directory_and_its_target(tmp_path):
    """The reproduction: `.autose-scratch -> src` used to delete `src/`."""
    root, victim = _workspace_with_victim(tmp_path)
    (root / VALIDATE_SCRATCH_DIRECTORY).symlink_to("src")

    _remove_scratch(Workspace.at(root))

    assert (victim / "app.py").read_text(encoding="utf-8") == "x = 1\n"
    assert (root / VALIDATE_SCRATCH_DIRECTORY).is_symlink()


@needs_symlinks
def test_cleanup_never_removes_the_workspace_through_a_link_to_it(tmp_path):
    """`.autose-scratch -> .` resolves to the workspace root itself."""
    root, victim = _workspace_with_victim(tmp_path)
    (root / VALIDATE_SCRATCH_DIRECTORY).symlink_to(".")

    _remove_scratch(Workspace.at(root))

    assert (victim / "app.py").is_file()


@needs_symlinks
def test_cleanup_never_follows_a_link_out_of_the_workspace(tmp_path):
    root, _ = _workspace_with_victim(tmp_path)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "keep.txt").write_text("keep\n", encoding="utf-8")
    (root / VALIDATE_SCRATCH_DIRECTORY).symlink_to(outside)

    _remove_scratch(Workspace.at(root))

    assert (outside / "keep.txt").is_file()


def test_cleanup_still_removes_a_real_scratch_directory(tmp_path):
    """Unchanged: a real `.autose-scratch/` is deleted when Validate ends."""
    scratch = tmp_path / VALIDATE_SCRATCH_DIRECTORY
    (scratch / "deep").mkdir(parents=True)
    (scratch / "check_x.py").write_text("assert True\n", encoding="utf-8")
    (scratch / "deep" / "more.py").write_text("assert True\n", encoding="utf-8")

    _remove_scratch(Workspace.at(tmp_path))

    assert not scratch.exists()


@needs_symlinks
def test_cleanup_removes_a_link_inside_scratch_but_not_its_target(tmp_path):
    root, victim = _workspace_with_victim(tmp_path)
    scratch = root / VALIDATE_SCRATCH_DIRECTORY
    scratch.mkdir()
    (scratch / "into-src").symlink_to(victim)

    _remove_scratch(Workspace.at(root))

    assert not scratch.exists()
    assert (victim / "app.py").is_file()


@needs_symlinks
def test_validate_writes_nothing_through_a_linked_scratch_directory(tmp_path):
    root, victim = _workspace_with_victim(tmp_path)
    (root / VALIDATE_SCRATCH_DIRECTORY).symlink_to("src")
    workspace = Workspace.at(root)
    write = validate_scratch_guard(workspace)["write_file"]

    for path in (f"{VALIDATE_SCRATCH_DIRECTORY}/check.py", f"{VALIDATE_SCRATCH_DIRECTORY}/app.py"):
        assert write(path, "x = 2\n", workspace=workspace).startswith("Error")
    assert (victim / "app.py").read_text(encoding="utf-8") == "x = 1\n"
    assert not (victim / "check.py").exists()


@needs_symlinks
def test_a_link_made_after_the_stage_started_is_refused_too(tmp_path):
    """The guard is built once per stage; the link is checked at every write."""
    root, victim = _workspace_with_victim(tmp_path)
    workspace = Workspace.at(root)
    write = validate_scratch_guard(workspace)["write_file"]
    (root / VALIDATE_SCRATCH_DIRECTORY).symlink_to("src")

    assert write(f"{VALIDATE_SCRATCH_DIRECTORY}/check.py", "x\n", workspace=workspace).startswith(
        "Error"
    )
    assert not (victim / "check.py").exists()


@needs_symlinks
def test_the_guard_is_built_even_when_the_link_points_outside(tmp_path):
    """`workspace.resolve` raised on such a link and the stage could not start."""
    root, _ = _workspace_with_victim(tmp_path)
    (root / VALIDATE_SCRATCH_DIRECTORY).symlink_to(tmp_path)
    workspace = Workspace.at(root)

    write = validate_scratch_guard(workspace)["write_file"]

    assert write(f"{VALIDATE_SCRATCH_DIRECTORY}/c.py", "x\n", workspace=workspace).startswith(
        "Error"
    )


@needs_symlinks
def test_earlier_checks_are_neither_kept_from_nor_restored_into_a_link(tmp_path):
    root, victim = _workspace_with_victim(tmp_path)
    (root / VALIDATE_SCRATCH_DIRECTORY).symlink_to("src")
    workspace = Workspace.at(root)

    kept: dict[str, str] = {}
    _keep_checks(workspace, kept)
    assert kept == {}
    assert _restore_checks(workspace, {"check_x.py": "assert True\n"}) is False
    assert sorted(path.name for path in victim.iterdir()) == ["app.py"]


@needs_symlinks
def test_a_linked_check_script_is_not_kept(tmp_path):
    root, victim = _workspace_with_victim(tmp_path)
    scratch = root / VALIDATE_SCRATCH_DIRECTORY
    scratch.mkdir()
    (scratch / "check_real.py").write_text("assert True\n", encoding="utf-8")
    (scratch / "check_alias.py").symlink_to(victim / "app.py")

    kept: dict[str, str] = {}
    _keep_checks(Workspace.at(root), kept)

    assert kept == {"check_real.py": "assert True\n"}


def test_scratch_is_link_is_false_for_a_directory_and_for_nothing(tmp_path):
    workspace = Workspace.at(tmp_path)
    assert scratch_is_link(workspace) is False
    (tmp_path / VALIDATE_SCRATCH_DIRECTORY).mkdir()
    assert scratch_is_link(workspace) is False


@needs_symlinks
def test_restored_checks_never_write_through_links_inside_scratch(tmp_path):
    """Review round 1: a command during Execute can plant links named after the
    previous pass's checks inside a real scratch directory; the restore used to
    write through them, outside the workspace too."""
    root, victim = _workspace_with_victim(tmp_path)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "marker.txt").write_text("keep\n", encoding="utf-8")
    scratch = root / VALIDATE_SCRATCH_DIRECTORY
    scratch.mkdir()
    (scratch / "earlier_check.py").symlink_to(outside / "marker.txt")
    (scratch / "earlier_new.py").symlink_to(outside / "created.txt")
    os.link(victim / "app.py", scratch / "earlier_hard.py")

    assert _restore_checks(
        Workspace.at(root), {"check.py": "A\n", "new.py": "B\n", "hard.py": "C\n"}
    )

    assert (outside / "marker.txt").read_text(encoding="utf-8") == "keep\n"
    assert not (outside / "created.txt").exists()
    assert (victim / "app.py").read_text(encoding="utf-8") == "x = 1\n"
    for name, text in (("check.py", "A\n"), ("new.py", "B\n"), ("hard.py", "C\n")):
        entry = scratch / f"earlier_{name}"
        assert not entry.is_symlink()
        assert entry.read_text(encoding="utf-8") == text


@needs_symlinks
def test_validate_never_writes_through_a_hard_link_in_scratch(tmp_path):
    """Review round 1: `resolve` cannot see a hard link, and write_file rewrites
    in place, so the shared source file changed."""
    root, victim = _workspace_with_victim(tmp_path)
    scratch = root / VALIDATE_SCRATCH_DIRECTORY
    scratch.mkdir()
    os.link(victim / "app.py", scratch / "check.py")
    workspace = Workspace.at(root)
    write = validate_scratch_guard(workspace)["write_file"]

    for append in (False, True):
        result = write(
            f"{VALIDATE_SCRATCH_DIRECTORY}/check.py", "x = 2\n", workspace=workspace, append=append
        )
        assert result.startswith("Error")
    assert (victim / "app.py").read_text(encoding="utf-8") == "x = 1\n"
    assert write(f"{VALIDATE_SCRATCH_DIRECTORY}/other.py", "y\n", workspace=workspace).startswith(
        "Wrote"
    )
