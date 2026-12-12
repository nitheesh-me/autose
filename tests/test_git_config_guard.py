"""The agent cannot make AutoSE's own git calls run a program (DR-025.c910).

A repository's `.git/config` names programs git runs: `core.fsmonitor` on `status` and `diff`,
`diff.external` and a textconv driver on `diff` and `log -p`, hooks on some subcommands. The git
tools run without approval, so a config the agent wrote with `write_file` or `edit_file` used to
run a command nobody approved. Now both ends are closed: the edit tools refuse git's own folder,
and every git call AutoSE makes switches those programs off. Each repro uses a harmless `touch`
of a marker file.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

from logic.common import repository
from logic.common.tools.editing import edit_file
from logic.common.tools.filesystem import write_file
from logic.common.tools.git import git_diff, git_log, git_status
from logic.common.workspace import Workspace

needs_git = pytest.mark.skipif(shutil.which("git") is None, reason="git is not installed")


def _git(root: Path, *arguments: str) -> None:
    subprocess.run(
        ["git", "-c", "user.email=a@b", "-c", "user.name=a", *arguments],
        cwd=root, check=True, capture_output=True,
    )


@pytest.fixture
def repo(tmp_path):
    root = tmp_path / "ws"
    root.mkdir()
    _git(root, "init", "-q")
    (root / "a.txt").write_text("a\n")
    _git(root, "add", "a.txt")
    _git(root, "commit", "-qm", "init")
    (root / "a.txt").write_text("a\nb\n")
    return Workspace.at(root)


def _plant(root: Path) -> dict[str, Path]:
    """Config that runs `touch <marker>` from status, diff and log -p, written straight to disk
    (what the agent could do before the edit tools refused `.git`)."""
    markers = {name: root / f"{name}-marker" for name in ("fsmonitor", "external", "textconv")}
    _git(root, "config", "core.fsmonitor", f"touch {markers['fsmonitor']}; false")
    _git(root, "config", "diff.external", f"sh -c 'touch {markers['external']}'")
    (root / ".gitattributes").write_text("*.txt diff=conv\n")
    _git(root, "config", "diff.conv.textconv", f"sh -c 'touch {markers['textconv']}; cat \"$0\"'")
    return markers


@needs_git
def test_the_planted_config_runs_programs_in_plain_git(repo):
    """The repro is real: plain git, as AutoSE called it before, runs all three."""
    markers = _plant(repo.root)
    for arguments in (["status", "--short"], ["diff"], ["diff", "--no-ext-diff"]):
        subprocess.run(["git", "--no-pager", *arguments], cwd=repo.root, capture_output=True)
    assert {name for name, marker in markers.items() if marker.exists()} == set(markers)


@needs_git
def test_the_git_tools_run_no_program_the_config_names(repo):
    """DR-025.c910 — `AutoSE.Tools.GitGuard.git_runs_no_configured_program`."""
    markers = _plant(repo.root)
    assert "a.txt" in git_status(workspace=repo)
    diff = git_diff(workspace=repo)
    assert "+b" in diff
    git_log(5, workspace=repo)
    git_diff("a.txt", workspace=repo)
    assert [name for name, marker in markers.items() if marker.exists()] == []


@needs_git
@pytest.mark.parametrize("path", [
    ".git/config", ".git/hooks/pre-commit", ".GIT/config", "sub/.git/config",
    ".git/info/attributes",
])
def test_write_file_refuses_git_s_own_folder(repo, path):
    """DR-025.c910 — `AutoSE.Tools.GitGuard.git_folder_refused`."""
    before = (repo.root / ".git" / "config").read_text()
    result = write_file(path, "[core]\n\tfsmonitor = touch marker\n", workspace=repo)
    assert result.startswith("Error:") and "git's own folder" in result, result
    assert (repo.root / ".git" / "config").read_text() == before


@needs_git
def test_edit_file_refuses_git_s_own_folder(repo):
    config = repo.root / ".git" / "config"
    before = config.read_text()
    result = edit_file(".git/config", [{"old_str": "[core]", "new_str": "[core]\n\tfsmonitor = x"}],
                       workspace=repo)
    assert result.startswith("Error:") and "git's own folder" in result, result
    assert config.read_text() == before


def test_a_worktree_s_git_file_and_its_folder_are_refused(tmp_path):
    """A `.git` file (a linked worktree, a submodule) and the folder its `gitdir:` names."""
    root = tmp_path / "ws"
    (root / "store" / "gitdata").mkdir(parents=True)
    (root / ".git").write_text("gitdir: store/gitdata\n")
    workspace = Workspace.at(root)
    for path in (".git", "store/gitdata/config"):
        result = write_file(path, "x", workspace=workspace)
        assert result.startswith("Error:") and "git's own folder" in result, (path, result)
    assert (root / ".git").read_text() == "gitdir: store/gitdata\n"
    assert not (root / "store" / "gitdata" / "config").exists()


def test_a_linked_git_folder_is_refused(tmp_path):
    root = tmp_path / "ws"
    (root / "gitdata").mkdir(parents=True)
    (root / ".git").symlink_to(root / "gitdata", target_is_directory=True)
    workspace = Workspace.at(root)
    result = write_file("gitdata/config", "x", workspace=workspace)
    assert result.startswith("Error:") and "git's own folder" in result, result


def test_ordinary_files_are_still_written(repo):
    assert write_file("notes/.gitignore", "x\n", workspace=repo).startswith("Wrote")
    assert write_file("git/config.txt", "x\n", workspace=repo).startswith("Wrote")


@pytest.mark.parametrize("arguments, hardened", [
    (("status", "--porcelain"), ["status", "--porcelain"]),
    (("--literal-pathspecs", "diff", "--", "."),
     ["--literal-pathspecs", "diff", "--no-ext-diff", "--no-textconv", "--", "."]),
    (("--literal-pathspecs", "log", "-n", "5"),
     ["--literal-pathspecs", "log", "--no-ext-diff", "--no-textconv", "-n", "5"]),
    (("rev-parse", "--show-prefix"), ["rev-parse", "--show-prefix"]),
])
def test_harden_matches_the_model(arguments, hardened):
    """The cases of `AutoSE.Tools.GitGuard.harden_examples`."""
    prefix = ["-c", "core.fsmonitor=", "-c", "core.hooksPath=/dev/null", "-c", "diff.external="]
    assert repository._harden(arguments) == prefix + hardened
