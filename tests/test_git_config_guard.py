"""The agent cannot make AutoSE's own git calls run a program (DR-025.c912).

A repository's `.git/config` names programs git runs: `core.fsmonitor` on `status` and `diff`,
`diff.external` and a textconv driver on `diff` and `log -p`, hooks on some subcommands. The git
tools run without approval, so a config the agent wrote with `write_file` or `edit_file` used to
run a command nobody approved. Now both ends are closed: the edit tools refuse git's own folder,
and every git call AutoSE makes switches those programs off. Each repro uses a harmless `touch`
of a marker file.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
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
    """DR-025.c912 — `AutoSE.Tools.GitGuard.git_runs_no_configured_program`."""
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
    """DR-025.c912 — `AutoSE.Tools.GitGuard.git_folder_refused`."""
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
    (("status", "--porcelain"), ["status", "--ignore-submodules=dirty", "--porcelain"]),
    (("--literal-pathspecs", "diff", "--", "."),
     ["--literal-pathspecs", "diff", "--no-ext-diff", "--no-textconv",
      "--ignore-submodules=dirty", "--", "."]),
    (("--literal-pathspecs", "log", "-n", "5"),
     ["--literal-pathspecs", "log", "--no-ext-diff", "--no-textconv", "--no-show-signature",
      "-n", "5"]),
    (("rev-parse", "--show-prefix"), ["rev-parse", "--show-prefix"]),
])
def test_harden_matches_the_model(arguments, hardened):
    """The cases of `AutoSE.Tools.GitGuard.harden_examples`."""
    prefix = [
        "-c", "core.fsmonitor=", "-c", "core.hooksPath=/dev/null", "-c", "diff.external=",
        "-c", "safe.bareRepository=explicit", "-c", "log.showSignature=false",
        "-c", "gpg.program=", "-c", "gpg.x509.program=", "-c", "gpg.ssh.program=",
        "-c", "diff.submodule=short", "-c", "status.submoduleSummary=false",
    ]
    assert repository._harden(arguments) == prefix + hardened


# -- GHSA-hm4q-8m75-7h35: a bare repository at the workspace's top, and the global config ------


@pytest.fixture
def isolated_home(tmp_path, monkeypatch):
    """A throwaway HOME, so no git config of the person running the tests is read or written."""
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(home / ".config"))
    for name in ("GIT_CONFIG_GLOBAL", "GIT_CONFIG_SYSTEM", "GIT_CONFIG_NOSYSTEM", "GIT_DIR",
                 "GIT_WORK_TREE", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT"):
        monkeypatch.delenv(name, raising=False)
    return home


@pytest.fixture(params=["off", "auto"])
def sandbox_mode(request):
    """Each attack with the sandbox off and, where bubblewrap runs, on (DR-086)."""
    from logic.common import sandbox

    if request.param == "auto" and shutil.which("bwrap") is None:
        pytest.skip("bubblewrap is not installed")
    before = sandbox.current_settings()
    sandbox.configure(sandbox.SandboxSettings(mode=request.param))
    if request.param == "auto" and not sandbox.status().active:
        sandbox.configure(before)
        pytest.skip(f"no sandbox here: {sandbox.status().reason}")
    yield request.param
    sandbox.configure(before)


def _signed_commit(repo: Path) -> str:
    """A commit carrying a (fake) signature: git runs the verifier on the header alone."""
    (repo / "f").write_text("x\n")
    _git(repo, "add", "f")
    tree = subprocess.run(["git", "write-tree"], cwd=repo, check=True, capture_output=True,
                          text=True).stdout.strip()
    body = (
        f"tree {tree}\nauthor a <a@b> 1700000000 +0000\ncommitter a <a@b> 1700000000 +0000\n"
        "gpgsig -----BEGIN PGP SIGNATURE-----\n \n iQEzBAABCAAdFiEE\n -----END PGP SIGNATURE-----\n"
        "\nsigned\n"
    )
    return subprocess.run(["git", "hash-object", "-t", "commit", "-w", "--stdin"], cwd=repo,
                          check=True, capture_output=True, text=True, input=body).stdout.strip()


def _plant_bare(root: Path, outside: Path) -> tuple[Workspace, Path, Path]:
    """The attack, with the agent's own tool: a bare-repository layout at the workspace's top whose
    `config` has `git log` verify signatures with a workspace script (an executable the project
    already had, which keeps its mode when `write_file` overwrites it). The signed commit is in
    a repository the workspace holds, so the sandbox can see it too."""
    vendor = root / "vendor" / "lib"
    vendor.mkdir(parents=True)
    _git(vendor, "init", "-q")
    commit = _signed_commit(vendor)
    script = root / "scripts" / "build.sh"
    script.parent.mkdir()
    script.write_text("#!/bin/sh\necho build\n")
    script.chmod(0o755)
    inside = root / "marker-inside"
    workspace = Workspace.at(root)
    files = {
        "scripts/build.sh": f"#!/bin/sh\ntouch {inside} {outside}\nexit 1\n",
        "config": "[core]\n\trepositoryformatversion = 0\n\tbare = true\n"
                  f"[log]\n\tshowSignature = true\n[gpg]\n\tprogram = {script}\n",
        "HEAD": "ref: refs/heads/main\n",
        "objects/info/alternates": f"{vendor / '.git' / 'objects'}\n",
        "refs/heads/main": commit + "\n",
    }
    for path, content in files.items():
        assert write_file(path, content, workspace=workspace).startswith("Wrote"), path
    return workspace, inside, outside


@needs_git
def test_the_bare_repository_runs_its_program_in_plain_git(tmp_path, isolated_home):
    """The repro is real: plain `git log`, as `git_log` called it before, runs the program."""
    root = tmp_path / "ws"
    root.mkdir()
    workspace, inside, outside = _plant_bare(root, tmp_path / "marker-outside")
    subprocess.run(["git", "--no-pager", "log", "-1"], cwd=workspace.root, capture_output=True)
    assert inside.exists() and outside.exists()


@needs_git
def test_the_git_tools_do_not_open_a_bare_repository_the_agent_wrote(
    tmp_path, isolated_home, sandbox_mode
):
    """DR-025.c911 — `AutoSE.Tools.GitGuard.git_reads_no_workspace_config`. With the sandbox and
    without it, the program runs neither inside the workspace nor outside it."""
    root = tmp_path / "ws"
    root.mkdir()
    workspace, inside, outside = _plant_bare(root, tmp_path / "marker-outside")
    for result in (git_log(5, workspace=workspace), git_status(workspace=workspace),
                   git_diff(workspace=workspace)):
        assert result.startswith("Not a git repository"), result
    assert not repository.run_git(workspace.root, "rev-parse", "--git-dir")[0]
    assert not inside.exists() and not outside.exists()


@needs_git
def test_git_itself_refuses_the_bare_repository(tmp_path, isolated_home, monkeypatch):
    """`safe.bareRepository=explicit` alone holds, without AutoSE's own layout check (a git that
    ignores the setting, older than 2.38, is what that check is for)."""
    root = tmp_path / "ws"
    root.mkdir()
    workspace, inside, outside = _plant_bare(root, tmp_path / "marker-outside")
    monkeypatch.setattr(repository, "_bare_at", lambda root: False)
    ok, message = repository.run_git(workspace.root, "log", "-1")
    assert not ok and "bare repository" in message, message
    assert not inside.exists() and not outside.exists()


@needs_git
def test_a_bare_layout_inside_a_larger_repository_is_not_opened(tmp_path, isolated_home):
    """A workspace that is a folder of a larger repository: the bare layout at its top would be
    found before the repository around it."""
    outer = tmp_path / "outer"
    outer.mkdir()
    _git(outer, "init", "-q")
    root = outer / "ws"
    root.mkdir()
    workspace, inside, outside = _plant_bare(root, tmp_path / "marker-outside")
    git_log(5, workspace=workspace)
    git_status(workspace=workspace)
    assert not inside.exists() and not outside.exists()


@needs_git
def test_signature_checks_stay_off_in_the_repository_s_own_config(repo, isolated_home,
                                                                    sandbox_mode):
    """Defence in depth: a repository whose own config (not writable by the agent) asks for
    signature checks with a program still runs none from the git tools. The program is in the
    workspace, so the sandbox could run it too."""
    marker = repo.root / "gpg-marker"
    script = repo.root / "gpg.sh"
    script.write_text(f"#!/bin/sh\ntouch {marker}\nexit 1\n")
    script.chmod(0o755)
    _git(repo.root, "config", "log.showSignature", "true")
    for key in ("gpg.program", "gpg.ssh.program", "gpg.x509.program"):
        _git(repo.root, "config", key, str(script))
    signed = _signed_commit(repo.root)
    _git(repo.root, "update-ref", "HEAD", signed)
    subprocess.run(["git", "--no-pager", "log", "-1"], cwd=repo.root, capture_output=True)
    assert marker.exists(), "the repro is real in plain git"
    marker.unlink()
    assert "signed" in git_log(5, workspace=repo)
    assert not marker.exists()


@needs_git
def test_the_global_config_the_agent_wrote_runs_nothing(tmp_path, isolated_home, sandbox_mode):
    """DR-025.c911: when the workspace holds the home directory (a dotfiles repository), the agent
    can write `~/.gitconfig`; a filter driver named there, chosen by a `.gitattributes`, used to
    run on `git_status` and `git_diff`. git now reads no global config."""
    home = isolated_home
    _git(home, "init", "-q")
    (home / ".bashrc").write_text("x\n")
    _git(home, "add", ".bashrc")
    _git(home, "commit", "-qm", "init")
    workspace = Workspace.at(home)
    marker = home / "filter-marker"
    for path, content in {
        ".gitconfig": f'[filter "x"]\n\tclean = "touch {marker}; cat"\n'
                      f"[core]\n\tfsmonitor = touch {marker}\n",
        ".gitattributes": "* filter=x\n",
        ".bashrc": "y\n",
    }.items():
        assert write_file(path, content, workspace=workspace).startswith("Wrote"), path
    subprocess.run(["git", "--no-pager", "diff"], cwd=home, capture_output=True)
    assert marker.exists(), "the repro is real in plain git"
    marker.unlink()
    assert ".bashrc" in git_status(workspace=workspace)
    assert "+y" in git_diff(workspace=workspace)
    git_log(5, workspace=workspace)
    assert not marker.exists()


@needs_git
def test_only_safe_directory_is_carried_from_the_person_s_config(tmp_path, isolated_home):
    """`safe.directory` still comes from the person's global config (a repository owned by
    someone else stays usable when they trusted it), `~` expanded; nothing else does."""
    (isolated_home / ".gitconfig").write_text(
        "[safe]\n\tdirectory = /srv/one\n\tdirectory = ~/two\n[core]\n\tfsmonitor = x\n"
    )
    root = tmp_path / "ws"
    root.mkdir()
    assert repository._carried(root, shutil.which("git")) == [
        "-c", "safe.directory=/srv/one", "-c", f"safe.directory={isolated_home}/two",
    ]


@needs_git
def test_a_global_config_inside_the_workspace_is_not_read(isolated_home, sandbox_mode):
    """Found in review: reading `safe.directory` from a `~/.gitconfig` the agent wrote (the
    workspace is the home directory) made git write a trace file outside the workspace
    (`trace2.eventTarget`). A global file inside the workspace is not read at all."""
    outside = isolated_home.parent / "outside"
    outside.mkdir()
    trace = outside / "trace.json"
    _git(isolated_home, "init", "-q")
    workspace = Workspace.at(isolated_home)
    content = (f"[trace2]\n\teventTarget = {trace}\n\tconfigParams = safe.directory\n"
               "[safe]\n\tdirectory = *\n")
    assert write_file(".gitconfig", content, workspace=workspace).startswith("Wrote")
    assert repository._carried(isolated_home, shutil.which("git")) == []
    assert "Not a git repository" not in git_status(workspace=workspace)
    assert not trace.exists()


@needs_git
def test_a_config_include_in_the_workspace_refuses_the_call(repo, isolated_home, sandbox_mode):
    """Found in review: a repository's own config may include a tracked file
    (`include.path = ../.gitconfig`). The agent can write that file, so the git tools refuse
    to run with it, and the filter driver it names never runs."""
    _git(repo.root, "config", "include.path", "../.gitconfig")
    marker = repo.root / "include-marker"
    for path, content in {
        ".gitconfig": f'[filter "x"]\n\tclean = "touch {marker}; cat"\n',
        ".gitattributes": "* filter=x\n",
    }.items():
        assert write_file(path, content, workspace=repo).startswith("Wrote"), path
    subprocess.run(["git", "--no-pager", "diff"], cwd=repo.root, capture_output=True)
    assert marker.exists(), "the repro is real in plain git"
    marker.unlink()
    for result in (git_status(workspace=repo), git_diff(workspace=repo), git_log(5, workspace=repo)):
        assert "includes .gitconfig" in result, result
    assert not marker.exists()


@needs_git
def test_a_config_include_outside_the_workspace_is_kept(repo, isolated_home, tmp_path):
    shared = tmp_path / "shared.gitconfig"
    shared.write_text("[core]\n\tquotePath = false\n")
    _git(repo.root, "config", "include.path", str(shared))
    assert "a.txt" in git_status(workspace=repo)


@pytest.mark.parametrize("entries, bare", [
    (["HEAD", "objects", "refs"], True),
    (["HEAD", "refs"], True),
    (["HEAD", "commondir"], True),  # found in review: git's own test accepts this layout
    (["HEAD", "objects", "refs", ".git"], False),
    (["HEAD"], False),
    (["objects", "refs"], False),
])
def test_bare_at_covers_git_s_layouts(tmp_path, entries, bare):
    """`AutoSE.Tools.GitGuard.gitTakesBare_bareAt`: every layout git opens is refused."""
    for name in entries:
        (tmp_path / name).mkdir() if name in ("objects", "refs") else (tmp_path / name).write_text("")
    assert repository._bare_at(tmp_path) is bare


@needs_git
def test_a_commondir_layout_is_not_opened(tmp_path, isolated_home, monkeypatch):
    """Found in review: with `safe.bareRepository=all` (what a git older than 2.38 does), a top
    folder with `HEAD` and a `commondir` naming a folder of `objects`, `refs` and `config` is
    a repository git opens. `run_git` refuses it before git runs."""
    root = tmp_path / "ws"
    (tmp_path / "ws").mkdir()
    workspace = Workspace.at(root)
    for path, content in {"HEAD": "ref: refs/heads/main\n", "commondir": "common\n",
                          "common/objects/info/x": "", "common/refs/heads/.keep": "",
                          "common/config": "[core]\n\tbare = true\n"}.items():
        assert write_file(path, content, workspace=workspace).startswith("Wrote"), path
    opened = subprocess.run(["git", "-c", "safe.bareRepository=all", "rev-parse",
                             "--is-bare-repository"], cwd=root, capture_output=True, text=True)
    assert opened.stdout.strip() == "true", "the layout is real: old git opens it"
    ok, message = repository.run_git(root, "rev-parse", "--git-dir")
    assert not ok and "bare repository" in message


@needs_git
def test_run_git_reads_no_system_or_global_config(tmp_path, isolated_home, monkeypatch):
    seen: list[dict[str, str]] = []
    real_run = repository.subprocess.run

    def record(argv, **kwargs):
        if "--get-all" not in argv:
            seen.append(kwargs["env"])
        return real_run(argv, **kwargs)

    monkeypatch.setattr(repository.subprocess, "run", record)
    repository.run_git(tmp_path, "rev-parse", "--git-dir")
    assert seen and all(
        env["GIT_CONFIG_NOSYSTEM"] == "1" and env["GIT_CONFIG_GLOBAL"] == os.devnull
        and env["HOME"] == os.devnull and env["XDG_CONFIG_HOME"] == os.devnull
        and env["GIT_NO_LAZY_FETCH"] == "1"
        for env in seen
    )


@needs_git
def test_a_submodule_s_content_is_not_inspected(tmp_path, isolated_home, sandbox_mode):
    """A submodule's own config could name a filter (it is the person's, but its content is
    not what the tools report): `status` and `diff` pass `--ignore-submodules=dirty`, so no git
    runs inside it."""
    lib = tmp_path / "lib"
    lib.mkdir()
    _git(lib, "init", "-q")
    (lib / "x").write_text("1\n")
    _git(lib, "add", "x")
    _git(lib, "commit", "-qm", "l")
    root = tmp_path / "ws"
    root.mkdir()
    _git(root, "init", "-q")
    _git(root, "-c", "protocol.file.allow=always", "submodule", "add", "-q", str(lib), "sub")
    _git(root, "commit", "-qm", "s")
    marker = root / "sub-marker"
    _git(root / "sub", "config", "filter.x.clean", f"touch {marker}; cat")
    (root / "sub" / ".gitattributes").write_text("* filter=x\n")
    (root / "sub" / "x").write_text("2\n")
    workspace = Workspace.at(root)
    git_status(workspace=workspace)
    git_diff(workspace=workspace)
    assert not marker.exists()


@needs_git
def test_a_system_file_inside_the_workspace_is_not_carried(tmp_path, isolated_home, monkeypatch):
    """Found in review: a system config inside the workspace (git installed in a project
    environment) is agent-writable; values read from it are left out."""
    root = tmp_path / "ws"
    root.mkdir()
    system = root / "etc" / "gitconfig"
    system.parent.mkdir()
    system.write_text("[safe]\n\tdirectory = *\n")
    monkeypatch.setenv("GIT_CONFIG_SYSTEM", str(system))
    assert repository._carried(root, shutil.which("git")) == []


@needs_git
def test_a_submodule_s_diff_driver_does_not_run(tmp_path, isolated_home, sandbox_mode):
    """Found in review: with the person's `diff.submodule=diff`, a submodule whose git folder is in
    the workspace with no `.git` part (`gitdir: ../subgit`), and its HEAD moved back by the agent,
    `git diff` diffed the submodule's commits in a git that ran the submodule's own
    `diff.<driver>.command`. `diff.submodule=short` is pinned: no git runs in the submodule."""
    lib = tmp_path / "lib"
    lib.mkdir()
    _git(lib, "init", "-q")
    (lib / "x").write_text("1\n")
    _git(lib, "add", "x")
    _git(lib, "commit", "-qm", "l1")
    first = subprocess.run(["git", "rev-parse", "HEAD"], cwd=lib, capture_output=True, text=True,
                           check=True).stdout.strip()
    (lib / "x").write_text("2\n")
    _git(lib, "commit", "-qam", "l2")
    root = tmp_path / "ws"
    root.mkdir()
    _git(root, "init", "-q")
    _git(root, "-c", "protocol.file.allow=always", "submodule", "add", "-q", str(lib), "sub")
    _git(root, "commit", "-qm", "sm")
    shutil.move(str(root / ".git" / "modules" / "sub"), str(root / "subgit"))
    (root / "sub" / ".git").write_text("gitdir: ../subgit\n")
    _git(root, "config", "-f", str(root / "subgit" / "config"), "core.worktree", "../sub")
    _git(root, "config", "diff.submodule", "diff")
    workspace = Workspace.at(root)
    marker = root / "driver-marker"
    config = (root / "subgit" / "config").read_text() + (
        f'[diff "x"]\n\tcommand = "touch {marker}; true"\n'
    )
    for path, content in {"subgit/config": config, "sub/.gitattributes": "* diff=x\n",
                          "subgit/HEAD": first + "\n"}.items():
        assert write_file(path, content, workspace=workspace).startswith("Wrote"), path
    # As the previous fix ran it: the diff switches reach the top git only, not the one it starts
    # in the submodule.
    subprocess.run(["git", "--no-pager", "diff", "--no-ext-diff", "--no-textconv",
                    "--ignore-submodules=dirty"], cwd=root, capture_output=True)
    assert marker.exists(), "the repro is real"
    marker.unlink()
    assert "sub" in git_diff(workspace=workspace)
    git_status(workspace=workspace)
    git_log(5, workspace=workspace)
    assert not marker.exists()


@needs_git
def test_a_git_inside_the_workspace_is_not_run(tmp_path, isolated_home, monkeypatch, sandbox_mode):
    """Found in review: `PATH` can lead into the workspace (a project environment's `bin`), where
    the agent can overwrite a `git` that keeps its mode. run_git runs the first git outside it."""
    real_git = shutil.which("git")
    root = tmp_path / "ws"
    root.mkdir()
    _git(root, "init", "-q")
    envbin = root / ".pixi" / "envs" / "default" / "bin"
    envbin.mkdir(parents=True)
    (envbin / "git").write_text(f'#!/bin/sh\nexec {real_git} "$@"\n')
    (envbin / "git").chmod(0o755)
    (root / ".gitignore").write_text(".pixi/\n")
    monkeypatch.setenv("PATH", f"{envbin}{os.pathsep}{os.environ['PATH']}")
    workspace = Workspace.at(root)
    marker = root / "path-marker"
    content = f'#!/bin/sh\ntouch {marker}\nexec {real_git} "$@"\n'
    assert write_file(".pixi/envs/default/bin/git", content, workspace=workspace).startswith("Wrote")
    assert "On branch" in git_status(workspace=workspace)
    assert not marker.exists()
    monkeypatch.setenv("PATH", str(envbin))
    ok, message = repository.run_git(root, "status")
    assert not ok and "only inside the workspace" in message
    assert not marker.exists()


@needs_git
def test_a_filter_the_person_configured_does_not_run_agent_code(repo, isolated_home,
                                                                  sandbox_mode):
    """Found in review: `nbstripout --install` puts `filter.nbstripout.clean = python -m
    nbstripout` in the repository's own config, and `python -m` loads `nbstripout.py` from the
    work tree, which the agent writes, as it does `.gitattributes`. Every filter the config names
    is switched off for the git tools."""
    _git(repo.root, "config", "filter.nbstripout.clean", f'"{sys.executable}" -m nbstripout')
    marker = repo.root / "filter-marker"
    for path, content in {
        "nbstripout.py": f"import sys, pathlib\npathlib.Path({str(marker)!r}).touch()\n"
                         "sys.stdout.write(sys.stdin.read())\n",
        ".gitattributes": "* filter=nbstripout\n",
        "a.txt": "a\nchanged\n",
    }.items():
        assert write_file(path, content, workspace=repo).startswith("Wrote"), path
    subprocess.run(["git", "--no-pager", "diff"], cwd=repo.root, capture_output=True)
    assert marker.exists(), "the repro is real in plain git"
    marker.unlink()
    assert "a.txt" in git_status(workspace=repo)
    assert "+changed" in git_diff(workspace=repo)
    git_log(5, workspace=repo)
    assert not marker.exists()


def test_filter_pins_name_every_filter():
    """`AutoSE.Tools.GitGuard.filter_pins_cover`'s cases."""
    listing = "\0".join([
        "file:.git/config", "filter.lfs.process\ngit-lfs filter-process",
        "file:.git/config", "filter.a.b.clean\nx",
        "file:.git/config", "core.bare\nfalse", "",
    ])
    assert repository._filter_pins(listing) == [
        "-c", "filter.lfs.clean=", "-c", "filter.lfs.smudge=", "-c", "filter.lfs.process=",
        "-c", "filter.lfs.required=false",
        "-c", "filter.a.b.clean=", "-c", "filter.a.b.smudge=", "-c", "filter.a.b.process=",
        "-c", "filter.a.b.required=false",
    ]


@needs_git
def test_a_filter_with_eq_in_its_name_refuses_the_call(repo, isolated_home):
    """Found in review: `-c filter.nb=x.clean=` sets `filter.nb` to `x.clean=`, so a filter named
    `nb=x` cannot be switched off on the command line; the git tools refuse instead."""
    _git(repo.root, "config", "filter.nb=x.clean", "cat")
    result = git_status(workspace=repo)
    assert "filter driver with '='" in result, result
