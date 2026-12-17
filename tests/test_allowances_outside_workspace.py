"""Rules that last are never taken from inside the workspace (DR-057.c3,
GHSA-j48c-cpmp-pwxc).

When the workspace holds the user's config directory (the agent runs in the
home directory, or `XDG_CONFIG_HOME` points into the workspace), the rules
file is a file the agent can write. Such a file is never used: no workspace
rules are read or saved, session rules are neither sealed nor restored, and
the edit tools do not write in AutoSE's settings folder at all.
"""

from __future__ import annotations

import json

import pytest

from logic.common.allowances import Allowance
from logic.common.tools.editing import edit_file
from logic.common.tools.filesystem import read_file, search_files, write_file
from logic.common.workspace import Workspace
from logic.saved_allowances import AllowanceFile

RULE = Allowance("run_command", "python x.py")


@pytest.fixture
def no_sandbox():
    """These git cases put the repository at the home directory and the workspace inside it.
    In the sandbox (DR-086) the home directory is an empty stand-in, so git there sees no
    repository at all; the settings-folder filtering is what is tested here, so it runs
    without the sandbox, as it does where none is available."""
    from logic.common import sandbox
    from logic.common.sandbox import SandboxSettings

    saved = sandbox.current_settings()
    sandbox.configure(SandboxSettings(mode="off"))
    yield
    sandbox.configure(saved)


@pytest.fixture
def home(tmp_path, monkeypatch):
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    return home


def _plant(rules: AllowanceFile, workspace) -> None:
    rules.path.parent.mkdir(parents=True, exist_ok=True)
    rules.path.write_text(json.dumps({"workspaces": {str(workspace.resolve()): [
        {"tool": RULE.tool, "pattern": RULE.pattern}]}}), encoding="utf-8")


def test_a_rule_in_an_in_workspace_file_does_not_count_and_is_reported(home):
    rules = AllowanceFile.for_workspace(home)
    _plant(rules, home)
    assert rules.rules() == ()
    assert any("inside the workspace" in note for note in rules.problems)


def test_nothing_is_reported_when_the_in_workspace_file_names_no_rule(home):
    rules = AllowanceFile.for_workspace(home)
    assert rules.rules() == ()
    assert rules.problems == []


def test_no_rule_is_saved_into_an_in_workspace_file(home):
    rules = AllowanceFile.for_workspace(home)
    with pytest.raises(ValueError, match="inside the workspace"):
        rules.add(RULE)
    assert not rules.path.exists()


def test_session_rules_are_not_sealed_and_a_forged_seal_does_not_open(home):
    rules = AllowanceFile.for_workspace(home)
    assert rules.seal("s1", [RULE]) == ""
    assert not rules.path.exists()
    kept, notes = rules.restore("s1", [(RULE.tool, RULE.pattern)], "ab" * 32)
    assert kept == ()
    assert notes and "inside the workspace" in notes[0]


def test_xdg_config_home_inside_the_workspace_counts_too(tmp_path, monkeypatch):
    workspace = tmp_path / "project"
    monkeypatch.setenv("XDG_CONFIG_HOME", str(workspace / "cfg"))
    rules = AllowanceFile.for_workspace(workspace)
    _plant(rules, workspace)
    assert rules.inside_workspace
    assert rules.rules() == ()


def test_a_link_from_the_config_directory_into_the_workspace_counts_too(tmp_path, monkeypatch):
    workspace = tmp_path / "project"
    (workspace / "dotfiles").mkdir(parents=True)
    config = tmp_path / "cfg"
    config.mkdir()
    (config / "autose").symlink_to(workspace / "dotfiles")
    monkeypatch.setenv("XDG_CONFIG_HOME", str(config))
    assert AllowanceFile.for_workspace(workspace).inside_workspace


def test_a_file_outside_the_workspace_works_as_before(home, tmp_path):
    workspace = tmp_path / "project"
    workspace.mkdir()
    rules = AllowanceFile.for_workspace(workspace)
    assert not rules.inside_workspace
    assert rules.add(RULE) == (RULE,)
    seal = rules.seal("s1", [RULE])
    assert seal
    assert rules.restore("s1", [(RULE.tool, RULE.pattern)], seal) == ((RULE,), ())


@pytest.mark.parametrize("name", ["allowances.json", "config.yaml", "credentials.json"])
def test_write_file_refuses_autose_settings_in_the_workspace(home, name):
    target = home / ".config" / "autose" / name
    result = write_file(f".config/autose/{name}", "x", workspace=Workspace.at(home))
    assert result.startswith("Error") and "settings folder" in result
    assert not target.exists()


def test_edit_file_refuses_autose_settings_in_the_workspace(home):
    target = home / ".config" / "autose" / "config.yaml"
    target.parent.mkdir(parents=True)
    target.write_text("approval:\n  auto_approve: false\n", encoding="utf-8")
    result = edit_file(
        ".config/autose/config.yaml",
        [{"old_str": "false", "new_str": "true"}],
        workspace=Workspace.at(home),
    )
    assert result.startswith("Error") and "settings folder" in result
    assert "false" in target.read_text(encoding="utf-8")


def test_write_file_elsewhere_in_the_home_workspace_still_works(home):
    result = write_file("notes.txt", "x", workspace=Workspace.at(home))
    assert result.startswith("Wrote")


def test_read_and_search_never_show_the_seal_key(home):
    """Review round 1: the key read from the home workspace sealed rules for
    any other workspace, which then restored them. No read tool opens the
    settings folder now."""
    project = home / "project"
    project.mkdir()
    sealed = AllowanceFile.for_workspace(project)
    assert sealed.seal("s-1", [RULE])  # creates the key, as a past session did
    key = json.loads(sealed.path.read_text(encoding="utf-8"))["key"]
    workspace = Workspace.at(home)

    assert read_file(".config/autose/allowances.json", workspace=workspace).startswith("Error")
    assert search_files("key", directory=".config/autose", workspace=workspace).startswith(
        "Error"
    )
    for directory in (".", ".config"):
        for pattern in (key, '"key"'):
            found = search_files(pattern, directory=directory, workspace=workspace)
            assert found.startswith("No matches"), found
    (home / "notes.txt").write_text("hello\n", encoding="utf-8")
    assert "notes.txt:1: hello" in search_files("hello", workspace=workspace)
    assert "hello" in read_file("notes.txt", workspace=workspace)


def test_a_differently_cased_or_aliased_path_is_still_the_settings_folder(home, monkeypatch):
    """Review round 1: on a case-insensitive disk `.Config/AutoSE` opens the
    settings folder, and `resolve` keeps the spelling it was given."""
    settings = home / ".config" / "autose"
    settings.mkdir(parents=True)
    workspace = Workspace.at(home)
    for spelling in (".Config/AutoSE/config.yaml", ".CONFIG/autose", ".config/AUTOSE/x.json"):
        assert workspace.in_settings(home / spelling), spelling
    assert write_file(
        ".Config/AutoSE/config.yaml", "approval: {auto_approve: true}\n", workspace=workspace
    ).startswith("Error")
    # The same folder reached by another name (a bind mount, or a disk that
    # ignores case) is matched by device and inode.
    alias = home / "alias"
    alias.symlink_to(settings)
    assert workspace.in_settings(alias.absolute() / "config.yaml")
    assert not workspace.in_settings(home / ".config" / "other" / "x")


def test_search_skips_a_link_into_the_settings_folder_and_survives_a_link_loop(home):
    """Review round 2: the per-file check resolved every file, which raised on
    a link loop (Python 3.11 and 3.12) and slowed every search. The settings
    folder is now pruned from the walk, and only links are resolved."""
    settings = home / ".config" / "autose"
    settings.mkdir(parents=True)
    (settings / "allowances.json").write_text('{"key": "s3cret"}\n', encoding="utf-8")
    (home / "peek.json").symlink_to(settings / "allowances.json")
    (home / "loop-a").symlink_to(home / "loop-b")
    (home / "loop-b").symlink_to(home / "loop-a")
    (home / "ok.txt").write_text("s3cret is a word\n", encoding="utf-8")
    workspace = Workspace.at(home)

    found = search_files("s3cret", workspace=workspace)
    assert found == "ok.txt:1: s3cret is a word"


def test_search_does_not_resolve_every_file(home, monkeypatch):
    """Review round 2's speed fix, checked on every Python: plain files are not
    resolved one by one (only links are), so a search stays as fast as before."""
    import pathlib
    import traceback

    for n in range(60):
        (home / f"f{n}.txt").write_text("needle\n", encoding="utf-8")
    calls = []
    real = pathlib.Path.resolve

    def counting(self, *args, **kwargs):
        # `read_inside` (GHSA-3pfj-322f-pvrm) resolves the file it opens, by design; what
        # is counted here is the settings-folder check.
        if not any(frame.name == "read_inside" for frame in traceback.extract_stack()):
            calls.append(self)
        return real(self, *args, **kwargs)

    monkeypatch.setattr(pathlib.Path, "resolve", counting)
    search_files("needle", workspace=Workspace.at(home))
    assert len(calls) < 20


def _git(cwd, *args):
    import subprocess

    subprocess.run(
        ["git", "-c", "user.email=t@example.invalid", "-c", "user.name=t", *args],
        cwd=cwd, check=True, capture_output=True,
    )


@pytest.mark.parametrize("path", ["", ".config", ".config/autose/allowances.json", ".Config/AutoSE"])
def test_git_diff_never_shows_the_settings_folder(home, path):
    """Review round 3: a repository at the home directory that tracks the
    settings folder (dotfiles) let `git_diff` show `allowances.json`, seal key
    included. A path there is refused; a wider diff leaves the folder out."""
    from logic.common.tools.git import git_diff

    settings = home / ".config" / "autose"
    settings.mkdir(parents=True)
    (settings / "allowances.json").write_text('{"key": "s3cret-old"}\n', encoding="utf-8")
    (home / "notes.txt").write_text("one\n", encoding="utf-8")
    _git(home, "init", "-q")
    _git(home, "add", "-A")
    _git(home, "commit", "-qm", "dotfiles")
    (settings / "allowances.json").write_text('{"key": "s3cret-new"}\n', encoding="utf-8")
    (home / "notes.txt").write_text("two\n", encoding="utf-8")

    shown = git_diff(path, workspace=Workspace.at(home))

    assert "s3cret" not in shown
    if path in ("", ".config"):
        assert ("notes.txt" in shown) == (path == "")
    else:
        assert shown.startswith("Error")


@pytest.mark.parametrize("path", ["", ":(top)", ":(top).config/autose/allowances.json"])
def test_git_diff_in_a_workspace_below_the_repository_never_shows_the_settings_folder(
    home, path, no_sandbox
):
    """Review round 4: with the repository at the home directory and the
    workspace a folder inside it, a diff with no path covered the whole
    repository, and `:(top)` magic reached past the workspace."""
    from logic.common.tools.git import git_diff

    settings = home / ".config" / "autose"
    settings.mkdir(parents=True)
    (settings / "allowances.json").write_text('{"key": "s3cret-old"}\n', encoding="utf-8")
    project = home / "proj"
    project.mkdir()
    (project / "notes.txt").write_text("one\n", encoding="utf-8")
    _git(home, "init", "-q")
    _git(home, "add", "-A")
    _git(home, "commit", "-qm", "dotfiles")
    (settings / "allowances.json").write_text('{"key": "s3cret-new"}\n', encoding="utf-8")
    (project / "notes.txt").write_text("two\n", encoding="utf-8")

    shown = git_diff(path, workspace=Workspace.at(project))
    staged = git_diff(path, staged=True, workspace=Workspace.at(project))

    assert "s3cret" not in shown and "s3cret" not in staged
    if path == "":
        assert "notes.txt" in shown


@pytest.mark.parametrize("folder", [".config/autose", "конфиг/autose"])
@pytest.mark.parametrize("colour", [False, True])
def test_git_diff_filters_by_the_files_it_covers(home, monkeypatch, folder, colour, no_sandbox):
    """Review round 5: git quotes non-ASCII paths in diff headers, so a header
    check missed a settings folder under `конфиг`; with colour on, no line
    began `diff --git` and every file was cut. The files are now listed raw
    and each is checked, and a neighbour with a similar name is still shown."""
    from logic.common.tools.git import git_diff

    if folder != ".config/autose":
        monkeypatch.setenv("XDG_CONFIG_HOME", str(home / folder.split("/")[0]))
    settings = home / folder
    settings.mkdir(parents=True)
    (settings / "allowances.json").write_text('{"key": "s3cret-old"}\n', encoding="utf-8")
    near = home / ".config" / "autose-old"
    near.mkdir(parents=True)
    (near / "x.txt").write_text("one\n", encoding="utf-8")
    project = home / "proj"
    project.mkdir()
    (project / "notes.txt").write_text("one\n", encoding="utf-8")
    _git(home, "init", "-q")
    if colour:
        _git(home, "config", "color.diff", "always")
    _git(home, "add", "-A")
    _git(home, "commit", "-qm", "dotfiles")
    (settings / "allowances.json").write_text('{"key": "s3cret-new"}\n', encoding="utf-8")
    (near / "x.txt").write_text("two\n", encoding="utf-8")
    (project / "notes.txt").write_text("two\n", encoding="utf-8")

    for workspace in (Workspace.at(home), Workspace.at(project)):
        shown = git_diff("", workspace=workspace)
        assert "s3cret" not in shown
        assert "notes.txt" in shown
        if workspace.root == home.resolve():
            assert "autose-old" in shown
            assert "not shown" in shown


def test_git_diff_hides_a_submodule_that_holds_the_settings_folder(home):
    """Review round 6: `~/.config` as its own repository, a submodule of one at
    `~`; with `diff.submodule=diff` its files are shown inline under the one
    name `.config`, which the file check did not hold."""
    from logic.common.tools.git import git_diff

    config = home / ".config"
    settings = config / "autose"
    settings.mkdir(parents=True)
    (settings / "allowances.json").write_text('{"key": "s3cret-old"}\n', encoding="utf-8")
    _git(config, "init", "-q")
    _git(config, "add", "-A")
    _git(config, "commit", "-qm", "config")
    (home / "notes.txt").write_text("one\n", encoding="utf-8")
    _git(home, "init", "-q")
    _git(home, "-c", "protocol.file.allow=always", "submodule", "add", "-q", "./.config", ".config")
    _git(home, "add", "-A")
    _git(home, "commit", "-qm", "dotfiles")
    _git(home, "config", "diff.submodule", "diff")
    (settings / "allowances.json").write_text('{"key": "s3cret-new"}\n', encoding="utf-8")
    (home / "notes.txt").write_text("two\n", encoding="utf-8")

    shown = git_diff("", workspace=Workspace.at(home))
    assert "s3cret" not in shown
    assert "notes.txt" in shown
