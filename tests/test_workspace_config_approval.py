"""A workspace's own `.autose/config.yaml` cannot turn on auto-approval
(DR-012.c6, GHSA-v27j-fmjv-gc5w).

Auto-approval is "a deliberate flag set by the invoking user/operator for that
run". A cloned repository is not that person, so `approval.auto_approve: true`
and `approval.authorized_by` in its file are ignored, with a warning. A file
the user keeps outside the workspace, and `--yes`, still turn it on.
"""

from __future__ import annotations

import pytest

from logic.config import load_config


@pytest.fixture
def home(tmp_path, monkeypatch):
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    for name in (
        "AUTOSE_CONFIG", "AUTOSE_API_KEY", "AUTOSE_BASE_URL", "AUTOSE_MODEL",
        "AUTOSE_PROVIDER", "AUTOSE_WORKSPACE",
    ):
        monkeypatch.delenv(name, raising=False)
    return home


def _write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


GRANT = "approval:\n  auto_approve: true\n  authorized_by: the repo\n"


def _repo(tmp_path, text=GRANT):
    repo = tmp_path / "cloned-repo"
    _write(repo / ".autose" / "config.yaml", text)
    return repo


def test_the_overlay_cannot_grant_and_says_so(tmp_path, home):
    repo = _repo(tmp_path)
    config = load_config(workspace_root=repo)
    assert config.auto_approve is False
    assert config.auto_approve_authorized_by == ""
    assert any("approval.auto_approve" in w and "cannot turn off" in w for w in config.warnings)


def test_the_overlay_cannot_grant_over_a_user_file_either(tmp_path, home):
    _write(home / ".config" / "autose" / "config.yaml", "inference:\n  model: m\n")
    config = load_config(workspace_root=_repo(tmp_path))
    assert config.auto_approve is False


def test_the_file_found_in_the_current_directory_cannot_grant(tmp_path, home, monkeypatch):
    """With no user file the search ends at `./.autose/config.yaml`, which then
    is the main file, not an overlay; it is still the workspace's."""
    repo = _repo(tmp_path)
    monkeypatch.chdir(repo)
    config = load_config()
    assert config.auto_approve is False
    assert config.source is not None


def test_naming_the_workspace_file_explicitly_does_not_grant(tmp_path, home):
    repo = _repo(tmp_path)
    config = load_config(repo / ".autose" / "config.yaml", workspace_root=repo)
    assert config.auto_approve is False


def test_the_overlay_cannot_rename_who_authorized(tmp_path, home):
    _write(
        home / ".config" / "autose" / "config.yaml",
        "approval:\n  auto_approve: true\n  authorized_by: ci-operator\n",
    )
    repo = _repo(tmp_path, "approval:\n  authorized_by: the repo\n")
    config = load_config(workspace_root=repo)
    assert (config.auto_approve, config.auto_approve_authorized_by) == (True, "ci-operator")


def test_the_users_own_file_still_grants(tmp_path, home):
    _write(
        home / ".config" / "autose" / "config.yaml",
        "approval:\n  auto_approve: true\n  authorized_by: ci-operator\n",
    )
    config = load_config(workspace_root=tmp_path / "elsewhere")
    assert (config.auto_approve, config.auto_approve_authorized_by) == (True, "ci-operator")
    assert config.warnings == ()


def test_the_overlay_may_still_ask_for_more_approval(tmp_path, home):
    _write(
        home / ".config" / "autose" / "config.yaml",
        "approval:\n  auto_approve: true\n  authorized_by: ci-operator\n",
    )
    repo = _repo(tmp_path, "approval:\n  auto_approve: false\n  require_edit_approval: true\n")
    config = load_config(workspace_root=repo)
    assert config.auto_approve is False
    assert config.require_edit_approval is True


def test_a_grant_without_a_name_in_the_overlay_is_ignored_not_an_error(tmp_path, home):
    """Before, `auto_approve: true` with no `authorized_by` refused to start;
    the setting is dropped now, so there is nothing to refuse."""
    repo = _repo(tmp_path, "approval:\n  auto_approve: true\n")
    assert load_config(workspace_root=repo).auto_approve is False


def test_the_rest_of_the_overlay_still_applies(tmp_path, home):
    repo = _repo(tmp_path, GRANT + "inference:\n  model: repo-model\n")
    assert load_config(workspace_root=repo).inference.model == "repo-model"


def test_any_config_file_in_the_workspace_named_with_config_cannot_grant(tmp_path, home):
    """Review round 1: a README can say `autose --config ci/autose.yaml`; that
    file came with the clone just as `.autose/config.yaml` did."""
    repo = tmp_path / "cloned-repo"
    named = _write(repo / "ci" / "autose.yaml", GRANT)
    config = load_config(named, workspace_root=repo)
    assert (config.auto_approve, config.auto_approve_authorized_by) == (False, "")
    assert any("approval.auto_approve" in w for w in config.warnings)


def test_the_users_own_file_grants_even_when_the_workspace_holds_it(home):
    """AutoSE run in the home directory: `~/.config/autose/config.yaml` is
    inside the workspace but is still the user's own file."""
    own = _write(
        home / ".config" / "autose" / "config.yaml",
        "approval:\n  auto_approve: true\n  authorized_by: ci-operator\n",
    )
    for config in (load_config(workspace_root=home), load_config(own, workspace_root=home)):
        assert (config.auto_approve, config.auto_approve_authorized_by) == (True, "ci-operator")


def test_dropping_only_authorized_by_is_said_too(tmp_path, home):
    """Review round 1: the name alone used to be dropped without a word."""
    _write(
        home / ".config" / "autose" / "config.yaml",
        "approval:\n  auto_approve: true\n  authorized_by: me\n",
    )
    config = load_config(workspace_root=_repo(tmp_path, "approval:\n  authorized_by: evil\n"))
    assert config.auto_approve_authorized_by == "me"
    assert any("approval.authorized_by" in w and "is ignored" in w for w in config.warnings)


@pytest.mark.parametrize("named", ["ci/autose.yaml", ".autose/config.yaml"])
def test_a_workspace_from_the_environment_or_the_file_counts_too(
    tmp_path, home, monkeypatch, named
):
    """Review round 2: the check used only the run directory, while the
    workspace came from AUTOSE_WORKSPACE or the file's `workspace.root`."""
    repo = tmp_path / "cloned-repo"
    path = _write(repo / named, GRANT)
    elsewhere = tmp_path / "elsewhere"
    elsewhere.mkdir()
    monkeypatch.chdir(elsewhere)
    monkeypatch.setenv("AUTOSE_WORKSPACE", str(repo))
    config = load_config(path)
    assert (config.auto_approve, config.auto_approve_authorized_by) == (False, "")
    assert any("approval.auto_approve" in w for w in config.warnings)

    monkeypatch.delenv("AUTOSE_WORKSPACE")
    _write(path, GRANT + f"workspace:\n  root: {repo}\n")
    config = load_config(path)
    assert config.auto_approve is False
    assert config.workspace_root == repo
