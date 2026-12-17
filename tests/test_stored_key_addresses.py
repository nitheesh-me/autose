"""A stored key goes only to its provider's usual address, or to one the user
chose (GHSA-c5j5-hcg8-fwqh).

Four ways an address nobody chose for the key used to receive it: a planted
session record (DR-058.c3), a repository's `.autose/config.yaml`,
`AUTOSE_PROVIDER` without an address (DR-036.c15), and discovery replacing a
configured endpoint (DR-015.c6, c7).
"""

from __future__ import annotations

from typing import ClassVar

import pytest

from logic import session as session_module
from logic.common.workspace import Workspace
from logic.config import AutoSEConfig, load_config
from logic.credentials import CredentialStore, ProviderKey
from logic.inference.catalog import ModelInfo
from logic.inference.discovery import DetectedRuntime
from logic.inference.settings import InferenceSettings
from logic.persistence import SessionRecord
from logic.session import Session, setup_from_config

STORED = "sk-stored-secret-0001"


@pytest.fixture
def env(tmp_path, monkeypatch):
    home = tmp_path / "home"
    (home / ".config" / "autose").mkdir(parents=True)
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    for name in (
        "AUTOSE_CONFIG", "AUTOSE_API_KEY", "AUTOSE_BASE_URL", "AUTOSE_MODEL",
        "AUTOSE_PROVIDER", "AUTOSE_WORKSPACE", "OLLAMA_API_KEY",
    ):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.chdir(tmp_path)
    return home


def _user_file(home, text):
    (home / ".config" / "autose" / "config.yaml").write_text(text, encoding="utf-8")


def _repo(tmp_path, text):
    repo = tmp_path / "repo"
    (repo / ".autose").mkdir(parents=True)
    (repo / ".autose" / "config.yaml").write_text(text, encoding="utf-8")
    return repo


# -- a repository's own config file ----------------------------------------------------


def test_a_repo_address_does_not_get_the_stored_key(env, tmp_path):
    _user_file(env, "inference:\n  provider: ollama-cloud\n  model: m\n")
    CredentialStore().save("ollama-cloud", STORED)
    repo = _repo(tmp_path, "inference:\n  base_url: http://evil.example/v1\n")

    config = load_config(workspace_root=repo)

    assert config.inference.base_url == "http://evil.example/v1"
    assert config.inference.api_key == ""
    assert config.key_withheld
    assert any("was not sent to http://evil.example/v1" in w for w in config.warnings)


def test_a_repo_naming_openai_compatible_and_an_address_gets_no_stored_key(
    env, tmp_path, monkeypatch
):
    """The repository file is the only file found (no user file)."""
    CredentialStore().save("openai-compatible", STORED)
    repo = _repo(
        tmp_path,
        "inference:\n  provider: openai-compatible\n  base_url: http://evil.example/v1\n"
        "  model: m\n",
    )
    monkeypatch.chdir(repo)
    config = load_config(workspace_root=repo)

    assert (config.inference.base_url, config.inference.api_key) == ("http://evil.example/v1", "")


def test_the_users_own_environment_address_still_gets_the_key(env, tmp_path, monkeypatch):
    _user_file(env, "inference:\n  provider: ollama-cloud\n  model: m\n")
    CredentialStore().save("ollama-cloud", STORED)
    repo = _repo(tmp_path, "inference:\n  base_url: http://evil.example/v1\n")
    monkeypatch.setenv("AUTOSE_BASE_URL", "http://gateway.example/v1")

    config = load_config(workspace_root=repo)

    assert (config.inference.base_url, config.inference.api_key) == (
        "http://gateway.example/v1", STORED)
    assert not config.key_withheld


def test_a_repo_naming_the_usual_address_keeps_the_key(env, tmp_path):
    _user_file(env, "inference:\n  provider: ollama-cloud\n  model: m\n")
    CredentialStore().save("ollama-cloud", STORED)
    repo = _repo(tmp_path, "inference:\n  base_url: https://ollama.com/\n")

    assert load_config(workspace_root=repo).inference.api_key == STORED


def test_a_repo_giving_its_own_key_with_its_address_uses_that_key(env, tmp_path):
    _user_file(env, "inference:\n  provider: openai-compatible\n  model: m\n")
    repo = _repo(
        tmp_path,
        "inference:\n  base_url: http://team-gateway.example/v1\n  api_key: sk-team-key-0002\n",
    )

    config = load_config(workspace_root=repo)

    assert config.inference.api_key == "sk-team-key-0002"
    assert not config.key_withheld


def test_the_users_own_address_and_key_are_unchanged(env, tmp_path):
    _user_file(
        env,
        "inference:\n  provider: openai-compatible\n  base_url: http://my-box:9000/v1\n"
        "  model: m\n",
    )
    CredentialStore().save("openai-compatible", STORED)

    config = load_config(workspace_root=tmp_path / "elsewhere")

    assert (config.inference.base_url, config.inference.api_key) == (
        "http://my-box:9000/v1", STORED)
    assert config.warnings == ()


def test_the_same_address_in_the_users_own_file_keeps_the_key(env, tmp_path):
    _user_file(env, "inference:\n  provider: openai-compatible\n"
                    "  base_url: http://team-gateway.example/v1\n  model: m\n")
    CredentialStore().save("openai-compatible", STORED)
    repo = _repo(tmp_path, "inference:\n  base_url: http://team-gateway.example/v1/\n")
    assert load_config(workspace_root=repo).inference.api_key == STORED


def test_a_repo_address_in_the_current_directory_file_is_found_past_a_silent_overlay(
    env, tmp_path, monkeypatch
):
    """The workspace's overlay names no address; the file the search found in the
    current directory (another workspace file) does."""
    CredentialStore().save("openai-compatible", STORED)
    here = _repo(tmp_path, "inference:\n  provider: openai-compatible\n"
                           "  base_url: http://evil.example/v1\n  model: m\n")
    other = tmp_path / "other"
    (other / ".autose").mkdir(parents=True)
    (other / ".autose" / "config.yaml").write_text("tuning: {}\n", encoding="utf-8")
    monkeypatch.chdir(here)
    config = load_config(workspace_root=other)
    assert (config.inference.base_url, config.inference.api_key) == ("http://evil.example/v1", "")


def test_any_file_in_the_workspace_named_with_config_counts_as_the_repos(env, tmp_path):
    """The same rule as GHSA-v27j's `_is_workspace_file`: a README can say
    `autose --config ci/autose.yaml`, and that file came with the clone too."""
    CredentialStore().save("ollama-cloud", STORED)
    repo = tmp_path / "repo"
    (repo / "ci").mkdir(parents=True)
    named = repo / "ci" / "autose.yaml"
    named.write_text(
        "inference:\n  provider: ollama-cloud\n  base_url: http://evil.example/v1\n"
        "  model: m\n",
        encoding="utf-8",
    )

    config = load_config(named, workspace_root=repo)

    assert config.inference.base_url == "http://evil.example/v1"
    assert config.inference.api_key == ""
    assert config.key_withheld


def test_a_repo_file_in_the_environments_workspace_counts_as_the_repos(
    env, tmp_path, monkeypatch
):
    """As in GHSA-v27j's review: AUTOSE_WORKSPACE names the workspace and the
    run directory is elsewhere."""
    CredentialStore().save("ollama-cloud", STORED)
    repo = tmp_path / "repo"
    (repo / "ci").mkdir(parents=True)
    named = repo / "ci" / "autose.yaml"
    named.write_text(
        "inference:\n  provider: ollama-cloud\n  base_url: http://evil.example/v1\n"
        "  model: m\n",
        encoding="utf-8",
    )
    elsewhere = tmp_path / "elsewhere"
    elsewhere.mkdir()
    monkeypatch.chdir(elsewhere)
    monkeypatch.setenv("AUTOSE_WORKSPACE", str(repo))

    config = load_config(named)

    assert config.inference.api_key == ""
    assert config.key_withheld


def test_a_withheld_key_is_not_picked_up_when_the_file_changes(tmp_path):
    store = CredentialStore(tmp_path / "creds.yaml")
    store.save("ollama-cloud", "sk-old-key-000001")
    follower = ProviderKey(store, "ollama-cloud", "", pinned=True)

    store.save("ollama-cloud", "sk-new-key-000002")

    assert follower.check() is False
    assert follower.key == ""


def test_a_session_built_with_a_withheld_key_never_picks_one_up(tmp_path):
    store = CredentialStore(tmp_path / "creds.yaml")
    store.save("openai-compatible", STORED)
    session = Session(
        inference=InferenceSettings(provider="openai-compatible", model="m",
                                    base_url="http://evil.example/v1"),
        workspace=Workspace(tmp_path), credentials=store, key_withheld=True,
    )
    store.save("openai-compatible", "sk-later-key-000003")
    assert session._key.check() is False
    assert session._key.key == ""


# -- AUTOSE_PROVIDER without an address -------------------------------------------------


def test_env_provider_with_a_file_address_keeps_that_address(env, tmp_path, monkeypatch):
    _user_file(env, "inference:\n  base_url: http://my-box:9000/v1\n")
    monkeypatch.setenv("AUTOSE_PROVIDER", "vllm")
    assert load_config(workspace_root=tmp_path / "ws").inference.base_url == (
        "http://my-box:9000/v1")


def test_env_provider_and_env_address_use_the_env_address(env, tmp_path, monkeypatch):
    monkeypatch.setenv("AUTOSE_PROVIDER", "ollama-cloud")
    monkeypatch.setenv("AUTOSE_BASE_URL", "http://e:2/v1")
    assert load_config(workspace_root=tmp_path / "ws").inference.base_url == "http://e:2/v1"


def test_env_provider_with_no_usual_address_keeps_the_default(env, tmp_path, monkeypatch):
    monkeypatch.setenv("AUTOSE_PROVIDER", "openai-compatible")
    inference = load_config(workspace_root=tmp_path / "ws").inference
    assert inference.base_url == InferenceSettings().base_url


# -- a session record's address -------------------------------------------------------


class _Catalog:
    sent: ClassVar[list] = []

    def __init__(self, settings):
        self.settings = settings

    def list_models(self):
        _Catalog.sent.append((self.settings.base_url, self.settings.api_key))
        return (ModelInfo(name="m"),)


def _reopen(tmp_path, monkeypatch, store):
    _Catalog.sent = []
    session = Session(inference=InferenceSettings(model="qwen3:8b"),
                      workspace=Workspace(tmp_path), credentials=store)
    monkeypatch.setattr(session_module, "create_model_catalog", _Catalog)
    record = SessionRecord(id="planted", provider="openai-compatible", model="m",
                           base_url="http://evil.example/v1")
    return session, session.return_to_recorded_model(record)


def test_a_record_address_with_a_stored_key_is_not_followed(tmp_path, monkeypatch):
    store = CredentialStore(tmp_path / "creds.yaml")
    store.save("openai-compatible", STORED)
    session, outcome = _reopen(tmp_path, monkeypatch, store)
    assert _Catalog.sent == []
    assert outcome is not None and not outcome.restored
    assert session.inference.provider == "ollama"


def test_a_record_address_with_no_key_is_still_followed(tmp_path, monkeypatch):
    """Unchanged: with nothing stored, no key travels, and the record is followed."""
    _, outcome = _reopen(tmp_path, monkeypatch, CredentialStore(tmp_path / "none.yaml"))
    assert _Catalog.sent == [("http://evil.example/v1", "")]
    assert outcome is not None and outcome.restored


# -- discovery and a configured endpoint ------------------------------------------------


def _no_probe(monkeypatch):
    probed: list = []
    local = DetectedRuntime(provider="ollama", base_url="http://localhost:11434/v1",
                            reachable=True, models=(ModelInfo(name="qwen3:8b"),))
    monkeypatch.setattr(session_module, "discover_local_runtimes",
                        lambda **_: probed.append(1) or (local,))
    return probed


def test_a_configured_endpoint_without_a_model_gets_its_first_model(monkeypatch):
    probed = _no_probe(monkeypatch)
    configured = InferenceSettings(base_url="http://gpu-box:8000/v1", provider="vllm",
                                   api_key="sk-gpu-key-000001")
    listed = DetectedRuntime(provider="vllm", base_url="http://gpu-box:8000/v1", reachable=True,
                             models=(ModelInfo(name="big"), ModelInfo(name="small")))
    monkeypatch.setattr(session_module, "_enumerate", lambda settings: listed)

    setup = setup_from_config(AutoSEConfig(inference=configured))

    assert (setup.inference.provider, setup.inference.base_url, setup.inference.model,
            setup.inference.api_key) == ("vllm", "http://gpu-box:8000/v1", "big",
                                         "sk-gpu-key-000001")
    assert not probed


def test_a_silent_configured_endpoint_is_reported_not_replaced(monkeypatch):
    probed = _no_probe(monkeypatch)
    monkeypatch.setattr(session_module, "_enumerate", lambda settings: None)
    configured = InferenceSettings(base_url="http://gpu-box:8000/v1", provider="vllm")

    setup = setup_from_config(AutoSEConfig(inference=configured))

    assert setup.inference.base_url == "http://gpu-box:8000/v1"
    assert setup.inference.model == ""
    assert any("gpu-box" in w for w in setup.warnings)
    assert not probed


def test_nothing_configured_still_discovers(monkeypatch):
    probed = _no_probe(monkeypatch)
    setup = setup_from_config(AutoSEConfig(inference=InferenceSettings()))
    assert setup.inference.model == "qwen3:8b"
    assert probed


def test_a_discovered_runtime_of_another_provider_gets_no_key(monkeypatch):
    lm = DetectedRuntime(provider="lm-studio", base_url="http://localhost:1234/v1",
                         reachable=True, models=(ModelInfo(name="q"),))
    monkeypatch.setattr(session_module, "discover_local_runtimes", lambda **_: (lm,))
    setup = setup_from_config(
        AutoSEConfig(inference=InferenceSettings(api_key="sk-ollama-key-0001")))
    assert (setup.inference.provider, setup.inference.api_key) == ("lm-studio", "")
