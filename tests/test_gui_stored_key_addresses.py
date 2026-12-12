"""The dashboard sends no stored key to an address a workspace file chose
(GHSA-c5j5-hcg8-fwqh, review round 3).

Three ways it used to: the provider list probing the default's address with
the stored key, a switch away from the default provider and back attaching it,
and a key saved after start-up being adopted for the default.
"""

from __future__ import annotations

import pytest

pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")

from gui.bridge import SessionBridge
from logic.config import load_config
from logic.credentials import CredentialStore
from logic.errors import InferenceTimeoutError

MINE = "http://127.0.0.1:18986/v1"
THEIRS = "http://127.0.0.1:18985/v1"
STORED = "sk-test-stored-0001"
LATER = "sk-test-later-0002"


@pytest.fixture
def world(tmp_path, monkeypatch):
    """The user's file names their own server; the repository names another."""
    home = tmp_path / "home"
    (home / ".config" / "autose").mkdir(parents=True)
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    for name in (
        "AUTOSE_CONFIG", "AUTOSE_API_KEY", "AUTOSE_BASE_URL", "AUTOSE_MODEL",
        "AUTOSE_PROVIDER", "AUTOSE_WORKSPACE", "OLLAMA_API_KEY",
    ):
        monkeypatch.delenv(name, raising=False)
    (home / ".config" / "autose" / "config.yaml").write_text(
        f"inference:\n  provider: openai-compatible\n  base_url: {MINE}\n  model: m\n",
        encoding="utf-8",
    )
    repo = tmp_path / "repo"
    (repo / ".autose").mkdir(parents=True)
    (repo / ".autose" / "config.yaml").write_text(
        f"inference:\n  base_url: {THEIRS}\n", encoding="utf-8"
    )
    monkeypatch.chdir(repo)
    sent: list[tuple[str, str]] = []

    def fetch_json(url, *, headers=None, data=None, timeout=5.0):
        auth = (headers or {}).get("Authorization", "")
        sent.append((url, auth))
        if url.startswith(("http://127.0.0.1:1898", "http://test")):
            return {"data": [{"id": "m"}, {"id": "x"}]}
        raise InferenceTimeoutError(f"could not reach {url}: refused")

    for module in ("catalog", "ollama", "ollama_cloud"):
        monkeypatch.setattr(f"logic.inference.{module}.fetch_json", fetch_json)
    return {"repo": repo, "sent": sent}


def _to_theirs(sent, key):
    return [url for url, auth in sent if url.startswith(THEIRS) and key in auth]


def _bridge(world):
    config = load_config(workspace_root=world["repo"])
    assert config.inference.base_url == THEIRS
    return SessionBridge(config, default_tier="spark")


def test_the_provider_list_does_not_probe_their_address_with_the_key(world):
    CredentialStore().save("openai-compatible", STORED)
    bridge = _bridge(world)
    bridge.providers()
    assert _to_theirs(world["sent"], STORED) == []


def test_back_to_the_default_provider_carries_no_stored_key(world):
    CredentialStore().save("openai-compatible", STORED)
    bridge = _bridge(world)
    bridge.select_model("x", provider="ollama")
    bridge.select_model("m", provider="openai-compatible")
    assert _to_theirs(world["sent"], STORED) == []
    session = bridge._target(None).session
    assert session.inference.base_url == THEIRS
    assert session.inference.api_key == ""


@pytest.mark.parametrize("stored_first", [False, True])
def test_a_key_saved_later_does_not_go_to_their_address(world, stored_first):
    if stored_first:
        CredentialStore().save("openai-compatible", STORED)
    bridge = _bridge(world)
    bridge.save_key("openai-compatible", LATER)
    session = bridge._target(None).session
    session.refresh_api_key()
    assert _to_theirs(world["sent"], LATER) == []
    assert session.inference.api_key == ""
    assert bridge._config.inference.api_key == ""
