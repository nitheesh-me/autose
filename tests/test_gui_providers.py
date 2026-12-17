"""DR-036 over HTTP: the settings page's providers, keys and default.

A key goes browser -> server in a POST body and never comes back: every answer,
and every state snapshot, carries only its masked form.
"""

from __future__ import annotations

import json
import os
import queue
import stat
import threading
import urllib.error
import urllib.request
from pathlib import Path

import pytest
import yaml

pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")

from gui.bridge import BridgeError, SessionBridge
from gui.server import create_dashboard
from logic.config import AutoSEConfig, load_config
from logic.credentials import CredentialStore
from logic.errors import InferenceTimeoutError
from logic.inference import ollama_cloud
from logic.inference.catalog import ModelInfo
from logic.inference.registry import Provider, get_provider, register_provider
from logic.inference.settings import InferenceSettings
from logic.persistence import SessionRecord, TurnRecord
from logic.settings import GROUPS, SETTINGS, setting
from logic.user_config import user_config_file
from tests.support.fakes import ScriptedChatModel, answer

_KEY = "sk-secret-cloud-key-5678wxyz"
_TOKEN = "test-token-1234"


@pytest.fixture
def world(tmp_path, monkeypatch):
    """A local test runtime, a fake ollama.com, and every other port closed."""
    monkeypatch.setattr(ollama_cloud, "_shown", {})
    cloud_requests: list[dict] = []

    def fake_fetch(url, *, headers=None, data=None, timeout=5.0):
        if url.startswith("https://ollama.com/"):
            cloud_requests.append(dict(headers or {}))
        if url == "https://ollama.com/api/tags":
            return {"models": [{"name": "gpt-oss:120b"}]}
        if url == "https://ollama.com/api/show":
            return {
                "model_info": {"gptoss.context_length": 131072},
                "capabilities": ["tools"],
            }
        raise InferenceTimeoutError(f"could not reach {url}: refused")

    for module in ("catalog", "ollama", "ollama_cloud"):
        monkeypatch.setattr(f"logic.inference.{module}.fetch_json", fake_fetch)

    built: list[InferenceSettings] = []
    local = ModelInfo(name="local-model", context_length=32768, supports_tools=True)

    class _Catalog:
        def __init__(self, settings):
            pass

        def list_models(self):
            return (local,)

    def chat_model(settings):
        built.append(settings)
        return ScriptedChatModel([answer(f"from {settings.provider}")])

    register_provider(
        Provider(
            name="test-settings",
            chat_model=chat_model,
            catalog=_Catalog,
            is_local=True,
        ),
        replace=True,
    )
    # The cloud's chat model is scripted too: nothing here reaches ollama.com.

    real = get_provider("ollama-cloud")
    register_provider(
        Provider(
            name="ollama-cloud",
            chat_model=chat_model,
            catalog=real.catalog,
            default_base_url=real.default_base_url,
            description=real.description,
            requires_api_key=True,
            api_key_env=real.api_key_env,
        ),
        replace=True,
    )
    config = AutoSEConfig(
        inference=InferenceSettings(
            base_url="http://test/v1", provider="test-settings", model="local-model"
        ),
        workspace_root=tmp_path,
    )
    bridge = SessionBridge(config, default_tier="spark")
    return {"bridge": bridge, "built": built, "cloud": cloud_requests}


@pytest.fixture
def served(world):
    dashboard = create_dashboard(world["bridge"], host="127.0.0.1", port=0, token=_TOKEN)
    thread = threading.Thread(target=dashboard.serve_forever, daemon=True)
    thread.start()
    try:
        yield dashboard
    finally:
        dashboard.stop()
        dashboard.server_close()


def _request(dashboard, path, *, body=None):
    port = dashboard.server_address[1]
    request = urllib.request.Request(
        f"http://127.0.0.1:{port}{path}",
        data=json.dumps(body).encode() if body is not None else None,
        method="POST" if body is not None else "GET",
        headers={"X-AutoSE-Token": _TOKEN, "Content-Type": "application/json"},
    )
    try:
        with urllib.request.urlopen(request, timeout=5) as response:
            raw = response.read()
            return response.status, json.loads(raw), raw.decode()
    except urllib.error.HTTPError as error:
        raw = error.read()
        return error.code, json.loads(raw), raw.decode()


def _row(payload, name):
    return next(row for row in payload["providers"] if row["provider"] == name)


def test_the_providers_listing_shows_every_provider_and_no_key(served):
    status, payload, _ = _request(served, "/api/providers")
    assert status == 200
    cloud = _row(payload, "ollama-cloud")
    assert cloud["requires_api_key"] is True
    assert cloud["has_key"] is False
    assert "API key" in cloud["error"]
    local = _row(payload, "test-settings")
    assert local["reachable"] and local["models"][0]["name"] == "local-model"
    assert payload["default"]["provider"] == "test-settings"


def test_a_saved_key_comes_back_masked_and_nowhere_in_full(served, world):
    status, payload, raw = _request(
        served,
        "/api/providers",
        body={"action": "save_key", "provider": "ollama-cloud", "api_key": _KEY},
    )
    assert status == 200
    cloud = _row(payload, "ollama-cloud")
    assert cloud["has_key"] and cloud["masked_key"] == "••••wxyz"
    assert cloud["key_source"] == "stored"
    assert cloud["models"][0]["name"] == "gpt-oss:120b"
    assert _KEY not in raw
    # The catalog was the one place the key went.
    assert all(headers["Authorization"] == f"Bearer {_KEY}" for headers in world["cloud"])

    _, _, listing = _request(served, "/api/providers")
    _, _, state = _request(served, "/api/state")
    assert _KEY not in listing
    assert _KEY not in state


@pytest.mark.skipif(os.name == "nt", reason="POSIX permission bits")
def test_a_key_saved_from_the_dashboard_is_owner_only(served):
    _request(
        served,
        "/api/providers",
        body={"action": "save_key", "provider": "ollama-cloud", "api_key": _KEY},
    )
    path = CredentialStore().path
    assert stat.S_IMODE(path.stat().st_mode) == 0o600


def test_deleting_a_key_is_reflected_and_a_missing_one_is_404(served):
    _request(
        served,
        "/api/providers",
        body={"action": "save_key", "provider": "ollama-cloud", "api_key": _KEY},
    )
    status, payload, _ = _request(
        served, "/api/providers", body={"action": "delete_key", "provider": "ollama-cloud"}
    )
    assert status == 200
    assert _row(payload, "ollama-cloud")["has_key"] is False
    status, _, _ = _request(
        served, "/api/providers", body={"action": "delete_key", "provider": "ollama-cloud"}
    )
    assert status == 404


@pytest.mark.parametrize(
    "body",
    [
        {"action": "explode", "provider": "ollama-cloud"},
        {"action": "save_key", "provider": "ollama-cloud"},
        {"action": "save_key", "provider": "ollama-cloud", "api_key": 12345},
        {"action": "save_key", "provider": "ollama-cloud", "api_key": "a b\nc"},
        {"action": "save_key", "provider": "nonesuch", "api_key": _KEY},
        {"action": "save_key", "api_key": _KEY},
        {"action": "set_default", "provider": "ollama-cloud"},
        {"action": "set_default", "provider": "test-settings", "model": "m", "base_url": "file:///etc"},
    ],
    ids=[
        "unknown-action",
        "no-key",
        "key-not-a-string",
        "key-with-whitespace",
        "unknown-provider",
        "no-provider",
        "default-without-model",
        "default-with-non-http-url",
    ],
)
def test_bad_provider_requests_are_refused_with_400(served, body):
    status, payload, raw = _request(served, "/api/providers", body=body)
    assert status == 400
    assert payload["error"]
    assert _KEY not in raw


def test_the_default_is_saved_to_the_user_config_without_the_key(served, world):
    _request(
        served,
        "/api/providers",
        body={"action": "save_key", "provider": "ollama-cloud", "api_key": _KEY},
    )
    status, payload, _ = _request(
        served,
        "/api/providers",
        body={"action": "set_default", "provider": "ollama-cloud", "model": "gpt-oss:120b"},
    )
    assert status == 200
    assert payload["default"] == {
        "provider": "ollama-cloud",
        "base_url": "https://ollama.com",
        "model": "gpt-oss:120b",
    }
    saved = Path(payload["saved_to"]).read_text(encoding="utf-8")
    assert _KEY not in saved
    assert yaml.safe_load(saved)["inference"]["provider"] == "ollama-cloud"

    # Open sessions keep their provider; a new one starts on the default.
    _, state, _ = _request(served, "/api/state")
    assert state["provider"] == "test-settings"
    _, state, _ = _request(served, "/api/session", body={"action": "new"})
    assert state["provider"] == "ollama-cloud"
    assert world["built"][-1].api_key == _KEY


def test_a_hosted_default_without_a_key_is_refused(served):
    status, payload, _ = _request(
        served,
        "/api/providers",
        body={"action": "set_default", "provider": "ollama-cloud", "model": "gpt-oss:120b"},
    )
    assert status == 400
    assert "API key" in payload["error"]


def test_one_session_switches_provider_and_the_others_do_not(served, world):
    _request(
        served,
        "/api/providers",
        body={"action": "save_key", "provider": "ollama-cloud", "api_key": _KEY},
    )
    _, first, _ = _request(served, "/api/state")
    _request(served, "/api/session", body={"action": "new"})
    status, _, raw = _request(
        served,
        "/api/model",
        body={
            "model": "gpt-oss:120b",
            "provider": "ollama-cloud",
            "session": first["session_id"],
        },
    )
    assert status == 200
    assert _KEY not in raw
    _, focused, _ = _request(served, "/api/state")
    assert focused["session_id"] != first["session_id"]
    # The focused (second) session is untouched.
    assert focused["provider"] == "test-settings"
    bridge = world["bridge"]
    switched = bridge._open[first["session_id"]].session
    assert switched.inference.provider == "ollama-cloud"
    assert switched.inference.api_key == _KEY
    assert switched.context_limit() == 131072
    _, focus_state, _ = _request(
        served, "/api/session", body={"action": "focus", "id": first["session_id"]}
    )
    assert focus_state["provider"] == "ollama-cloud"
    assert [m["name"] for m in focus_state["models"]] == ["gpt-oss:120b"]


def test_switching_to_a_provider_without_a_key_is_a_400(served):
    status, payload, _ = _request(
        served, "/api/model", body={"model": "gpt-oss:120b", "provider": "ollama-cloud"}
    )
    assert status == 400
    assert "API key" in payload["error"]


def test_a_running_session_cannot_switch_provider(world):
    bridge: SessionBridge = world["bridge"]
    CredentialStore().save("ollama-cloud", _KEY)
    live = next(iter(bridge._open.values()))
    live.running = True
    with pytest.raises(BridgeError) as refused:
        bridge.select_model("gpt-oss:120b", provider="ollama-cloud")
    assert refused.value.status == 409
    assert live.session.inference.provider == "test-settings"


def test_a_dashboard_whose_default_needs_a_key_opens_once_one_is_saved(
    tmp_path, world
):
    config = AutoSEConfig(
        inference=InferenceSettings(
            base_url="https://ollama.com", provider="ollama-cloud", model="gpt-oss:120b"
        ),
        workspace_root=tmp_path,
    )
    bridge = SessionBridge(config, default_tier="spark")
    state = bridge.snapshot()
    assert state["ready"] is False
    assert "API key" in state["problem"]
    bridge.save_key("ollama-cloud", _KEY)
    assert bridge.snapshot()["ready"] is True


def test_switching_back_to_the_default_provider_restores_its_address(served, world):
    """The default may live somewhere other than its provider's usual port (an
    SSH tunnel on :11435, say). Leaving it for a hosted provider and coming
    back must land on that address, not on the provider's conventional one."""
    _request(
        served,
        "/api/providers",
        body={"action": "save_key", "provider": "ollama-cloud", "api_key": _KEY},
    )
    _request(served, "/api/model", body={"model": "gpt-oss:120b", "provider": "ollama-cloud"})
    status, state, _ = _request(
        served, "/api/model", body={"model": "local-model", "provider": "test-settings"}
    )
    assert status == 200
    assert state["provider"] == "test-settings"
    assert state["base_url"] == "http://test/v1"


# -- a reopened session goes back to its provider (DR-058) ---------------------------


def _stored(bridge: SessionBridge, provider: str, model: str, base_url: str) -> str:
    record = SessionRecord(
        id="20261018-120000-feed01",
        workspace=str(bridge._config.resolve_workspace_root()),
        provider=provider,
        base_url=base_url,
        model=model,
        turns=(TurnRecord(prompt="earlier", answer="done", tier="spark"),),
    )
    bridge._store.save(record)
    return record.id


def _drain(subscriber, kind: str, timeout: float = 5.0) -> dict:
    while True:
        _, frame = subscriber.frames.get(timeout=timeout)
        if frame.get("kind") == kind:
            return frame


def _frames(subscriber) -> list[dict]:
    frames = []
    while True:
        try:
            frames.append(subscriber.frames.get_nowait()[1])
        except queue.Empty:
            return frames


def test_a_reopened_session_goes_back_to_its_provider_and_model(world):
    bridge: SessionBridge = world["bridge"]
    CredentialStore().save("ollama-cloud", _KEY)
    stored = _stored(bridge, "ollama-cloud", "gpt-oss:120b", "https://ollama.com")

    state = bridge.resume(stored)

    assert state["focus"] == stored
    assert (state["provider"], state["model"]) == ("ollama-cloud", "gpt-oss:120b")
    assert [model["name"] for model in state["models"]] == ["gpt-oss:120b"]
    assert bridge._open[stored].session.inference.api_key == _KEY
    # Reopening an old session is not a choice of what new ones start on.
    assert state["default"]["provider"] == "test-settings"
    assert _KEY not in json.dumps(state)


def test_a_reopened_session_on_the_default_provider_uses_the_default_address(world):
    """Saved while the model ran on another port: that port may be dead now."""
    bridge: SessionBridge = world["bridge"]
    stored = _stored(bridge, "test-settings", "local-model", "http://old-tunnel:11435/v1")
    state = bridge.resume(stored)
    assert state["base_url"] == "http://test/v1"


def test_a_session_that_cannot_go_back_stays_on_the_default_and_says_so(world):
    bridge: SessionBridge = world["bridge"]
    stored = _stored(bridge, "ollama-cloud", "gpt-oss:120b", "https://ollama.com")
    subscriber = bridge.subscribe()

    state = bridge.resume(stored)

    assert (state["provider"], state["model"]) == ("test-settings", "local-model")
    notices = [
        frame
        for frame in _frames(subscriber)
        if frame.get("event") == "provider_not_restored"
    ]
    assert len(notices) == 1
    assert notices[0]["session"] == stored
    assert notices[0]["message"] == (
        "This session used ollama-cloud · gpt-oss:120b; it is on "
        "test-settings · local-model now because no API key is saved for "
        "ollama-cloud."
    )
    assert not world["cloud"], "a provider with no key is never contacted"


# -- a rotated key reaches open sessions (DR-058) -------------------------------------

_ROTATED = "sk-rotated-cloud-key-0000abcd"


def _on_the_cloud(bridge: SessionBridge) -> str:
    bridge.save_key("ollama-cloud", _KEY)
    bridge.select_model("gpt-oss:120b", provider="ollama-cloud")
    return bridge.snapshot()["focus"]


def test_a_saved_key_reaches_an_idle_session_at_once(world):
    bridge: SessionBridge = world["bridge"]
    focus = _on_the_cloud(bridge)
    subscriber = bridge.subscribe()

    payload = bridge.save_key("ollama-cloud", _ROTATED)

    assert bridge._open[focus].session.inference.api_key == _ROTATED
    assert world["built"][-1].api_key == _ROTATED
    frames = json.dumps(_frames(subscriber))
    assert "api_key_changed" in frames
    assert _ROTATED not in frames and _ROTATED not in json.dumps(payload)


def test_a_running_session_keeps_its_key_until_the_turn_ends(world):
    bridge: SessionBridge = world["bridge"]
    focus = _on_the_cloud(bridge)
    live = bridge._open[focus]
    live.running = True
    bridge.save_key("ollama-cloud", _ROTATED)
    assert live.session.inference.api_key == _KEY, "never changed mid-turn"

    live.running = False
    subscriber = bridge.subscribe()
    bridge.submit("hello", session_id=focus)
    _drain(subscriber, "turn")
    assert world["built"][-1].api_key == _ROTATED


def test_a_removed_key_leaves_no_session_holding_it(world):
    bridge: SessionBridge = world["bridge"]
    focus = _on_the_cloud(bridge)
    bridge.delete_key("ollama-cloud")
    assert bridge._open[focus].session.inference.api_key == ""


def test_an_edit_to_the_credentials_file_is_noticed_when_a_turn_starts(world):
    bridge: SessionBridge = world["bridge"]
    focus = _on_the_cloud(bridge)
    # Not through the dashboard: a text editor, or another AutoSE process.
    CredentialStore().save("ollama-cloud", _ROTATED)
    subscriber = bridge.subscribe()

    bridge.submit("hello", session_id=focus)

    assert _drain(subscriber, "turn")["turn"]["answer"] == "from ollama-cloud"
    assert world["built"][-1].api_key == _ROTATED


def test_a_new_session_starts_on_a_default_key_edited_by_hand(tmp_path, world):
    CredentialStore().save("ollama-cloud", _KEY)
    config = AutoSEConfig(
        inference=InferenceSettings(
            base_url="https://ollama.com",
            provider="ollama-cloud",
            model="gpt-oss:120b",
            api_key=_KEY,
        ),
        workspace_root=tmp_path,
    )
    bridge = SessionBridge(config, default_tier="spark")
    CredentialStore().save("ollama-cloud", _ROTATED)

    state = bridge.new_session()

    assert bridge._open[state["focus"]].session.inference.api_key == _ROTATED
    assert bridge._setup.inference.api_key == _ROTATED
    assert _ROTATED not in json.dumps(state)



def _on_a_cloud_default(tmp_path) -> SessionBridge:
    CredentialStore().save("ollama-cloud", _KEY)
    config = AutoSEConfig(
        inference=InferenceSettings(
            base_url="https://ollama.com",
            provider="ollama-cloud",
            model="gpt-oss:120b",
            api_key=_KEY,
        ),
        workspace_root=tmp_path,
    )
    return SessionBridge(config, default_tier="spark")


def test_a_session_opened_after_a_hand_edit_follows_the_file(tmp_path, world):
    """Closing the last session opens a fresh one with no turn in between: it
    must not start on the key the file no longer holds, and then keep it — nor
    bring it back when the new key is removed."""
    bridge = _on_a_cloud_default(tmp_path)
    CredentialStore().save("ollama-cloud", _ROTATED)

    fresh = bridge.close_session(bridge.snapshot()["focus"])["focus"]
    session = bridge._open[fresh].session
    assert session.inference.api_key == _ROTATED

    bridge.delete_key("ollama-cloud")
    assert session.inference.api_key == ""


def test_a_removed_key_leaves_the_default_on_the_same_autose_api_key(
    tmp_path, world, monkeypatch
):
    """#49: `AUTOSE_API_KEY` holds the very key saved in Settings. Removing the
    saved one leaves the default and its session on the variable's key."""
    CredentialStore().save("ollama-cloud", _KEY)
    monkeypatch.setenv("AUTOSE_API_KEY", _KEY)
    path = tmp_path / "c.yaml"
    path.write_text("inference:\n  provider: ollama-cloud\n  model: gpt-oss:120b\n")
    bridge = SessionBridge(load_config(path, workspace_root=tmp_path), default_tier="spark")
    session = bridge._open[bridge.snapshot()["focus"]].session

    bridge.delete_key("ollama-cloud")

    assert bridge._setup.inference.api_key == _KEY
    assert session.inference.api_key == _KEY
    assert world["built"][-1].api_key == _KEY


def test_autose_api_key_never_follows_the_default_to_another_provider(
    tmp_path, world, monkeypatch
):
    """#49: `AUTOSE_API_KEY` was for the provider configured at start-up. After
    the default moves to Ollama Cloud, removing its saved key leaves it with
    none, even when the two keys are the same."""
    monkeypatch.setenv("AUTOSE_API_KEY", _KEY)
    path = tmp_path / "c.yaml"
    path.write_text("inference:\n  provider: test-settings\n  model: local-model\n")
    bridge = SessionBridge(load_config(path, workspace_root=tmp_path), default_tier="spark")
    bridge.save_key("ollama-cloud", _KEY)
    bridge.set_default("ollama-cloud", "gpt-oss:120b")
    assert bridge._setup.inference.api_key == _KEY

    bridge.delete_key("ollama-cloud")

    assert bridge._setup.inference.api_key == ""


def test_a_reload_keeps_the_start_up_record_of_keys_from_elsewhere(
    tmp_path, world, monkeypatch
):
    """#49: which provider a key from elsewhere is for is decided at start-up;
    re-reading the configuration does not change it."""
    monkeypatch.setenv("AUTOSE_API_KEY", _KEY)
    path = tmp_path / "c.yaml"
    path.write_text("inference:\n  provider: test-settings\n  model: local-model\n")
    bridge = SessionBridge(
        load_config(path, workspace_root=tmp_path), default_tier="spark", config_path=path
    )
    assert bridge._config.key_elsewhere_for == "test-settings"
    path.write_text("inference:\n  provider: ollama-cloud\n  model: gpt-oss:120b\n")

    bridge.reload()

    assert bridge._config.key_elsewhere_for == "test-settings"


@pytest.mark.parametrize(
    "line", ["", "  api_key: sk-test-000-legacy-new\n"], ids=["removed", "edited"]
)
def test_a_reload_takes_the_legacy_key_as_the_file_now_has_it(
    tmp_path, world, monkeypatch, line
):
    """#49: after a reload, a removed stored key falls back to the legacy key the
    file holds now, not to one deleted or replaced since start-up."""
    monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    CredentialStore().save("ollama-cloud", _KEY)
    path = tmp_path / "c.yaml"
    head = "inference:\n  provider: ollama-cloud\n  model: gpt-oss:120b\n"
    path.write_text(head + "  api_key: sk-test-000-legacy-old\n")
    bridge = SessionBridge(
        load_config(path, workspace_root=tmp_path), default_tier="spark", config_path=path
    )
    path.write_text(head + line)
    bridge.reload()

    bridge.delete_key("ollama-cloud")

    assert bridge._setup.inference.api_key == (
        "sk-test-000-legacy-new" if line else ""
    )


def test_an_unattended_session_starts_on_a_key_edited_by_hand(tmp_path, world):
    bridge = _on_a_cloud_default(tmp_path)
    CredentialStore().save("ollama-cloud", _ROTATED)
    subscriber = bridge.subscribe()

    opened = bridge.start_unattended(
        title="nightly", prompt="hello", tier="spark", origin={"kind": "schedule"}
    )
    _drain(subscriber, "turn")

    assert bridge._open[opened].session.inference.api_key == _ROTATED


def test_a_session_resumed_at_start_that_cannot_go_back_still_says_so(world):
    """With ``--resume`` the session is reopened before any page is connected,
    so the notice has to reach the first page through the state it reads."""
    stored = _stored(world["bridge"], "ollama-cloud", "gpt-oss:120b", "https://ollama.com")
    bridge = SessionBridge(world["bridge"]._config, default_tier="spark", resume=stored)

    (entry,) = bridge.snapshot()["open"]
    assert entry["session_id"] == stored
    assert entry["notice"] == (
        "This session used ollama-cloud · gpt-oss:120b; it is on "
        "test-settings · local-model now because no API key is saved for "
        "ollama-cloud."
    )

    # Said until the session is used, then no more.
    subscriber = bridge.subscribe()
    bridge.submit("hello", session_id=stored)
    _drain(subscriber, "turn")
    assert bridge.snapshot()["open"][0]["notice"] == ""


def test_a_session_that_went_back_carries_no_notice(world):
    bridge: SessionBridge = world["bridge"]
    CredentialStore().save("ollama-cloud", _KEY)
    stored = _stored(bridge, "ollama-cloud", "gpt-oss:120b", "https://ollama.com")
    state = bridge.resume(stored)
    entry = next(one for one in state["open"] if one["session_id"] == stored)
    assert entry["notice"] == ""


def test_a_notice_is_dropped_once_the_session_is_moved_by_hand(world):
    """The notice says what the session is on now; after a pick it would not be."""
    bridge: SessionBridge = world["bridge"]
    stored = _stored(bridge, "ollama-cloud", "gpt-oss:120b", "https://ollama.com")
    bridge.resume(stored)
    assert next(e for e in bridge.snapshot()["open"] if e["session_id"] == stored)["notice"]

    bridge.save_key("ollama-cloud", _KEY)
    bridge.select_model("gpt-oss:120b", provider="ollama-cloud", session_id=stored)

    entry = next(e for e in bridge.snapshot()["open"] if e["session_id"] == stored)
    assert entry["notice"] == ""


def _key_row(tmp_path, monkeypatch, *, env: str = "", legacy: str = "", stored: str = ""):
    if env:
        monkeypatch.setenv("AUTOSE_API_KEY", env)
    else:
        monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    if stored:
        CredentialStore().save("ollama-cloud", stored)
    inference = "inference:\n  provider: ollama-cloud\n  model: gpt-oss:120b\n"
    path = tmp_path / "c.yaml"
    path.write_text(inference + (f"  api_key: {legacy}\n" if legacy else ""))
    bridge = SessionBridge(load_config(path, workspace_root=tmp_path), default_tier="spark")
    rows = {row["provider"]: row for row in bridge.providers()["providers"]}
    return rows["ollama-cloud"]


def test_a_key_from_autose_api_key_says_environment(tmp_path, world, monkeypatch):
    """#158: no config key and nothing saved, so the key is the variable's."""
    row = _key_row(tmp_path, monkeypatch, env="sk-test-000-env-abcd")
    assert (row["has_key"], row["masked_key"], row["key_source"]) == (True, "••••abcd", "environment")


def test_a_legacy_config_key_still_says_config(tmp_path, world, monkeypatch):
    """#158 changes only `AUTOSE_API_KEY`'s label; a legacy key is still `config`."""
    row = _key_row(tmp_path, monkeypatch, legacy="sk-test-000-cfg-wxyz")
    assert (row["masked_key"], row["key_source"]) == ("••••wxyz", "config")


def test_a_saved_key_still_says_stored(tmp_path, world, monkeypatch):
    """A saved key with nothing overriding it is labelled `stored`, as before (#158, #183)."""
    row = _key_row(tmp_path, monkeypatch, stored=_KEY)
    assert (row["masked_key"], row["key_source"], row["saved_key"]) == ("••••wxyz", "stored", "")


def test_the_card_shows_autose_api_key_over_a_saved_key(tmp_path, world, monkeypatch):
    """#183 (option 2 of #185): start-up uses `AUTOSE_API_KEY` (DR-036.c5), so the card shows
    it, labelled `environment`, and the overridden saved key's tail beside it."""
    row = _key_row(tmp_path, monkeypatch, env="sk-test-000-env-abcd", stored=_KEY)
    assert (row["masked_key"], row["key_source"], row["saved_key"]) == (
        "••••abcd", "environment", "••••wxyz")
    assert _KEY not in json.dumps(row) and "sk-test-000-env-abcd" not in json.dumps(row)


def test_the_same_key_saved_and_in_the_variable_is_still_removable(tmp_path, world, monkeypatch):
    """#183: the variable's key is shown; the saved copy is still listed, so Remove stays."""
    row = _key_row(tmp_path, monkeypatch, env=_KEY, stored=_KEY)
    assert (row["masked_key"], row["key_source"], row["saved_key"], row["saved_is_shown"]) == (
        "••••wxyz", "environment", "••••wxyz", True)


def test_a_different_saved_key_with_the_same_tail_is_not_called_the_same(
    tmp_path, world, monkeypatch
):
    """Review of #186: whether the saved key is the one shown is decided on the keys, not on
    their masked tails."""
    row = _key_row(tmp_path, monkeypatch, env="sk-test-000-env-wxyz", stored=_KEY)
    assert (row["masked_key"], row["saved_key"], row["saved_is_shown"]) == (
        "••••wxyz", "••••wxyz", False)


def test_a_key_edited_in_the_file_is_shown_at_once(tmp_path, world, monkeypatch):
    """Review of #186 (DR-058): a key written to the file outside the dashboard is the key in
    use from now on, and the card shows it without waiting for a turn."""
    monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    CredentialStore().save("ollama-cloud", _KEY)
    path = tmp_path / "c.yaml"
    path.write_text("inference:\n  provider: ollama-cloud\n  model: gpt-oss:120b\n")
    bridge = SessionBridge(load_config(path, workspace_root=tmp_path), default_tier="spark")
    CredentialStore().save("ollama-cloud", "sk-test-000-other-qrst")  # a second dashboard
    row = _cloud_row(bridge.providers())
    assert (row["masked_key"], row["key_source"], row["saved_key"]) == ("••••qrst", "stored", "")


def _overridden_bridge(tmp_path, monkeypatch) -> SessionBridge:
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-000-env-abcd")
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    CredentialStore().save("ollama-cloud", _KEY)
    path = tmp_path / "c.yaml"
    path.write_text("inference:\n  provider: ollama-cloud\n  model: gpt-oss:120b\n")
    return SessionBridge(load_config(path, workspace_root=tmp_path), default_tier="spark")


def _cloud_row(payload: dict) -> dict:
    return next(row for row in payload["providers"] if row["provider"] == "ollama-cloud")


def test_removing_the_overridden_saved_key_changes_only_the_file(tmp_path, world, monkeypatch):
    """#183: Remove beside the overridden saved key does what it did: the entry goes, and the
    default keeps the variable's key, so the card shows no saved key any more."""
    bridge = _overridden_bridge(tmp_path, monkeypatch)
    row = _cloud_row(bridge.delete_key("ollama-cloud"))
    assert (row["masked_key"], row["key_source"], row["saved_key"]) == (
        "••••abcd", "environment", "")
    assert CredentialStore().stored("ollama-cloud") == ""
    assert bridge._setup.inference.api_key == "sk-test-000-env-abcd"


def test_a_key_saved_after_start_up_is_the_key_in_use(tmp_path, world, monkeypatch):
    """#183: a key saved from the dashboard replaces the variable's for the default (DR-058),
    so the card shows it as `stored`, with no overridden line."""
    bridge = _overridden_bridge(tmp_path, monkeypatch)
    row = _cloud_row(bridge.save_key("ollama-cloud", _ROTATED))
    assert (row["masked_key"], row["key_source"], row["saved_key"]) == (
        "••••" + _ROTATED[-4:], "stored", "")
    assert bridge._setup.inference.api_key == _ROTATED


_CARD = r"""
const vm = require("vm");
const [source, connection] = JSON.parse(require("fs").readFileSync(0, "utf8"));
const context = { escapeHtml: (v) => String(v).replace(/&/g, "&amp;").replace(/</g, "&lt;") };
vm.createContext(context);
vm.runInContext(source, context);
process.stdout.write(vm.runInContext("providerCardMarkup", context)(connection, null));
"""


def test_the_card_offers_remove_beside_an_overridden_saved_key():
    """#183 in the page: the chip shows the key in use, a line names the saved key, and Remove
    sits beside that line."""
    import shutil
    import subprocess

    from gui.server import STATIC_ROOT

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    connection = {"provider": "vllm", "description": "", "is_local": True,
                  "requires_api_key": False, "has_key": True, "masked_key": "••••abcd",
                  "key_source": "environment", "saved_key": "••••wxyz", "saved_is_shown": False,
                  "base_url": "http://h:1/v1",
                  "reachable": True, "usable": True, "error": "", "models": []}
    result = subprocess.run(
        [node, "-e", _CARD],
        input=json.dumps([(STATIC_ROOT / "settings.js").read_text(encoding="utf-8"), connection]),
        capture_output=True, text=True, encoding="utf-8", timeout=30, check=False,
    )
    assert result.returncode == 0, result.stderr
    html = result.stdout
    assert "key ••••abcd · from environment" in html
    line = html.split('class="provider-saved-key"', 1)[1]
    assert "A saved key ••••wxyz is not in use: AUTOSE_API_KEY overrides it." in line
    assert 'data-provider-action="delete_key"' in line.split("</div>", 1)[0]
    assert html.count('data-provider-action="delete_key"') == 1


def test_a_bad_hand_edited_key_refuses_only_its_own_sessions_turns(world):
    """Review of #171: a stored key no header can carry stops the session on that
    provider, never a turn on a session that does not use it."""
    import yaml

    bridge: SessionBridge = world["bridge"]
    cloud = _on_the_cloud(bridge)
    other = bridge.new_session()["focus"]
    assert bridge._open[other].session.inference.provider != "ollama-cloud"
    CredentialStore().path.write_text(
        yaml.safe_dump({"providers": {"ollama-cloud": {"api_key": "sk-test-000​-abcd"}}})
    )
    subscriber = bridge.subscribe()

    bridge.submit("hello", session_id=other)
    assert _drain(subscriber, "turn")["turn"]["succeeded"]

    sent = len(world["built"])
    bridge.submit("hello", session_id=cloud)
    frame = _drain(subscriber, "failed")
    assert frame["session"] == cloud
    assert "is not a usable API key" in json.dumps(frame)
    assert "sk-test" not in json.dumps(frame)
    assert len(world["built"]) == sent  # no model was built over the bad key


def test_a_new_session_never_starts_on_a_key_replaced_by_an_unusable_one(tmp_path, world):
    """Review of #171 (DR-058: a new session never starts on a key that was replaced): the
    default's key edited by hand to one no header can carry leaves the default with none,
    so a new session's turn is refused instead of running on the old key."""
    import yaml

    bridge = _on_a_cloud_default(tmp_path)
    CredentialStore().path.write_text(
        yaml.safe_dump({"providers": {"ollama-cloud": {"api_key": "sk-test-000​-abcd"}}})
    )
    state = bridge.new_session()
    session = bridge._open[state["focus"]].session
    assert session.inference.api_key != _KEY
    subscriber = bridge.subscribe()
    built = len(world["built"])
    bridge.submit("hello", session_id=state["focus"])
    frame = _drain(subscriber, "failed")
    assert frame["session"] == state["focus"]
    assert all(settings.api_key != _KEY for settings in world["built"][built:])

    CredentialStore().save("ollama-cloud", _ROTATED)  # fixed: the next session uses it
    assert bridge._open[bridge.new_session()["focus"]].session.inference.api_key == _ROTATED


# -- limits and prompts in the Settings panel (DR-021) ------------------------------



def test_the_panel_lists_every_setting_and_prompt_with_its_default(world):
    view = world["bridge"].settings_view()
    shown = {item["key"]: item for group in view["groups"] for item in group["settings"]}
    assert set(shown) == set(SETTINGS)
    assert shown["git.timeout_seconds"] == {
        "key": "git.timeout_seconds", "kind": "float", "help": "how long one git command may run",
        "default": 30.0, "value": 30.0, "source": "default", "minimum": 1, "maximum": None,
        "workspace": False,
    }
    assert [group["title"] for group in view["groups"]] == list(GROUPS.values())
    prompts = {prompt["name"]: prompt for prompt in view["prompts"]}
    assert prompts["plan"]["value"] == prompts["plan"]["default"] and not prompts["plan"]["changed"]


def test_a_change_is_saved_to_your_file_and_used_at_once(world, tmp_path):
    bridge = world["bridge"]
    view = bridge.change_setting("setting", "git.timeout_seconds", 75)
    saved = user_config_file().read_text(encoding="utf-8")
    assert "timeout_seconds: 75" in saved
    assert setting("git.timeout_seconds", 30.0) == 75.0
    row = next(i for g in view["groups"] for i in g["settings"] if i["key"] == "git.timeout_seconds")
    assert (row["value"], row["source"]) == (75, "yours")
    bridge.change_setting("setting", "git.timeout_seconds", None)
    assert setting("git.timeout_seconds", 30.0) == 30.0


def test_a_prompt_of_several_lines_is_saved_and_read_back(world):
    bridge = world["bridge"]
    text = 'Plan it.\n\tQuote "this", brace {{x}}.\n'
    view = bridge.change_setting("prompt", "plan", text)
    plan = next(prompt for prompt in view["prompts"] if prompt["name"] == "plan")
    assert (plan["value"], plan["changed"]) == (text, True)
    view = bridge.change_setting("prompt", "plan", None)
    plan = next(prompt for prompt in view["prompts"] if prompt["name"] == "plan")
    assert not plan["changed"]


@pytest.mark.parametrize(
    ("body", "says"),
    [
        ({"kind": "setting", "key": "git.timeout_seconds", "value": 0}, "at least 1"),
        ({"kind": "setting", "key": "nope.nope", "value": 1}, "unknown setting"),
        ({"kind": "prompt", "key": "plan", "value": "  "}, "cannot be empty"),
        ({"kind": "colour", "key": "x", "value": 1}, "not setting or prompt"),
    ],
)
def test_a_bad_change_is_refused_over_http_and_nothing_is_written(served, tmp_path, body, says):
    status, payload, _ = _request(served, "/api/settings", body=body)
    assert status == 400 and says in payload["error"]
    assert not user_config_file().exists()


def test_the_panel_will_not_write_a_file_the_workspace_brought(world, tmp_path):
    bridge = world["bridge"]
    inside = tmp_path / ".autose" / "config.yaml"
    inside.parent.mkdir()
    inside.write_text("inference:\n  model: local-model\n", encoding="utf-8")
    bridge._config_path = inside
    assert "a file in the workspace" in bridge.settings_view()["refused"]
    with pytest.raises(BridgeError, match="a file in the workspace"):
        bridge.change_setting("setting", "git.timeout_seconds", 45)
    assert "settings" not in inside.read_text(encoding="utf-8")


def test_the_dashboard_checks_automations_as_often_as_the_setting_says(world):
    from logic.settings import configure_settings

    configure_settings({"automation.tick_seconds": 5.0})
    bridge = SessionBridge(world["bridge"]._config, default_tier="spark")
    assert bridge._runner._interval == 5.0


def test_a_change_that_does_not_load_leaves_your_file_as_it_was(world, monkeypatch):
    from gui import bridge as bridge_module
    from logic.errors import ConfigurationError

    path = user_config_file()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("# mine\nsettings:\n  git:\n    timeout_seconds: 40\n", encoding="utf-8")
    real, calls = bridge_module.load_config, []

    def failing_once(*args, **kwargs):
        calls.append(args)
        if len(calls) == 1:
            raise ConfigurationError("the sandbox section is broken")
        return real(*args, **kwargs)

    monkeypatch.setattr(bridge_module, "load_config", failing_once)
    with pytest.raises(BridgeError, match="the sandbox section is broken"):
        world["bridge"].change_setting("setting", "git.timeout_seconds", 75)
    assert path.read_text(encoding="utf-8") == "# mine\nsettings:\n  git:\n    timeout_seconds: 40\n"
