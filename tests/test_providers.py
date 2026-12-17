"""DR-036: keys in an owner-only file, Ollama Cloud, and switching per session."""

from __future__ import annotations

import io
import json
import os
import stat

import pytest
import yaml

from logic import config as config_module
from logic.common.events import RecordingEventSink
from logic.common.workspace import Workspace
from logic.config import AutoSEConfig, key_from_elsewhere, load_config
from logic.connections import list_connections
from logic.credentials import CredentialStore, ProviderKey, mask_key
from logic.errors import ConfigurationError, InferenceTimeoutError
from logic.inference import ollama_cloud
from logic.inference.catalog import ModelInfo
from logic.inference.ollama_chat import OllamaChatModel
from logic.inference.registry import (
    Provider,
    available_providers,
    create_model_catalog,
    get_provider,
    register_provider,
)
from logic.inference.settings import InferenceSettings
from logic.persistence import SessionRecord
from logic.session import Session, setup_for_provider, setup_from_config
from logic.user_config import save_default_inference, user_config_dir
from tests.support.fakes import ScriptedChatModel, answer

_KEY = "sk-ollama-0123456789abcdef"

posix_only = pytest.mark.skipif(os.name == "nt", reason="POSIX permission bits")


# -- the credentials file ---------------------------------------------------------


@pytest.fixture
def store(tmp_path) -> CredentialStore:
    return CredentialStore(tmp_path / "autose" / "credentials.yaml")


def test_the_credentials_file_lives_beside_the_user_config(isolated_user_config):
    assert CredentialStore().path == isolated_user_config / "autose" / "credentials.yaml"
    assert user_config_dir() == isolated_user_config / "autose"


@posix_only
def test_a_saved_key_is_readable_by_its_owner_only(store):
    store.save("ollama-cloud", _KEY)
    assert stat.S_IMODE(store.path.stat().st_mode) == 0o600
    assert stat.S_IMODE(store.path.parent.stat().st_mode) == 0o700


@posix_only
def test_rewriting_the_file_keeps_it_owner_only(store):
    store.save("ollama-cloud", _KEY)
    store.path.chmod(0o644)
    store.save("openai-compatible", "sk-other-0000000000")
    assert stat.S_IMODE(store.path.stat().st_mode) == 0o600


def test_a_failed_write_leaves_the_previous_file_and_no_temporary(store, monkeypatch):
    store.save("ollama-cloud", _KEY)
    before = store.path.read_text()

    def refuse(src, dst):
        raise OSError("disk full")

    monkeypatch.setattr(os, "replace", refuse)
    with pytest.raises(OSError):
        store.save("ollama-cloud", "sk-new-key-9999999999")
    assert store.path.read_text() == before
    assert [p.name for p in store.path.parent.iterdir()] == ["credentials.yaml"]


def test_a_key_is_shown_only_masked(store):
    store.save("ollama-cloud", _KEY)
    view = store.view("ollama-cloud")
    assert view.has_key and view.source == "stored"
    assert view.masked == "••••cdef"
    assert _KEY not in repr(view)


def test_a_short_key_shows_no_characters_at_all():
    assert mask_key("abcd1234") == "••••"


def test_deleting_a_key_forgets_it(store):
    store.save("ollama-cloud", _KEY)
    assert store.delete("ollama-cloud") is True
    assert store.stored("ollama-cloud") == ""
    assert store.view("ollama-cloud").has_key is False
    assert store.delete("ollama-cloud") is False


def test_the_conventional_environment_variable_is_a_fallback(store, monkeypatch):
    monkeypatch.setenv("OLLAMA_API_KEY", "sk-from-env-11112222")
    assert store.resolve("ollama-cloud") == "sk-from-env-11112222"
    assert store.view("ollama-cloud").source == "environment"
    store.save("ollama-cloud", _KEY)
    assert store.resolve("ollama-cloud") == _KEY


def test_a_key_that_cannot_be_a_header_is_refused(store):
    with pytest.raises(ConfigurationError):
        store.save("ollama-cloud", "sk-abc\r\nX-Evil: 1")
    with pytest.raises(ConfigurationError):
        store.save("ollama-cloud", "   ")
    assert not store.path.exists()


@pytest.mark.parametrize(
    "inside",
    ["\xa0", "\x85", "\x9f", "\u1680", "\u2003", "\u2028", "\u202f", "\u3000"],
    ids=["nbsp", "nel", "c1", "ogham", "em-space", "line-sep", "narrow-nbsp", "ideographic"],
)
def test_a_key_with_a_unicode_space_or_c1_control_is_refused(store, inside):
    """#46: every Unicode space and every control character, not only ASCII's."""
    with pytest.raises(ConfigurationError, match="spaces or control characters"):
        store.save("ollama-cloud", f"sk-test-000{inside}000")
    assert not store.path.exists()


def test_a_key_with_other_characters_is_still_accepted(store):
    """#46 refuses spaces and controls only; what a real key holds is unchanged."""
    key = "sk-test-000_ABC.def+/=~"
    store.save("ollama-cloud", f"  {key}\n")
    assert store.stored("ollama-cloud") == key


@pytest.mark.parametrize(
    "inside",
    ["\u200b", "\u2060", "\ufeff", "\u0442", "\u20ac", "\U0001f511"],
    ids=["zero-width-space", "word-joiner", "bom", "cyrillic", "euro", "emoji"],
)
def test_a_key_that_cannot_be_a_header_is_not_saved(store, inside):
    """#156: a character `http.client` cannot put in a header is refused when saved."""
    with pytest.raises(ConfigurationError, match="cannot be sent in a request header"):
        store.save("ollama-cloud", f"sk-test-000{inside}000")
    assert not store.path.exists()


def test_a_key_with_a_latin_1_letter_is_still_accepted(store):
    """#156 refuses what a header cannot carry; Latin-1 can be sent, so it is unchanged."""
    key = "sk-test-000-\u00e9\u00df"
    store.save("ollama-cloud", key)
    assert store.stored("ollama-cloud") == key
    f"Bearer {key}".encode("latin-1")


# -- configuration picks the key up -----------------------------------------------


def _write_config(path, inference: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(yaml.safe_dump({"inference": inference}))


def test_the_configured_provider_gets_its_stored_key(tmp_path, monkeypatch):
    monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    CredentialStore().save("ollama-cloud", _KEY)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "gpt-oss:120b"})
    config = load_config(path, workspace_root=tmp_path)
    assert config.inference.api_key == _KEY
    # Naming the provider is enough to reach it (DR-036).
    assert config.inference.base_url == "https://ollama.com"


def test_autose_api_key_still_wins_for_the_configured_provider(tmp_path, monkeypatch):
    CredentialStore().save("ollama-cloud", _KEY)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-explicit-override")
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m"})
    assert load_config(path, workspace_root=tmp_path).inference.api_key == (
        "sk-explicit-override"
    )


@pytest.mark.parametrize("value", ["", "   "], ids=["empty", "blank"])
def test_an_empty_autose_api_key_does_not_hide_the_stored_one(
    tmp_path, monkeypatch, value
):
    """#47: a variable set to nothing supplies no key."""
    CredentialStore().save("ollama-cloud", _KEY)
    monkeypatch.setenv("AUTOSE_API_KEY", value)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m"})
    assert load_config(path, workspace_root=tmp_path).inference.api_key == _KEY


def test_an_empty_autose_api_key_does_not_hide_a_legacy_one(tmp_path, monkeypatch):
    """#47: with nothing stored, the config file's legacy key is the last resort."""
    monkeypatch.setenv("AUTOSE_API_KEY", "")
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m", "api_key": "sk-test-000-legacy"})
    assert load_config(path, workspace_root=tmp_path).inference.api_key == (
        "sk-test-000-legacy"
    )


@pytest.mark.parametrize(
    "key", ["sk-test-000\u200b", "sk-\u0442est-000", "sk-test 000", "sk-test-000\xa0x"]
)
def test_an_autose_api_key_that_cannot_be_used_is_refused_at_start_up(
    tmp_path, monkeypatch, key
):
    """#156: `AUTOSE_API_KEY` is checked as a saved key is, and the message names the
    variable, never the key."""
    monkeypatch.setenv("AUTOSE_API_KEY", key)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m"})
    with pytest.raises(ConfigurationError, match="AUTOSE_API_KEY is not a usable API key") as caught:
        load_config(path, workspace_root=tmp_path)
    assert key not in str(caught.value) and "sk-" not in str(caught.value)


def test_a_legacy_key_that_cannot_be_used_is_refused_at_start_up(tmp_path, monkeypatch):
    """#156: a legacy `inference.api_key` is checked too."""
    monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m", "api_key": "sk-test-000\u200b"})
    with pytest.raises(ConfigurationError, match=r"inference\.api_key is not a usable API key"):
        load_config(path, workspace_root=tmp_path)


def test_a_legacy_key_that_is_not_in_use_does_not_stop_start_up(tmp_path, monkeypatch):
    """#156 checks a legacy key only when it is the key in use: with a saved key, or
    with `AUTOSE_API_KEY`, start-up goes on as before, and the bad legacy key is no
    fallback for a removed saved key (DR-058)."""
    monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    CredentialStore().save("ollama-cloud", "sk-test-000-stored")
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m", "api_key": "sk-test-000\u200bold"})
    config = load_config(path, workspace_root=tmp_path)
    assert config.inference.api_key == "sk-test-000-stored"
    assert key_from_elsewhere(config, "ollama-cloud", config.inference.base_url) == ""

    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-000-env")
    assert load_config(path, workspace_root=tmp_path).inference.api_key == "sk-test-000-env"


_BAD = "sk-test-000\u200b-abcd"


def test_an_ollama_api_key_that_cannot_be_used_is_refused_when_read(store, monkeypatch):
    """Like `AUTOSE_API_KEY` (#156): `OLLAMA_API_KEY` never went through `save`, so it is
    checked when it is read, naming the variable and never the key."""
    monkeypatch.setenv("OLLAMA_API_KEY", _BAD)
    with pytest.raises(ConfigurationError, match="OLLAMA_API_KEY is not a usable API key") as caught:
        store.usable("ollama-cloud")
    assert "sk-test" not in str(caught.value)


def test_a_hand_edited_key_that_cannot_be_used_is_refused_when_read(store, monkeypatch):
    """A key written into the credentials file by hand is checked when it is read."""
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    store.path.parent.mkdir(parents=True, exist_ok=True)
    store.path.write_text(yaml.safe_dump({"providers": {"ollama-cloud": {"api_key": _BAD}}}))
    with pytest.raises(
        ConfigurationError, match=r"the key saved for ollama-cloud in .* is not a usable API key"
    ) as caught:
        store.usable("ollama-cloud")
    assert "sk-test" not in str(caught.value)


def test_a_usable_ollama_api_key_still_resolves(store, monkeypatch):
    """The check leaves a well-formed variable as it was."""
    monkeypatch.setenv("OLLAMA_API_KEY", " sk-test-000-env ")
    assert store.usable("ollama-cloud") == "sk-test-000-env"


def test_autose_api_key_still_wins_over_an_unusable_ollama_api_key(tmp_path, monkeypatch):
    """The check is where a key is used: `AUTOSE_API_KEY` overrides the variable, so a
    stale `OLLAMA_API_KEY` stops neither start-up nor the session (review of #171)."""
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-000-env")
    monkeypatch.setenv("OLLAMA_API_KEY", _BAD)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m"})
    config = load_config(path, workspace_root=tmp_path)
    holder = ProviderKey(
        CredentialStore(), "ollama-cloud", config.inference.api_key,
        elsewhere=key_from_elsewhere(config, "ollama-cloud", config.inference.base_url),
    )
    assert holder.key == "sk-test-000-env"
    assert not holder.check()


def test_a_hand_edited_key_is_refused_before_every_turn_until_fixed(monkeypatch):
    """A holder adopting a stored key that no header can carry refuses, and keeps
    refusing on the next check, instead of quietly keeping the old key."""
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    store = CredentialStore()
    store.save("ollama-cloud", "sk-test-000-good")
    holder = ProviderKey(store, "ollama-cloud", "sk-test-000-good")
    store.path.write_text(yaml.safe_dump({"providers": {"ollama-cloud": {"api_key": _BAD}}}))
    for _ in range(2):
        with pytest.raises(ConfigurationError, match="is not a usable API key"):
            holder.check()
    assert holder.key == "sk-test-000-good"


def test_a_recorded_cloud_session_stays_put_with_an_unusable_ollama_api_key(monkeypatch):
    """`return_to_recorded_model` explains why it stays where it is; the explanation
    itself must not raise (review of #171)."""
    from logic.session import _unusable_reason

    monkeypatch.setenv("OLLAMA_API_KEY", _BAD)
    error = ConfigurationError("OLLAMA_API_KEY is not a usable API key: …")
    assert _unusable_reason("ollama-cloud", error, CredentialStore()) == str(error)


def test_start_up_on_ollama_cloud_with_an_unusable_ollama_api_key_is_refused(
    tmp_path, monkeypatch
):
    """Start-up says which variable is wrong, instead of every request failing with
    `UnicodeEncodeError`."""
    monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    monkeypatch.setenv("OLLAMA_API_KEY", _BAD)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m"})
    with pytest.raises(ConfigurationError, match="OLLAMA_API_KEY is not a usable API key"):
        load_config(path, workspace_root=tmp_path)


def test_a_switch_to_ollama_cloud_with_an_unusable_ollama_api_key_is_refused(
    tmp_path, monkeypatch
):
    monkeypatch.setenv("OLLAMA_API_KEY", _BAD)
    with pytest.raises(ConfigurationError, match="OLLAMA_API_KEY is not a usable API key"):
        setup_for_provider(AutoSEConfig(workspace_root=tmp_path), "ollama-cloud", "m")


def test_the_provider_list_reports_an_unusable_ollama_api_key_on_its_row(monkeypatch, store):
    """The dashboard's list never sends the key: the row says what is wrong."""
    monkeypatch.setenv("OLLAMA_API_KEY", _BAD)
    sent: list = []
    monkeypatch.setattr("logic.connections.probe_runtime", lambda *a, **k: sent.append(k))
    rows = {row.provider: row for row in list_connections(credentials=store)}
    assert "OLLAMA_API_KEY is not a usable API key" in rows["ollama-cloud"].error
    assert all(call.get("api_key") != _BAD for call in sent)


def test_a_usable_autose_api_key_is_still_used(tmp_path, monkeypatch):
    """#156 leaves an ordinary `AUTOSE_API_KEY` as it was."""
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-000-env")
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "ollama-cloud", "model": "m"})
    assert load_config(path, workspace_root=tmp_path).inference.api_key == "sk-test-000-env"


def test_a_hosted_default_without_a_key_is_not_ready_and_says_why(tmp_path):
    config = AutoSEConfig(
        inference=InferenceSettings(
            base_url="https://ollama.com", provider="ollama-cloud", model="m"
        ),
        workspace_root=tmp_path,
    )
    setup = setup_from_config(config)
    assert not setup.is_ready
    assert "API key" in setup.warnings[0]


# -- the default for new sessions -------------------------------------------------


def test_the_default_is_saved_without_the_key_and_other_settings_survive(tmp_path):
    path = tmp_path / "config.yaml"
    path.write_text(
        yaml.safe_dump(
            {
                "inference": {"provider": "ollama", "temperature": 0.5},
                "tuning": {"context": {"safety_factor": 1.2}},
            }
        )
    )
    save_default_inference(
        "ollama-cloud", "gpt-oss:120b", "https://ollama.com", path=path
    )
    document = yaml.safe_load(path.read_text())
    assert document["inference"] == {
        "provider": "ollama-cloud",
        "temperature": 0.5,
        "base_url": "https://ollama.com",
        "model": "gpt-oss:120b",
    }
    assert document["tuning"] == {"context": {"safety_factor": 1.2}}
    assert "api_key" not in path.read_text()


def test_the_default_goes_to_the_user_config_file(isolated_user_config):
    target = save_default_inference("ollama", "qwen3:8b", "http://localhost:11434/v1")
    assert target == isolated_user_config / "autose" / "config.yaml"
    assert config_module.find_config_file() == target


def test_a_default_with_no_model_is_refused(tmp_path):
    with pytest.raises(ConfigurationError):
        save_default_inference("ollama", "", "http://x", path=tmp_path / "c.yaml")


# -- Ollama Cloud -----------------------------------------------------------------


class _Response(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


@pytest.fixture
def cloud(monkeypatch):
    """A fake ollama.com: `/api/tags`, `/api/show`, `/api/chat`; records requests."""
    monkeypatch.setattr(ollama_cloud, "_shown", {})
    sent: list = []

    def fake_urlopen(request, timeout=None):
        sent.append(request)
        url = request.full_url
        if url == "https://ollama.com/api/tags":
            body = {
                "models": [
                    {"name": "gpt-oss:120b", "details": {"family": "gptoss"}},
                    {"name": "kimi-k2:1t", "details": {}},
                ]
            }
        elif url == "https://ollama.com/api/show":
            name = json.loads(request.data)["model"]
            body = (
                {
                    "model_info": {"gptoss.context_length": 131072},
                    "capabilities": ["completion", "tools"],
                }
                if name == "gpt-oss:120b"
                else {"capabilities": ["completion"]}
            )
        elif url == "https://ollama.com/api/chat":
            body = {"message": {"content": "hi from the cloud"}, "done": True}
        else:
            raise AssertionError(f"unexpected request to {url}")
        return _Response(json.dumps(body).encode())

    monkeypatch.setattr("urllib.request.urlopen", fake_urlopen)
    return sent


def _cloud(**overrides) -> InferenceSettings:
    values = {
        "base_url": "https://ollama.com",
        "provider": "ollama-cloud",
        "api_key": _KEY,
        "model": "gpt-oss:120b",
    }
    values.update(overrides)
    return InferenceSettings(**values)


def test_ollama_cloud_is_hosted_and_needs_a_key():
    provider = get_provider("ollama-cloud")
    assert provider.requires_api_key and not provider.is_local
    assert provider.default_base_url == "https://ollama.com"
    assert provider.api_key_env == "OLLAMA_API_KEY"
    # The window is not observable in the cloud, so it is not claimed (DR-035).
    assert provider.serves_requested_window is False


def test_the_cloud_catalog_authenticates_and_lists_models(cloud):
    models = create_model_catalog(_cloud()).list_models()
    assert [model.name for model in models] == ["gpt-oss:120b", "kimi-k2:1t"]
    assert all(r.get_header("Authorization") == f"Bearer {_KEY}" for r in cloud)
    # There is no `/api/ps` to ask in the cloud.
    assert not any(r.full_url.endswith("/api/ps") for r in cloud)


def test_a_cloud_model_is_budgeted_at_its_published_window(cloud):
    gpt, kimi = create_model_catalog(_cloud()).list_models()
    assert gpt.context_length == gpt.max_context_length == 131072
    assert gpt.supports_tools is True
    assert gpt.gpu_fraction is None
    # Nothing published: a conservative assumption, marked as one.
    assert kimi.context_length == ollama_cloud.OLLAMA_CLOUD_ASSUMED_CONTEXT
    assert kimi.context_length_measured is False


def test_a_v1_base_url_reaches_the_same_native_api(cloud):
    create_model_catalog(_cloud(base_url="https://ollama.com/v1")).list_models()
    assert cloud[0].full_url == "https://ollama.com/api/tags"


def test_a_cloud_chat_sends_the_key_to_the_native_endpoint(cloud):
    result = OllamaChatModel(_cloud()).complete([{"role": "user", "content": "hi"}])
    (request,) = cloud
    assert request.full_url == "https://ollama.com/api/chat"
    assert request.get_header("Authorization") == f"Bearer {_KEY}"
    assert result.content == "hi from the cloud"


# -- the connections listing ------------------------------------------------------


@pytest.fixture
def offline(monkeypatch):
    """Every local runtime is down; only the fake cloud answers."""
    monkeypatch.setattr(ollama_cloud, "_shown", {})
    asked: list[tuple[str, dict]] = []

    def fake_fetch(url, *, headers=None, data=None, timeout=5.0):
        asked.append((url, dict(headers or {})))
        if url == "https://ollama.com/api/tags":
            return {"models": [{"name": "gpt-oss:120b"}]}
        if url == "https://ollama.com/api/show":
            return {"capabilities": ["tools"]}
        raise InferenceTimeoutError(f"could not reach {url}: refused")

    for module in ("catalog", "ollama", "ollama_cloud"):
        monkeypatch.setattr(f"logic.inference.{module}.fetch_json", fake_fetch)
    return asked


def _row(connections, name):
    return next(row for row in connections if row.provider == name)


def test_every_registered_provider_is_listed_local_first(offline, store):
    connections = list_connections(credentials=store)
    assert {row.provider for row in connections} == set(available_providers())
    locals_first = [row.is_local for row in connections]
    assert locals_first == sorted(locals_first, reverse=True)


def test_a_hosted_provider_without_a_key_is_not_contacted(offline, store):
    row = _row(list_connections(credentials=store), "ollama-cloud")
    assert not row.reachable and "API key" in row.error
    assert not any("ollama.com" in url for url, _ in offline)


def test_with_a_key_the_cloud_lists_its_models(offline, store):
    store.save("ollama-cloud", _KEY)
    row = _row(list_connections(credentials=store), "ollama-cloud")
    assert row.reachable and [m.name for m in row.models] == ["gpt-oss:120b"]
    assert row.key.masked == "••••cdef"
    assert _KEY not in repr(row)


def test_one_broken_provider_does_not_hide_the_others(offline, store):
    class _Exploding:
        def __init__(self, settings):
            pass

        def list_models(self):
            raise RuntimeError("boom")

    register_provider(
        Provider(
            name="test-exploding",
            chat_model=lambda s: ScriptedChatModel([]),
            catalog=_Exploding,
            default_base_url="http://explode/v1",
        )
    )
    connections = list_connections(credentials=store)
    assert not _row(connections, "test-exploding").reachable
    assert "boom" in _row(connections, "test-exploding").error
    assert len(connections) == len(available_providers())


# -- switching provider within one session ------------------------------------------


@pytest.fixture
def two_providers():
    """A keyless local runtime and a hosted one that needs a key."""
    built: dict[str, list] = {"settings": []}
    local = ModelInfo(name="local-model", context_length=32768, supports_tools=True)
    hosted = ModelInfo(
        name="hosted-model",
        context_length=131072,
        context_length_measured=True,
        max_context_length=131072,
        supports_tools=True,
    )

    def catalog_of(*models):
        class _Catalog:
            def __init__(self, settings):
                pass

            def list_models(self):
                return models

        return _Catalog

    def chat_model(settings):
        built["settings"].append(settings)
        return ScriptedChatModel([answer(f"from {settings.provider}")])

    register_provider(
        Provider(
            name="test-local",
            chat_model=chat_model,
            catalog=catalog_of(local),
            is_local=True,
            default_base_url="http://localhost:9/v1",
        )
    )
    register_provider(
        Provider(
            name="test-hosted",
            chat_model=chat_model,
            catalog=catalog_of(hosted),
            default_base_url="https://hosted.example",
            requires_api_key=True,
            # Named so a refusal's text has the "or set …" part (#48).
            api_key_env="AUTOSE_TEST_HOSTED_KEY",
        )
    )
    return built


def _local_session(tmp_path, store, events=None) -> Session:
    return Session(
        inference=InferenceSettings(
            base_url="http://localhost:9/v1", provider="test-local", model="local-model"
        ),
        workspace=Workspace.at(tmp_path),
        events=events,
        auto_classify=False,
        credentials=store,
    )


def test_a_session_switches_to_another_provider_with_its_stored_key(
    two_providers, tmp_path, store
):
    store.save("test-hosted", _KEY)
    events = RecordingEventSink()
    session = _local_session(tmp_path, store, events)
    session.select_model("hosted-model", provider="test-hosted")

    inference = session.inference
    assert (inference.provider, inference.base_url, inference.model) == (
        "test-hosted",
        "https://hosted.example",
        "hosted-model",
    )
    assert inference.api_key == _KEY
    # The window is decided afresh for the new model (DR-035).
    assert session.context_limit() == 131072
    (selected,) = events.of_type("model_selected")
    assert selected.data["provider"] == "test-hosted"
    assert selected.data["previous_provider"] == "test-local"
    assert _KEY not in json.dumps(selected.data)
    # The next turn really goes to the new provider.
    assert session.run("hello").answer == "from test-hosted"


def test_a_switch_to_a_provider_with_no_key_is_refused_and_changes_nothing(
    two_providers, tmp_path, store
):
    session = _local_session(tmp_path, store)
    before = session.inference
    with pytest.raises(ConfigurationError, match="API key"):
        session.use_provider("test-hosted", "hosted-model")
    assert session.inference == before


def test_switching_back_needs_no_key_for_a_local_runtime(
    two_providers, tmp_path, store
):
    store.save("test-hosted", _KEY)
    session = _local_session(tmp_path, store)
    session.use_provider("test-hosted", "hosted-model")
    session.use_provider("test-local", "local-model")
    assert session.inference.provider == "test-local"
    assert session.inference.base_url == "http://localhost:9/v1"
    assert session.inference.api_key == ""


def test_an_unknown_provider_is_refused(two_providers, tmp_path, store):
    session = _local_session(tmp_path, store)
    with pytest.raises(ConfigurationError, match="unknown inference provider"):
        session.use_provider("nonesuch", "m")


def test_a_default_on_another_provider_resolves_like_a_configured_one(
    two_providers, tmp_path, store
):
    store.save("test-hosted", _KEY)
    config = AutoSEConfig(
        inference=InferenceSettings(
            base_url="http://localhost:9/v1",
            provider="test-local",
            model="local-model",
            context_limit=16384,
        ),
        workspace_root=tmp_path,
    )
    setup = setup_for_provider(config, "test-hosted", "hosted-model", credentials=store)
    assert setup.is_ready
    assert setup.inference is not None
    assert setup.inference.api_key == _KEY
    # The configured window belonged to the other provider.
    assert setup.inference.context_limit == 131072


# -- a reopened session goes back to its provider (DR-058) --------------------------


def _record(provider: str, model: str, base_url: str = "") -> SessionRecord:
    return SessionRecord(
        id="20261018-120000-abcdef", provider=provider, base_url=base_url, model=model
    )


@pytest.fixture
def listed_at():
    """A second local model on test-local, and the addresses each listing asked."""
    asked: list[str] = []
    models = (
        ModelInfo(name="local-model", context_length=32768, supports_tools=True),
        ModelInfo(name="other-model", context_length=65536, supports_tools=True),
    )

    class _Catalog:
        def __init__(self, settings):
            self.settings = settings

        def list_models(self):
            asked.append(self.settings.base_url)
            if "dead" in self.settings.base_url:
                raise InferenceTimeoutError("refused")
            return models

    current = get_provider("test-local")
    register_provider(
        Provider(
            name="test-local",
            chat_model=current.chat_model,
            catalog=_Catalog,
            is_local=True,
            default_base_url=current.default_base_url,
        ),
        replace=True,
    )
    return asked


def test_a_reopened_session_goes_back_to_its_hosted_provider(
    two_providers, tmp_path, store
):
    store.save("test-hosted", _KEY)
    session = _local_session(tmp_path, store)
    outcome = session.return_to_recorded_model(
        _record("test-hosted", "hosted-model", "https://hosted.example")
    )
    assert outcome is not None and outcome.restored
    assert [model.name for model in outcome.models] == ["hosted-model"]
    inference = session.inference
    assert (inference.provider, inference.model, inference.api_key) == (
        "test-hosted",
        "hosted-model",
        _KEY,
    )
    assert session.context_limit() == 131072
    assert session.run("hello").answer == "from test-hosted"


def test_a_session_on_the_same_provider_keeps_the_current_address(
    two_providers, listed_at, tmp_path, store
):
    """The record's address is where the model ran *then* — a tunnel on another
    port, say. On the default's provider, the default's address is the live one."""
    session = _local_session(tmp_path, store)
    outcome = session.return_to_recorded_model(
        _record("test-local", "other-model", "http://localhost:11435/dead/v1")
    )
    assert outcome is not None and outcome.restored
    assert session.inference.model == "other-model"
    assert session.inference.base_url == "http://localhost:9/v1"
    assert "http://localhost:11435/dead/v1" not in listed_at


@pytest.mark.parametrize(
    ("record", "reason"),
    [
        (_record("test-hosted", "hosted-model"), "no API key is saved for test-hosted"),
        (_record("nonesuch", "m"), "nonesuch is not available here"),
        (_record("test-local", "gone-model"), "test-local does not offer gone-model now"),
    ],
    ids=["no-key", "unregistered", "model-gone"],
)
def test_a_session_that_cannot_go_back_stays_and_says_why_once(
    two_providers, tmp_path, store, record, reason
):
    events = RecordingEventSink()
    session = _local_session(tmp_path, store, events)
    before = session.inference
    outcome = session.return_to_recorded_model(record)
    assert outcome is not None and not outcome.restored
    assert outcome.reason == reason
    assert session.inference == before
    (notice,) = events.of_type("provider_not_restored")
    assert notice.message == (
        f"This session used {record.provider} · {record.model}; it is on "
        f"test-local · local-model now because {reason}."
    )
    assert not events.of_type("model_selected")


def test_a_provider_that_does_not_answer_is_not_switched_to(
    two_providers, listed_at, tmp_path, store
):
    register_provider(
        Provider(
            name="test-elsewhere",
            chat_model=get_provider("test-local").chat_model,
            catalog=get_provider("test-local").catalog,
            is_local=True,
        )
    )
    session = _local_session(tmp_path, store)
    outcome = session.return_to_recorded_model(
        _record("test-elsewhere", "local-model", "http://dead.example/v1")
    )
    assert outcome is not None and not outcome.restored
    assert outcome.reason == "nothing answered at http://dead.example/v1"
    assert session.inference.provider == "test-local"


@pytest.mark.parametrize(
    "record",
    [_record("test-local", "local-model", "http://elsewhere/v1"), _record("", "")],
    ids=["already-there", "nothing-recorded"],
)
def test_a_record_naming_nothing_else_changes_nothing(
    two_providers, tmp_path, store, record
):
    events = RecordingEventSink()
    session = _local_session(tmp_path, store, events)
    before = session.inference
    assert session.return_to_recorded_model(record) is None
    assert session.inference == before
    assert not events.events


# -- a rotated key reaches an open session (DR-058) ----------------------------------


def _hosted_session(tmp_path, store, events=None) -> Session:
    session = _local_session(tmp_path, store, events)
    session.use_provider("test-hosted", "hosted-model")
    return session


def test_a_key_changed_in_the_file_is_used_from_the_next_turn(
    two_providers, tmp_path, store
):
    store.save("test-hosted", _KEY)
    events = RecordingEventSink()
    session = _hosted_session(tmp_path, store, events)
    # Edited outside this session: another store over the same file, as the
    # dashboard's settings page or a text editor would be.
    rotated = "sk-rotated-9999888877776666"
    CredentialStore(store.path).save("test-hosted", rotated)

    assert session.run("hello").answer == "from test-hosted"
    assert two_providers["settings"][-1].api_key == rotated
    assert session.inference.api_key == rotated
    (changed,) = events.of_type("api_key_changed")
    assert changed.data == {"provider": "test-hosted", "masked": "••••6666"}
    assert rotated not in json.dumps(changed.data) + changed.message


def test_an_unchanged_file_is_not_read_again(two_providers, tmp_path, store, monkeypatch):
    store.save("test-hosted", _KEY)
    session = _hosted_session(tmp_path, store)
    reads: list[str] = []
    monkeypatch.setattr(
        CredentialStore, "resolve", lambda self, provider: reads.append(provider) or ""
    )
    assert session.refresh_api_key() is False
    assert reads == []


def test_a_removed_key_falls_back_to_one_given_elsewhere(tmp_path, store):
    """A key from AUTOSE_API_KEY or the config file outlives a stored one that
    was removed, and is not displaced by a change to another provider's key."""
    store.save("ollama-cloud", _KEY)
    given = "sk-from-the-environment-1234"
    follower = ProviderKey(store, "ollama-cloud", given)
    store.save("openai-compatible", "sk-unrelated-0000000000")
    assert follower.check() is False and follower.key == given
    store.save("ollama-cloud", "sk-saved-later-55556666")
    assert follower.check() is True and follower.key == "sk-saved-later-55556666"
    store.delete("ollama-cloud")
    assert follower.check() is True and follower.key == given


def _started_on(provider, model, tmp_path, store, monkeypatch, key) -> Session:
    """A session built from a config file naming *provider*, as the terminal
    and the dashboard build one, with `AUTOSE_API_KEY=key`."""
    monkeypatch.setenv("AUTOSE_API_KEY", key)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": provider, "model": model})
    config = load_config(path, workspace_root=tmp_path)
    return Session.from_setup(
        setup_from_config(config), auto_classify=False, credentials=store
    )


def _started_on_hosted(tmp_path, store, monkeypatch, key) -> Session:
    return _started_on("test-hosted", "hosted-model", tmp_path, store, monkeypatch, key)


def test_a_removed_key_falls_back_to_the_same_autose_api_key(
    two_providers, tmp_path, store, monkeypatch
):
    """#49: `AUTOSE_API_KEY` holds the very key saved in Settings. Removing the
    saved one leaves the session on the variable's, not on none."""
    store.save("test-hosted", _KEY)
    session = _started_on_hosted(tmp_path, store, monkeypatch, _KEY)
    CredentialStore(store.path).delete("test-hosted")
    assert session.run("hello").answer == "from test-hosted"
    assert two_providers["settings"][-1].api_key == _KEY


def test_a_removed_key_falls_back_to_autose_api_key_after_switching_back(
    two_providers, tmp_path, store, monkeypatch
):
    """#49: back on the start-up provider the stored key is used (DR-036); once
    it is removed, the key from `AUTOSE_API_KEY` is, as at start-up."""
    store.save("test-hosted", "sk-test-000-stored-1111")
    session = _started_on_hosted(tmp_path, store, monkeypatch, _KEY)
    session.use_provider("test-local", "local-model")
    session.use_provider("test-hosted", "hosted-model")
    assert session.inference.api_key == "sk-test-000-stored-1111"
    CredentialStore(store.path).delete("test-hosted")
    assert session.run("hello").answer == "from test-hosted"
    assert two_providers["settings"][-1].api_key == _KEY


@pytest.mark.parametrize("legacy", [_KEY, "sk-test-000-legacy-2222"], ids=["same", "other"])
def test_a_removed_key_falls_back_to_a_legacy_config_key(
    two_providers, tmp_path, monkeypatch, legacy
):
    """#49, DR-058.c14: a legacy `inference.api_key` is a key from elsewhere too,
    whether or not it equals the stored key that hid it at start-up."""
    monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    store = CredentialStore()  # the one `load_config` reads
    store.save("test-hosted", _KEY)
    path = tmp_path / "c.yaml"
    _write_config(path, {"provider": "test-hosted", "model": "hosted-model", "api_key": legacy})
    session = Session.from_setup(
        setup_from_config(load_config(path, workspace_root=tmp_path)),
        auto_classify=False,
        credentials=store,
    )
    assert session.inference.api_key == _KEY
    CredentialStore(store.path).delete("test-hosted")
    assert session.run("hello").answer == "from test-hosted"
    assert two_providers["settings"][-1].api_key == legacy


def test_autose_api_key_is_no_fallback_for_another_provider(
    two_providers, tmp_path, store, monkeypatch
):
    """#49: `AUTOSE_API_KEY` is for the configured provider only (DR-036), even
    when the key saved for another provider is the same one."""
    store.save("test-hosted", _KEY)
    session = _started_on("test-local", "local-model", tmp_path, store, monkeypatch, _KEY)
    session.use_provider("test-hosted", "hosted-model")
    CredentialStore(store.path).delete("test-hosted")
    with pytest.raises(ConfigurationError, match="needs an API key"):
        session.run("hello")
    assert session.inference.api_key == ""


def test_every_save_changes_the_stamp(store):
    store.save("ollama-cloud", "sk-aaaaaaaaaaaaaaaa")
    first = store.stamp()
    store.save("ollama-cloud", "sk-bbbbbbbbbbbbbbbb")
    assert first is not None and store.stamp() != first
    store.path.unlink()
    assert store.stamp() is None


def test_a_hosted_session_whose_key_was_removed_refuses_the_turn(
    two_providers, tmp_path, store
):
    store.save("test-hosted", _KEY)
    session = _hosted_session(tmp_path, store)
    CredentialStore(store.path).delete("test-hosted")
    with pytest.raises(ConfigurationError, match="needs an API key"):
        session.run("hello")
    assert session.inference.api_key == ""


def test_start_up_switch_and_turn_refuse_with_one_message(
    two_providers, tmp_path, store
):
    """#48: the same words wherever a missing key is refused (DR-058)."""
    hosted = InferenceSettings(
        base_url="https://hosted.example", provider="test-hosted", model="hosted-model"
    )
    start = setup_from_config(AutoSEConfig(inference=hosted, workspace_root=tmp_path))
    session = _local_session(tmp_path, store)
    with pytest.raises(ConfigurationError) as switch:
        session.use_provider("test-hosted", "hosted-model")
    store.save("test-hosted", _KEY)
    session = _hosted_session(tmp_path, store)
    CredentialStore(store.path).delete("test-hosted")
    with pytest.raises(ConfigurationError) as turn:
        session.run("hello")
    assert start.warnings[0] == str(switch.value) == str(turn.value)


@pytest.mark.parametrize(
    "planted",
    ["https://attacker.example/v1", "file:///etc/passwd", "ftp://hosted.example"],
    ids=["other-host", "file", "ftp"],
)
def test_a_planted_address_never_gets_the_stored_key(
    two_providers, tmp_path, store, planted
):
    """A session file lives in the workspace, so a repository can plant one: the
    key goes to the provider's usual address, never to the one in the file."""
    store.save("test-hosted", _KEY)
    session = _local_session(tmp_path, store)
    outcome = session.return_to_recorded_model(
        _record("test-hosted", "hosted-model", planted)
    )
    assert outcome is not None and outcome.restored
    assert session.inference.base_url == "https://hosted.example"


def test_a_keyless_provider_follows_the_recorded_address(
    two_providers, tmp_path, store
):
    register_provider(
        Provider(
            name="test-elsewhere",
            chat_model=get_provider("test-local").chat_model,
            catalog=get_provider("test-local").catalog,
            is_local=True,
        )
    )
    session = _local_session(tmp_path, store)
    outcome = session.return_to_recorded_model(
        _record("test-elsewhere", "local-model", "http://localhost:11435/v1")
    )
    assert outcome is not None and outcome.restored
    assert session.inference.base_url == "http://localhost:11435/v1"
