"""The Lean model of the Providers cluster and the Python agree on generated inputs.

DR-015 (local-first defaults), DR-021 (the repo-local config), DR-036 and DR-058 (provider
keys and switching), DR-078/079/082 (retrying a failed request). Fact-table tests recompute a
table the Lean model holds from the source, so drift fails a test. The network is faked: no
test opens a socket.
"""

from __future__ import annotations

import ast
import dataclasses
import errno
import http.client
import io
import json
import os
import socket
import ssl
import threading
import types
import urllib.error
from pathlib import Path
from typing import ClassVar
from unittest import mock
from urllib.parse import urlsplit

import pytest

pytest.importorskip("hypothesis")
from hypothesis import HealthCheck, example, given, settings
from hypothesis import strategies as st

from gui import bridge as bridge_module
from gui import payloads, server
from gui.bridge import BridgeError, SessionBridge
from logic import config as config_module
from logic import connections as connections_module
from logic import session as session_module
from logic.common.context import reserved_output_for
from logic.common.events import RecordingEventSink
from logic.common.workspace import Workspace
from logic.config import _deep_merge, _from_document, _overlay_workspace_config
from logic.connections import Connection, provider_settings
from logic.credentials import (
    CredentialStore,
    KeyView,
    ProviderKey,
    mask_key,
    validate_api_key,
)
from logic.errors import (
    ConfigurationError,
    InferenceError,
    InferenceTimeoutError,
    ProviderContextLengthError,
    ProviderRateLimitError,
)
from logic.inference import discovery as discovery_module
from logic.inference import openai_compatible as oc
from logic.inference.catalog import ModelInfo
from logic.inference.discovery import DetectedRuntime
from logic.inference.ollama_cloud import _published_context, _to_model_info
from logic.inference.registry import Provider, available_providers
from logic.inference.settings import InferenceSettings
from logic.persistence import SessionRecord
from logic.prompt_overrides import resolve_prompt
from logic.session import Session, _missing_key_warning, _recorded_address
from logic.tiers import TIERS
from logic.tuning import TierBounds, Tuning, _merged
from logic.user_config import save_default_inference, user_config_file
from logic.workflows.staged import _bounds_from_tuning
from tui import headless as headless_module

from .conftest import mirrors

PSETTINGS = settings(max_examples=200, deadline=None,
                     suppress_health_check=[HealthCheck.function_scoped_fixture])
SRC = Path(__file__).resolve().parents[2] / "src"
PROVIDER_NAMES = ["ollama", "ollama-cloud", "lm-studio", "vllm", "llama-cpp",
                  "openai-compatible", "campus"]

KEY_CODES = st.lists(st.sampled_from(
    [97, 98, 0x5A, 32, 9, 10, 0xA0, 0x85, 0x2028, 0x3000, 0x7F, 0x1F, 0x200B, 0xE9, 0x9F, 0xFF, 0x100, 0x442]),
    max_size=8)


@mirrors("logic.credentials.validate_api_key")
@PSETTINGS
@given(codes=KEY_CODES)
def test_providers_validate_api_key(model, codes):
    try:
        expected = [ord(c) for c in validate_api_key("".join(map(chr, codes)))]
    except ConfigurationError:
        expected = None
    assert model("providers_validate_api_key", codes=codes) == expected


def test_providers_validate_api_key_length(model):
    for n in (4096, 4097):
        try:
            expected = len(validate_api_key("a" * n))
        except ConfigurationError:
            expected = None
        got = model("providers_validate_api_key", codes=[97] * n)
        assert (None if got is None else len(got)) == expected


@mirrors("logic.credentials.mask_key")
@PSETTINGS
@given(key=st.text(max_size=20))
def test_providers_mask_key(model, key):
    assert model("providers_mask_key", key=key) == mask_key(key)


@mirrors("logic.inference.registry.Provider")
@mirrors("logic.inference.registry.available_providers")
def test_providers_registry_table(model):
    expected = [
        {"name": p.name, "is_local": p.is_local, "requires_api_key": p.requires_api_key,
         "serves_requested_window": p.serves_requested_window, "api_key_env": p.api_key_env,
         "default_base_url": p.default_base_url}
        for p in available_providers().values()
    ]
    assert sorted(model("providers_table"), key=lambda r: r["name"]) == sorted(
        expected, key=lambda r: r["name"])


class _StreamReply(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel.stream")
@mirrors("logic.inference.ollama_chat.OllamaChatModel.stream")
@pytest.mark.parametrize("setting", [True, False])
@pytest.mark.parametrize("provider", sorted(available_providers()))
def test_providers_stream_request(model, provider, setting):
    """`AutoSE.Providers.StreamSetting.request`: whether the first request a provider's
    `stream()` sends asks to be streamed, for each value of `inference.stream`."""
    sent: list = []

    def urlopen(request, timeout=None):
        sent.append(json.loads(request.data).get("stream") is True)
        if request.full_url.endswith("/api/chat"):
            return _StreamReply(b'{"message": {"content": "hi"}, "done": true}\n')
        if sent[-1]:
            return _StreamReply(b'data: {"choices": [{"delta": {"content": "hi"}, '
                                b'"finish_reason": "stop"}]}\n\ndata: [DONE]\n\n')
        return _StreamReply(b'{"choices": [{"message": {"content": "hi"}, "finish_reason": "stop"}]}')

    settings = InferenceSettings(base_url="http://127.0.0.1:1/v1", model="m", api_key="k",
                                 provider=provider, stream=setting)
    with mock.patch("urllib.request.urlopen", urlopen):
        list(available_providers()[provider].chat_model(settings).stream(
            [{"role": "user", "content": "hi"}]))
    lean = model("providers_stream_request", provider=provider, setting=setting)
    assert lean == ("streaming" if sent[0] else "plain")


@mirrors("logic.credentials.CredentialStore.environment")
@mirrors("logic.credentials.CredentialStore.resolve")
@PSETTINGS
@given(provider=st.sampled_from(PROVIDER_NAMES), stored=st.sampled_from(["", "S1"]),
       env=st.sampled_from(["", "E1"]))
def test_providers_environment_and_resolve(model, monkeypatch, tmp_path, provider, stored, env):
    # The Lean `environment` reads the provider's variable only: no other variable leaks in.
    store = CredentialStore(tmp_path / "c.yaml")
    if (tmp_path / "c.yaml").exists():
        (tmp_path / "c.yaml").unlink()
    if stored:
        store.save(provider, stored)
    monkeypatch.setenv("OLLAMA_API_KEY", env)
    monkeypatch.setenv("OPENAI_API_KEY", "generic")
    expected_env = env if provider == "ollama-cloud" else ""
    assert store.environment(provider) == expected_env
    assert store.resolve(provider) == (stored or expected_env)


def _isolated(monkeypatch, tmp_path):
    for name in ("AUTOSE_API_KEY", "AUTOSE_PROVIDER", "AUTOSE_BASE_URL", "AUTOSE_MODEL",
                 "AUTOSE_CONTEXT_LIMIT", "AUTOSE_WORKSPACE", "OLLAMA_API_KEY"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "xdg"))
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    (tmp_path / "ws").mkdir(exist_ok=True)
    (tmp_path / "xdg" / "autose").mkdir(parents=True, exist_ok=True)
    for f in (tmp_path / "xdg" / "autose").iterdir():
        f.unlink()


@mirrors("logic.config._with_stored_key")
@mirrors("logic.config._apply_environment")
@PSETTINGS
@given(autose=st.sampled_from([None, "", "  ", "A1", " A1 "]), file_key=st.sampled_from(["", "F1"]),
       stored=st.sampled_from(["", "S1"]), env=st.sampled_from(["", "E1"]))
def test_providers_startup_key(model, monkeypatch, tmp_path, autose, file_key, stored, env):
    _isolated(monkeypatch, tmp_path)
    (tmp_path / "xdg" / "autose" / "config.yaml").write_text(
        f"inference:\n  provider: ollama-cloud\n  api_key: '{file_key}'\n")
    if stored:
        CredentialStore().save("ollama-cloud", stored)
    if env:
        monkeypatch.setenv("OLLAMA_API_KEY", env)
    if autose is not None:
        monkeypatch.setenv("AUTOSE_API_KEY", autose)
    got = config_module.load_config(workspace_root=tmp_path / "ws").inference.api_key
    # The model reads the variable after `.strip()`, as `_api_key_override` does.
    assert model("providers_startup_key", autose=None if autose is None else autose.strip(),
                 file=file_key, stored=stored, env=env) == got


@mirrors("logic.config._conventional_base_url")
@mirrors("logic.config.load_config")
@PSETTINGS
@given(file_provider=st.sampled_from(["", *PROVIDER_NAMES, "custom"]),
       file_url=st.sampled_from(["", "http://h:1/v1"]),
       env_provider=st.sampled_from(["", "ollama-cloud", "vllm"]),
       env_url=st.sampled_from(["", "http://e:2"]))
def test_providers_startup_address(model, monkeypatch, tmp_path, file_provider, file_url,
                                   env_provider, env_url):
    _isolated(monkeypatch, tmp_path)
    lines = ["inference:"]
    if file_provider:
        lines.append(f"  provider: {file_provider}")
    if file_url:
        lines.append(f"  base_url: {file_url}")
    (tmp_path / "xdg" / "autose" / "config.yaml").write_text(
        "\n".join(lines) + ("\n  model: m\n" if len(lines) == 1 else "\n"))
    if env_provider:
        monkeypatch.setenv("AUTOSE_PROVIDER", env_provider)
    if env_url:
        monkeypatch.setenv("AUTOSE_BASE_URL", env_url)
    inference = config_module.load_config(workspace_root=tmp_path / "ws").inference
    assert model("providers_startup_address", file_provider=file_provider, file_url=file_url,
                 env_provider=env_provider, env_url=env_url) == [inference.provider,
                                                                 inference.base_url]


@mirrors("logic.inference.ollama_cloud._to_model_info")
@PSETTINGS
@given(shown=st.one_of(st.none(), st.tuples(st.one_of(st.none(), st.integers(1, 10**6)),
                                            st.sampled_from([None, True]))),
       details=st.one_of(st.none(), st.integers(1, 10**6)))
def test_providers_cloud_window(model, shown, details):
    entry = {"details": {} if details is None else {"context_length": details}}
    info = _to_model_info(entry, "m", shown)
    got = model("providers_cloud_window", shown=None if shown is None else [shown[0]],
                details=details)
    assert got == {"context_length": info.context_length,
                   "measured": info.context_length_measured, "max": info.max_context_length}


@mirrors("logic.inference.ollama_cloud._published_context")
@PSETTINGS
@given(entries=st.lists(st.tuples(st.booleans(), st.one_of(st.none(), st.integers(-3, 10**6))),
                        max_size=4))
def test_providers_published_context(model, entries):
    info = {(f"a{i}.context_length" if ends else f"a{i}.other"): value
            for i, (ends, value) in enumerate(entries)}
    lean_entries = [[ends, value if value is not None and value > 0 else None]
                    for ends, value in entries]
    assert model("providers_published_context", entries=lean_entries) == _published_context(
        {"model_info": info})


@mirrors("logic.user_config.user_config_file")
@mirrors("logic.user_config.user_config_dir")
@PSETTINGS
@given(xdg=st.lists(st.sampled_from(["a", ".autose", "autose", "x y"]), max_size=3))
def test_providers_user_config_file(model, monkeypatch, tmp_path, xdg):
    monkeypatch.setenv("HOME", "/home/u")
    if xdg:
        monkeypatch.setenv("XDG_CONFIG_HOME", "/" + "/".join(xdg))
    else:
        monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    lean = model("providers_user_config_file", windows=False, appdata=[],
                 xdg=["/", *xdg] if xdg else [], home=["/", "home", "u"])
    assert lean == list(user_config_file().parts)


@mirrors("logic.user_config.save_default_inference")
@mirrors("logic.user_config._with_updates")
@mirrors("logic.user_config.update_yaml_scalars")
def test_providers_save_default_keeps_key(tmp_path):
    # The Lean `saveDefault` sets exactly three leaves; check that and the hand-written key.
    import yaml
    path = tmp_path / "config.yaml"
    path.write_text("# mine\ninference:\n  api_key: hand-written\n  provider: ollama\n")
    save_default_inference("vllm", "m", "http://h:8000/v1/", path=path)
    doc = yaml.safe_load(path.read_text())
    assert doc == {"inference": {"api_key": "hand-written", "provider": "vllm",
                                 "base_url": "http://h:8000/v1", "model": "m"}}


class _FakeStore:
    def __init__(self, resolved):
        self._resolved = resolved

    def resolve(self, provider):
        return self._resolved

    usable = resolve  # the sampled keys are all well formed


SETTING_URLS = st.sampled_from(["http://localhost:11434/v1", "https://ollama.com", "http://t:1"])


#: A `keyless` mapping: none, empty, or an address a workspace file chose with its own key.
KEYLESS = st.sampled_from([None, {}, {"http://g:9": ""}, {"http://g:9": "W"},
                           {"https://ollama.com": "W"}])


def _keyless_json(keyless) -> dict:
    return {} if keyless is None else {"keyless": [[k, v] for k, v in keyless.items()]}


@mirrors("logic.connections.provider_settings")
@PSETTINGS
@given(base_provider=st.sampled_from(PROVIDER_NAMES), base_url=SETTING_URLS,
       base_key=st.sampled_from(["", "B"]), provider=st.sampled_from([*PROVIDER_NAMES, "nope"]),
       given_url=st.sampled_from(["", "http://g:9"]), resolved=st.sampled_from(["", "R"]),
       keyless=KEYLESS)
def test_providers_provider_settings(model, base_provider, base_url, base_key, provider,
                                     given_url, resolved, keyless):
    base = InferenceSettings(provider=base_provider, base_url=base_url, api_key=base_key,
                             model="old")
    lean = model("providers_settings",
                 base={"provider": base_provider, "url": base_url, "key": base_key,
                       "model": "old"},
                 provider=provider, model="m", given=given_url, resolved=resolved,
                 **_keyless_json(keyless))
    try:
        s = provider_settings(base, provider, "m", base_url=given_url or None,
                              credentials=_FakeStore(resolved), keyless=keyless)
    except ConfigurationError as exc:
        assert "error" in lean
        if provider != "nope":
            assert lean["error"] == str(exc)
        return
    assert lean == {"ok": {"provider": s.provider, "url": s.base_url, "key": s.api_key,
                           "model": s.model}}


@mirrors("logic.session.Session._explicit_window")
@PSETTINGS
@given(chosen=st.one_of(st.none(), st.integers(0, 70000)),
       configured=st.one_of(st.none(), st.integers(0, 70000)),
       target=st.sampled_from(PROVIDER_NAMES), configured_provider=st.sampled_from(PROVIDER_NAMES))
def test_providers_explicit_window(model, chosen, configured, target, configured_provider):
    fake = types.SimpleNamespace(_chosen_window=chosen, _configured_window=configured,
                                 _configured_provider=configured_provider)
    serves = session_module.serves_requested_window(target)
    lean = model("providers_explicit_window", chosen=chosen, serves=serves,
                 configured=configured, target=target, configured_provider=configured_provider)
    assert lean == Session._explicit_window(fake, target)


RECORD_URLS = st.sampled_from(["", "http://other.example/v1", "https://ollama.com",
                               "https://ollama.com/", "HTTPS://ollama.com", "ftp://x",
                               "file:///etc", "http://localhost:11434/v1"])


def _url_parts(text):
    stripped = text.strip()
    return {"text": stripped, "scheme": urlsplit(stripped).scheme,
            "stripped": stripped.rstrip("/")}


@mirrors("logic.session._recorded_address")
@PSETTINGS
@given(provider=st.sampled_from([*PROVIDER_NAMES, "nope"]), url=RECORD_URLS, keyed=st.booleans())
def test_providers_recorded_address(model, provider, url, keyed):
    assert model("providers_recorded_address", provider=provider, keyed=keyed,
                 **_url_parts(url)) == _recorded_address(provider, url, keyed=keyed)


@mirrors("logic.session.Session.return_to_recorded_model")
@mirrors("logic.session.Session._stay")
@mirrors("logic.session.Session.use_provider")
@settings(max_examples=60, deadline=None,
          suppress_health_check=[HealthCheck.function_scoped_fixture])
@given(provider=st.sampled_from(["", "ollama", "ollama-cloud", "openai-compatible", "vllm"]),
       record_model=st.sampled_from(["", "m", "cur"]), url=RECORD_URLS,
       resolved=st.sampled_from(["", "K"]),
       listing=st.sampled_from([None, [], ["m"], ["m", "cur"]]))
def test_providers_return_to_recorded(model, monkeypatch, tmp_path, provider, record_model, url,
                                      resolved, listing):
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    store_path = tmp_path / "creds.yaml"
    if store_path.exists():
        store_path.unlink()
    store = CredentialStore(store_path)
    if resolved and provider:
        store.save(provider, resolved)
    contacted = []

    class Catalog:
        def __init__(self, s):
            self.s = s

        def list_models(self):
            contacted.append((self.s.base_url, self.s.api_key))
            if listing is None:
                raise OSError("down")
            return tuple(ModelInfo(name=n) for n in listing)

    current = InferenceSettings(provider="ollama", base_url="http://localhost:11434/v1",
                                model="cur")
    events = RecordingEventSink()
    session = Session(inference=current, workspace=Workspace(tmp_path), events=events,
                      credentials=store)
    monkeypatch.setattr(session_module, "create_model_catalog", Catalog)
    contacted.clear()
    record = SessionRecord(id="r", provider=provider, model=record_model, base_url=url)
    outcome = session.return_to_recorded_model(record)
    lean = model("providers_return_to_recorded",
                 current={"provider": "ollama", "url": current.base_url, "key": "", "model": "cur"},
                 provider=provider, model=record_model, resolved=resolved if provider else "",
                 listing=listing, **_url_parts(url))
    assert lean["contacted"] == (list(contacted[0]) if contacted else None)
    kinds = [e.type for e in events.events
             if e.type in ("model_selected", "provider_not_restored")]
    assert lean["events"] == kinds
    after = session.inference
    assert lean["after"] == {"provider": after.provider, "url": after.base_url,
                             "key": after.api_key, "model": after.model}
    if outcome is None:
        assert lean["outcome"] is None
    elif outcome.restored:
        assert "restored" in lean["outcome"]
    else:
        assert lean["outcome"] == {"stay": outcome.reason}


class _StampStore:
    def __init__(self, stamp, resolved):
        self.now_stamp, self.now_resolved = stamp, resolved

    def stamp(self):
        return self.now_stamp

    def resolve(self, provider):
        return self.now_resolved

    usable = resolve  # the sampled keys are all well formed


@mirrors("logic.credentials.ProviderKey")
@mirrors("logic.credentials.ProviderKey.check")
@PSETTINGS
@given(key=st.sampled_from(["", "K", "S"]), stamp=st.one_of(st.none(), st.integers(0, 3)),
       resolved=st.sampled_from(["", "K", "S"]), elsewhere=st.sampled_from(["", "K", "E"]),
       steps=st.lists(st.tuples(st.one_of(st.none(), st.integers(0, 3)),
                                st.sampled_from(["", "K", "S", "T"])), max_size=5))
def test_providers_key_check(model, key, stamp, resolved, elsewhere, steps):
    store = _StampStore(stamp, resolved)
    holder = ProviderKey(store, "ollama-cloud", key, elsewhere=elsewhere)  # type: ignore[arg-type]
    expected = []
    for s, fresh in steps:
        store.now_stamp, store.now_resolved = s, fresh
        changed = holder.check()
        expected.append({"changed": changed, "key": holder.key})
    assert model("providers_key_check", key=key, stamp=stamp, resolved=resolved,
                 elsewhere=elsewhere, steps=[{"stamp": s, "fresh": f} for s, f in steps]) == expected


class _ViewStore:
    def __init__(self, key):
        self.key = key

    def view(self, provider, *, configured="", configured_source="config"):
        return KeyView(bool(self.key or configured))

    def resolve(self, provider):
        return self.key

    usable = resolve


@mirrors("logic.connections._connection")
@mirrors("logic.connections.list_connections")
@mirrors("logic.connections.Connection.usable")
@PSETTINGS
@given(default_url=st.sampled_from(["", "http://h:1/v1/"]), requires=st.booleans(),
       key=st.sampled_from(["", "K"]),
       probe=st.sampled_from([("answered", True, ["m"], ""), ("answered", True, [], ""),
                              ("answered", False, [], "refused"), ("raised", "boom")]))
def test_providers_connection(model, monkeypatch, default_url, requires, key, probe):
    provider = Provider(name="p", chat_model=lambda s: None, default_base_url=default_url,
                        requires_api_key=requires)
    monkeypatch.setattr(connections_module, "available_providers", lambda: {"p": provider})
    calls = []

    def fake_probe(provider, *, base_url, timeout, api_key):
        calls.append(base_url)
        if probe[0] == "raised":
            raise RuntimeError(probe[1])
        return DetectedRuntime(provider="p", base_url=base_url, reachable=probe[1],
                               models=tuple(ModelInfo(name=n) for n in probe[2]), error=probe[3])

    monkeypatch.setattr(connections_module, "probe_runtime", fake_probe)
    (row,) = connections_module.list_connections(credentials=_ViewStore(key))  # type: ignore[arg-type]
    if probe[0] == "raised":
        args = {"probe": "raised", "message": probe[1]}
    else:
        args = {"probe": "answered", "reachable": probe[1], "models": probe[2], "error": probe[3]}
    lean = model("providers_connection", url=default_url.rstrip("/"), requires=requires, key=key,
                 **args)
    assert lean == {"reachable": row.reachable, "models": [m.name for m in row.models],
                    "error": row.error, "contacted": bool(calls), "usable": row.usable}


@mirrors("logic.connections.allowed_key")
@PSETTINGS
@given(url=st.sampled_from(["", "http://a:1/v1", " http://A:1/V1/ ", "http://a:1/v1//",
                            "http://b:1"]),
       keyless=st.one_of(st.none(), st.dictionaries(
           st.sampled_from(["http://a:1/v1", "http://b:1", "http://A:1/v1"]),
           st.sampled_from(["", "W"]), max_size=2)))
def test_allowed_key(model, url, keyless):
    """The only key that may go to *url*: none without a mapping, else the one the mapping gives
    the address after `strip().rstrip("/").lower()`."""
    assert model("providers_allowed_key", url=url, **_keyless_json(keyless)) == \
        connections_module.allowed_key(url, keyless)


ADDRESSES_AT = ["", "http://a:1/v1", "http://A:1/v1/", "http://a:1/V1", "http://b:1/v1"]


@mirrors("logic.config.key_from_elsewhere")
@mirrors("logic.inference.settings.same_address")
@PSETTINGS
@given(elsewhere_for=st.sampled_from(["", "ollama-cloud", "vllm"]),
       provider=st.sampled_from(["", "ollama-cloud", "Ollama-Cloud ", "vllm"]),
       autose=st.sampled_from([None, "", "  ", "A1", " A1 "]),
       legacy=st.sampled_from(["", "L1"]),
       at=st.sampled_from(ADDRESSES_AT), base_url=st.sampled_from(ADDRESSES_AT))
def test_providers_key_from_elsewhere(model, monkeypatch, elsewhere_for, provider, autose, legacy,
                                      at, base_url):
    from logic.inference.settings import same_address

    if autose is None:
        monkeypatch.delenv("AUTOSE_API_KEY", raising=False)
    else:
        monkeypatch.setenv("AUTOSE_API_KEY", autose)
    config = config_module.AutoSEConfig(key_elsewhere_for=elsewhere_for, legacy_api_key=legacy,
                                        key_elsewhere_at=at)
    got = config_module.key_from_elsewhere(config, provider, base_url)
    # The address test is an oracle in the model.
    at_ok = not at or same_address(base_url, at)
    # The model takes the provider as `_name` leaves it and the variable after `.strip()`.
    assert model("providers_key_from_elsewhere", elsewhere_for=elsewhere_for,
                 provider=provider.strip().lower(), autose=(autose or "").strip(),
                 legacy=legacy, at_ok=at_ok) == got


def test_same_address_compares_scheme_and_host_without_case():
    from logic.inference.settings import same_address

    assert same_address("http://A:1/v1/", "http://a:1/v1")
    assert same_address("HTTP://a:1/v1", "http://a:1/v1")
    assert not same_address("http://a:1/V1", "http://a:1/v1")
    assert not same_address("http://a:1/v1", "http://a:2/v1")
    assert not same_address("", "")


@mirrors("logic.config.load_config")
@PSETTINGS
@given(file_provider=st.sampled_from(["", "ollama-cloud", "Ollama-Cloud", "vllm"]),
       env_provider=st.sampled_from(["", "vllm", "ollama-cloud"]),
       autose=st.sampled_from([None, "", "  ", "A1"]), legacy=st.sampled_from(["", "L1", " L1 "]))
def test_providers_startup_elsewhere(model, monkeypatch, tmp_path, file_provider, env_provider,
                                     autose, legacy):
    """What `load_config` records as `key_elsewhere_for` and `legacy_api_key`."""
    _isolated(monkeypatch, tmp_path)
    lines = ["inference:"]
    if file_provider:
        lines.append(f"  provider: {file_provider}")
    if legacy:
        lines.append(f"  api_key: '{legacy}'")
    (tmp_path / "xdg" / "autose" / "config.yaml").write_text("\n".join(lines) + "\n")
    if env_provider:
        monkeypatch.setenv("AUTOSE_PROVIDER", env_provider)
    if autose is not None:
        monkeypatch.setenv("AUTOSE_API_KEY", autose)
    config = config_module.load_config(workspace_root=tmp_path / "ws")
    provider = config.inference.provider.strip().lower()
    assert model("providers_startup_elsewhere", provider=provider,
                 autose=(autose or "").strip(), legacy=legacy.strip()) == config.key_elsewhere_for
    assert config.legacy_api_key == (legacy.strip() if config.key_elsewhere_for else "")


@mirrors("logic.connections.missing_key_message")
@mirrors("logic.session._missing_key_warning")
@mirrors("logic.session.Session.stream")
@PSETTINGS
@given(provider=st.sampled_from(PROVIDER_NAMES), key=st.sampled_from(["", "K"]))
def test_providers_turn_gate(model, provider, key):
    s = InferenceSettings(provider=provider, base_url="http://h:1", api_key=key, model="m")
    warning = _missing_key_warning(s)
    assert model("providers_turn_gate", settings={"provider": provider, "url": "http://h:1",
                                                   "key": key, "model": "m"}) == (warning or None)


def test_providers_stream_refuses_without_key(monkeypatch, tmp_path):
    """`Session.stream` raises the gate's message before anything is sent (DR-058.c15)."""
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    store = CredentialStore(tmp_path / "creds.yaml")
    store.save("ollama-cloud", "K" * 12)
    session = Session(inference=InferenceSettings(provider="ollama-cloud", api_key="K" * 12,
                                                  base_url="https://ollama.com", model="m"),
                      workspace=Workspace(tmp_path), credentials=store)
    store.delete("ollama-cloud")
    import urllib.request
    monkeypatch.setattr(urllib.request, "urlopen",
                        lambda *a, **k: pytest.fail("a request was sent"))
    with pytest.raises(ConfigurationError, match="needs an API key"):
        session.stream("hi")


def test_providers_refusal_changes_nothing(monkeypatch, tmp_path):
    """`use_provider` refused (DR-036.c11): the session's settings are as they were."""
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    session = Session(inference=InferenceSettings(model="m"), workspace=Workspace(tmp_path),
                      credentials=CredentialStore(tmp_path / "creds.yaml"))
    before = session.inference
    for provider, model_name in (("ollama-cloud", "m"), ("nope", "m"), ("vllm", "")):
        with pytest.raises(ConfigurationError):
            session.use_provider(provider, model_name)
        assert session.inference == before


def _fake_bridge(tmp_path, monkeypatch, request):
    store = CredentialStore(tmp_path / "creds.yaml")
    if store.path.exists():
        store.path.unlink()
    if request["stored"]:
        store.save("vllm", "STORED")
    if not request["io_ok"]:
        monkeypatch.setattr(store, "_write", lambda keys: (_ for _ in ()).throw(OSError("disk")))

    def fake_setup(config, name, model, *, base_url=None, credentials=None):
        if not request["setup_ok"]:
            raise ConfigurationError("no key")
        return types.SimpleNamespace(inference=InferenceSettings(provider=name, model=model))

    def fake_save(provider, model, base_url):
        if not request["io_ok"]:
            raise OSError("disk")
        return tmp_path / "config.yaml"

    monkeypatch.setattr(bridge_module, "setup_for_provider", fake_setup)
    monkeypatch.setattr(bridge_module, "save_default_inference", fake_save)
    fake = types.SimpleNamespace(
        _credentials=store, _lock=threading.RLock(),
        _config=types.SimpleNamespace(inference=InferenceSettings(),
                                      with_inference=lambda i: fake._config,
                                      keyless_addresses=lambda: {}),
        _open={"x": 1}, _setup=None)
    for name in ("_adopt_key", "_pick_up_keys", "_retry_if_idle", "_broadcast_state"):
        setattr(fake, name, lambda *a, **k: None)
    fake.providers = lambda: {}
    for name in ("_registered", "save_key", "delete_key", "set_default"):
        setattr(fake, name, types.MethodType(getattr(SessionBridge, name), fake))
    return fake


@mirrors("gui.server.DashboardHandler._providers")
@mirrors("gui.bridge.SessionBridge.save_key")
@mirrors("gui.bridge.SessionBridge.delete_key")
@mirrors("gui.bridge.SessionBridge.set_default")
@PSETTINGS
@given(action=st.sampled_from(["save_key", "delete_key", "set_default", "bogus"]),
       provider=st.sampled_from(["", "vllm", "nope"]),
       key=st.sampled_from([None, "", "a b", "GOODKEY"]), stored=st.booleans(),
       model_name=st.sampled_from(["", "m"]), url=st.sampled_from([None, "ftp://x", "http://h:1"]),
       setup_ok=st.booleans(), io_ok=st.booleans())
def test_providers_status(model, monkeypatch, tmp_path, action, provider, key, stored,
                          model_name, url, setup_ok, io_ok):
    request = {"stored": stored, "setup_ok": setup_ok, "io_ok": io_ok}
    fake = _fake_bridge(tmp_path, monkeypatch, request)
    handler = types.SimpleNamespace(_bridge=fake)
    body = {"action": action, "provider": provider, "model": model_name}
    if key is not None:
        body["api_key"] = key
    if url is not None:
        body["base_url"] = url
    try:
        server.DashboardHandler._providers(handler, body)  # type: ignore[arg-type]
        status = 200
    except BridgeError as exc:
        status = exc.status
    except Exception:  # the server's generic handler answers 500
        status = 500
    key_valid = True
    try:
        validate_api_key(key or "")
    except ConfigurationError:
        key_valid = False
    lean = model("providers_status", action=action, provider_given=bool(provider),
                 registered=provider == "vllm", key_valid=key_valid, stored=stored,
                 model_given=bool(model_name), url_valid=url != "ftp://x", setup_ok=setup_ok,
                 io_ok=io_ok)
    assert lean == status


# -- fact tables recomputed from the source ---------------------------------------------------


def _functions(tree, prefix):
    """(qualified name, FunctionDef) for every function, methods as Class.method."""
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            yield f"{prefix}.{node.name}", node
        elif isinstance(node, ast.ClassDef):
            for item in node.body:
                if isinstance(item, ast.FunctionDef):
                    yield f"{prefix}.{node.name}.{item.name}", item


def _all_functions():
    for path in SRC.rglob("*.py"):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        yield from _functions(ast.parse(path.read_text()), module)


def _calls(node, attr):
    return [n for n in ast.walk(node) if isinstance(n, ast.Call)
            and isinstance(n.func, ast.Attribute) and n.func.attr == attr]


def _self_assigns(fn):
    out = []
    for n in ast.walk(fn):
        targets = n.targets if isinstance(n, ast.Assign) else (
            [n.target] if isinstance(n, (ast.AugAssign, ast.AnnAssign)) else [])
        for target in targets:
            out += [e.attr for e in ast.walk(target) if isinstance(e, ast.Attribute)
                    and isinstance(e.value, ast.Name) and e.value.id == "self"]
    return out


def _guard_of(fn, call):
    if fn.name == "stream":
        runs = [c.lineno for c in _calls(fn, "_run")]
        return "before_turn" if runs and call.lineno < min(runs) else "unguarded"
    for node in ast.walk(fn):
        if isinstance(node, ast.If) and any(call in ast.walk(s) for s in node.body):
            test = ast.unparse(node.test)
            if test in ("not live.running", "not self.running"):
                return "idle_only"
    return "unguarded"


def _key_form(node):
    """How an expression touches a key value: None, "masked" or "raw"."""
    def raw_in(n, masked):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "mask_key":
            return "masked" if any(raw_in(a, True) for a in n.args) else None
        if isinstance(n, ast.Attribute) and (n.attr == "api_key" or ast.unparse(n) == "self._key.key"):
            return "masked" if masked else "raw"
        found = [raw_in(c, masked) for c in ast.iter_child_nodes(n)]
        return "raw" if "raw" in found else ("masked" if "masked" in found else None)
    return raw_in(node, False)


def test_providers_fact_tables(model):
    tables = model("providers_tables")
    functions = dict(_all_functions())

    refresh = []
    for name, fn in functions.items():
        for call in _calls(fn, "refresh_api_key"):
            refresh.append([name, _guard_of(fn, call)])
    assert sorted(refresh) == sorted(tables["refresh_sites"])

    emits = []
    session_tree = ast.parse((SRC / "logic" / "session.py").read_text())
    for call in _calls(session_tree, "_emit"):
        forms = {_key_form(a) for a in [*call.args, *(k.value for k in call.keywords)]} - {None}
        if forms:
            event = call.args[0].value if isinstance(call.args[0], ast.Constant) else "?"
            emits.append([event, "raw" if "raw" in forms else "masked"])
    for path in [*(SRC / "logic").rglob("*.py"), *(SRC / "gui").rglob("*.py")]:
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and \
                    ast.unparse(node.func.value) in ("logger", "log", "logging", "_LOG", "_log"):
                forms = {_key_form(a) for a in node.args} - {None}
                if forms:
                    emits.append([f"log:{path.name}", "raw" if "raw" in forms else "masked"])
    assert emits == tables["key_emits"]

    sample = Connection(provider="p", description="d", is_local=True, requires_api_key=False,
                        key=KeyView(True, mask_key("k" * 20), "stored"), base_url="u",
                        reachable=True)
    fields = list(payloads.connection_payload(sample))
    default_fn = functions["gui.bridge.SessionBridge._default_payload"]
    returned = next(n.value for n in ast.walk(default_fn) if isinstance(n, ast.Return))
    fields += ["default." + k.value for k in returned.keys]  # type: ignore[union-attr]
    assert fields == [name for name, _ in tables["payload_fields"]]
    origins = dict(tables["payload_fields"])
    assert {k for k, o in origins.items() if o != "not_key"} == {
        "has_key", "masked_key", "key_source", "saved_key"}
    assert [f.name for f in dataclasses.fields(KeyView)] == tables["key_view_fields"]
    assert [f.name for f in dataclasses.fields(Connection) if f.type in ("str", str)
            and "key" in f.name] == []

    assert _self_assigns(functions["gui.bridge.SessionBridge._return_to_record"]) == tables[
        "return_to_record_assigns"]
    callers = sorted(name for name, fn in functions.items()
                     if _calls(fn, "return_to_recorded_model"))
    assert callers == tables["recorded_model_callers"]
    assert _self_assigns(functions["logic.session.Session.restore"]) == tables["restore_assigns"]


@mirrors("gui.bridge.SessionBridge.select_model")
@mirrors("gui.bridge.SessionBridge._require_idle")
def test_providers_select_model_requires_idle():
    """The Lean `selectModel` refuses a running target before touching its session."""
    fn = dict(_all_functions())["gui.bridge.SessionBridge.select_model"]
    idle = _calls(fn, "_require_idle")
    switch = [c for c in _calls(fn, "select_model") if ast.unparse(c.func) == "session.select_model"]
    assert idle and switch and idle[0].lineno < switch[0].lineno
    assert ast.unparse(idle[0].args[0]) == "live"
    assert all(ast.unparse(c.func.value) == "session" for c in switch)


def test_providers_payload_never_carries_key():
    for key in ("sk-" + "x" * 30, "short-key"):
        connection = Connection(provider="p", description="d", is_local=False,
                                requires_api_key=True, key=KeyView(True, mask_key(key), "stored"),
                                base_url="u", reachable=False)
        assert key not in repr(payloads.connection_payload(connection))


# -- DR-078 / DR-079 / DR-082: classifying and retrying a failed request -------

EXC_TYPES = {
    "refused": ConnectionRefusedError, "reset": ConnectionResetError,
    "aborted": ConnectionAbortedError, "broken_pipe": BrokenPipeError,
    "ssl_eof": ssl.SSLEOFError, "ssl_cert": ssl.SSLCertVerificationError,
    "ssl_other": ssl.SSLError, "gaierror": socket.gaierror, "timeout": TimeoutError,
    "plain": OSError,
}
SSL_TYPES = {"ssl_eof", "ssl_cert", "ssl_other"}
ERRNOS = ["", "EADDRNOTAVAIL", "ENETDOWN", "ENETRESET", "EHOSTDOWN", "EIO", "ENETUNREACH",
          "EHOSTUNREACH"]
MESSAGES = ["Connection reset by peer", "Broken pipe", "timed out", "Name or service not known",
            "EOF occurred in violation of protocol", "certificate verify failed",
            "Network is down", "Cannot assign requested address", "No route to host",
            "Network is unreachable", "Input/output error",
            "Remote end closed connection without response", "boom"]
SSL_REASONS = [None, "UNEXPECTED_EOF_WHILE_READING", "CERTIFICATE_VERIFY_FAILED",
               "connection reset by peer"]


@st.composite
def os_errors(draw):
    ty = draw(st.sampled_from(sorted(EXC_TYPES)))
    reason = draw(st.sampled_from(SSL_REASONS)) if ty in SSL_TYPES else None
    return {"ty": ty, "errno": draw(st.sampled_from(ERRNOS)),
            "msg": draw(st.sampled_from(MESSAGES)), "ssl_reason": reason}


def build_os(e: dict, wrapped: bool) -> BaseException:
    cls = EXC_TYPES[e["ty"]]
    exc = cls(getattr(errno, e["errno"]), e["msg"]) if e["errno"] else cls(e["msg"])
    if e["ssl_reason"] is not None:
        exc.reason = e["ssl_reason"]  # what the ssl module sets on an error it raises
    return urllib.error.URLError(exc) if wrapped else exc


@mirrors("logic.inference.openai_compatible._unwrap")
@mirrors("logic.inference.openai_compatible._is_connection_failure")
@mirrors("logic.inference.openai_compatible._is_name_lookup_failure")
@mirrors("logic.inference.openai_compatible._is_network_change")
@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._is_transient")
@PSETTINGS
@given(e=os_errors(), wrapped=st.booleans(), reached=st.booleans())
def test_providers_classify_os(model, e, wrapped, reached):
    exc = build_os(e, wrapped)
    client = oc.OpenAICompatibleChatModel(InferenceSettings(model="m"))
    client._reached = reached
    assert model("providers_classify_os", e=e, wrapped=wrapped, reached=reached) == {
        "connection": oc._is_connection_failure(exc),
        "name_lookup": oc._is_name_lookup_failure(exc),
        "network_change": oc._is_network_change(exc),
        "transient": client._is_transient(exc),
    }


#: "rate_limit_exceeded" stands for a JSON body whose `code` is `rate_limit_exceeded` (#43); its
#: text holds "exceed" too, so the hints say so.
HINTS = st.lists(st.sampled_from(["context", "token", "exceed", "rate limit", "nope",
                                  "rate_limit_exceeded"]), max_size=2, unique=True).map(
    lambda h: h + (["exceed"] if "rate_limit_exceeded" in h and "exceed" not in h else []))
#: An `http.client.HTTPException` that is not an `OSError`: a body cut short (`IncompleteRead`,
#: `dropped`) or another, such as `BadStatusLine`, with its text.
PROTOCOL = st.builds(lambda d, m: {"kind": "protocol", "dropped": d, "msg": m},
                     st.booleans(), st.sampled_from(MESSAGES))
FAILURE_OPEN = st.one_of(
    st.builds(lambda c, h: {"kind": "http", "code": c, "hints": h},
              st.sampled_from([400, 401, 413, 422, 429, 500, 502, 503, 504]), HINTS),
    st.builds(lambda e, w: {"kind": "os", "e": e, "wrapped": w}, os_errors(), st.booleans()),
    PROTOCOL,
)
FAILURE_READ = st.one_of(
    st.builds(lambda e: {"kind": "os", "e": e, "wrapped": False}, os_errors()),
    PROTOCOL,
    st.just({"kind": "bad_json"}),
)
ATTEMPT = st.one_of(
    st.just({"phase": "ok"}),
    st.builds(lambda f: {"phase": "open", "failure": f}, FAILURE_OPEN),
    st.builds(lambda f: {"phase": "read", "failure": f}, FAILURE_READ),
)
COMPLETION = json.dumps({"choices": [{"message": {"content": "x"}}]}).encode()
SSE = [b'data: {"choices":[{"delta":{"content":"x"}}]}\n', b"data: [DONE]\n"]


class _Response:
    def __init__(self, body=COMPLETION, lines=SSE, fail=None):
        self.body, self.lines, self.fail = body, lines, fail

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def read(self):
        if self.fail is not None:
            raise self.fail
        return self.body

    def __iter__(self):
        if self.fail is not None:
            raise self.fail
        return iter(self.lines)


def _failure_exc(f: dict) -> BaseException:
    if f["kind"] == "http":
        words = " ".join(h for h in f["hints"] if h != "rate_limit_exceeded") or "error"
        if "rate_limit_exceeded" in f["hints"]:
            words = json.dumps({"error": {"code": "rate_limit_exceeded", "message": words}})
        body = words.encode()
        return urllib.error.HTTPError("http://x", f["code"], "", {}, io.BytesIO(body))  # type: ignore[arg-type]
    if f["kind"] == "os":
        return build_os(f["e"], f["wrapped"])
    if f["dropped"]:
        return http.client.IncompleteRead(b"ab", 10)
    return http.client.BadStatusLine(f["msg"])


def _network(attempts: list[dict]):
    """A fake `urlopen` answering each call from *attempts*, then `ok`."""
    calls: list[int] = []

    def urlopen(request, timeout=None):
        a = attempts[len(calls)] if len(calls) < len(attempts) else {"phase": "ok"}
        calls.append(1)
        if a["phase"] == "ok":
            return _Response()
        f = a["failure"]
        if a["phase"] == "open":
            raise _failure_exc(f)
        if f["kind"] == "bad_json":
            return _Response(body=b"not json", lines=[b"data: not json\n"])
        return _Response(fail=_failure_exc(f))

    return urlopen, calls


def _ending(call) -> str | None:
    try:
        call()
    except ProviderContextLengthError:
        return "overflow"
    except ProviderRateLimitError:
        return "per_minute"
    except InferenceTimeoutError:
        return "unreachable"
    except InferenceError:
        return "inference"
    except Exception:
        return "crash"
    return None


def _source_delays() -> tuple[int, ...]:
    """`_TRANSIENT_RETRY_DELAYS` as written: tests/conftest.py shortens it for every test."""
    tree = ast.parse((SRC / "logic/inference/openai_compatible.py").read_text())
    for node in tree.body:
        if (isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id == "_TRANSIENT_RETRY_DELAYS"):
            return ast.literal_eval(node.value)
    raise AssertionError("_TRANSIENT_RETRY_DELAYS not found")


def _run(attempts, reached, call):
    urlopen, calls = _network(attempts)
    sleeps: list[float] = []
    client = oc.OpenAICompatibleChatModel(InferenceSettings(model="m"))
    client._reached = reached
    with mock.patch.object(oc.urllib.request, "urlopen", urlopen), \
            mock.patch.object(oc, "_TRANSIENT_RETRY_DELAYS", _source_delays()), \
            mock.patch.object(oc.time, "sleep", sleeps.append):
        result = _ending(lambda: call(client))
    return result, sleeps, len(calls)


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._post")
@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._post_once")
@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel.complete")
@PSETTINGS
@given(attempts=st.lists(ATTEMPT, max_size=16), reached=st.booleans())
def test_providers_post(model, attempts, reached):
    result, sleeps, n = _run(attempts, reached, lambda c: c.complete([{"role": "user", "content": "q"}]))
    assert model("providers_post", attempts=attempts, reached=reached) == {
        "result": result, "sleeps": sleeps, "attempts": n}


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel.stream")
@PSETTINGS
@given(first=ATTEMPT, attempts=st.lists(ATTEMPT, max_size=15), reached=st.booleans())
def test_providers_stream(model, first, attempts, reached):
    result, _, _ = _run([first, *attempts], reached,
                        lambda c: list(c.stream([{"role": "user", "content": "q"}])))
    assert model("providers_stream", first=first, attempts=attempts, reached=reached) == result


def _calls_in(tree: ast.AST, names: set[str]) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            called = []
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    fn = sub.func
                    name = fn.id if isinstance(fn, ast.Name) else (
                        fn.attr if isinstance(fn, ast.Attribute) else None)
                    if name in names and name not in called:
                        called.append(name)
            if called:
                found[node.name] = sorted(called)
    return found


def test_providers_classifier_calls(model):
    """DR-078.c6's fact table: who calls the classifiers in openai_compatible.py."""
    tree = ast.parse((SRC / "logic/inference/openai_compatible.py").read_text())
    names = {"_is_connection_failure", "_is_name_lookup_failure", "_is_network_change",
             "_is_transient"}
    lean = {k: sorted(v) for k, v in model("providers_classifier_calls")}
    assert _calls_in(tree, names) == lean


@mirrors("tui.headless.run_headless")
@pytest.mark.parametrize("end", ["ok", "incomplete", "autose_error", "interrupted", "foreign"])
def test_providers_headless(model, monkeypatch, tmp_path, end):
    class FakeSession:
        closed = False

        def run(self, prompt, tier=None, stop_armed=False):
            if end == "autose_error":
                raise InferenceTimeoutError("could not reach the inference backend")
            if end == "interrupted":
                raise KeyboardInterrupt
            if end == "foreign":
                raise http.client.IncompleteRead(b"", 10)
            return types.SimpleNamespace(succeeded=end == "ok")

        def close(self):
            FakeSession.closed = True

        def clear_stop(self):
            pass

        def request_stop(self):
            pass

    setup = types.SimpleNamespace(is_ready=True, warnings=())
    monkeypatch.setattr(headless_module, "setup_from_config", lambda config: setup)
    monkeypatch.setattr(headless_module.Session, "from_setup",
                        staticmethod(lambda *a, **k: FakeSession()))
    monkeypatch.setattr(headless_module, "_result", lambda turn, session: {"type": "result"})
    monkeypatch.setenv("AUTOSE_CONFIG", str(tmp_path / "none.yaml"))
    monkeypatch.chdir(tmp_path)
    out = io.StringIO()
    try:
        code = headless_module.run_headless("q", workspace=tmp_path, stream=out)
    except http.client.IncompleteRead:
        code = 1  # reported, then raised again: the interpreter exits 1 with a traceback
    lines = [json.loads(line) for line in out.getvalue().splitlines()]
    last = lines[-1]["type"] if lines and lines[-1]["type"] in ("result", "error") else None
    assert model("providers_headless", end=end) == {
        "last": last, "closed": FakeSession.closed, "exit": code}


# -- DR-015: local-first defaults ----------------------------------------------


@mirrors("logic.inference.registry.available_providers")
def test_providers_registry(model):
    assert model("providers_registry") == [
        {"name": p.name, "default_base_url": p.default_base_url,
         "requires_api_key": p.requires_api_key, "is_local": p.is_local}
        for p in available_providers().values()]


class _Store:
    stored: ClassVar[dict[str, str]] = {}

    def resolve(self, provider):
        return self.stored.get(provider, "")

    usable = resolve  # the sampled keys are all well formed


@mirrors("logic.config.load_config")
@mirrors("logic.config._apply_environment")
@mirrors("logic.config._with_stored_key")
@mirrors("logic.inference.settings.InferenceSettings.is_ready")
@PSETTINGS
@given(
    doc=st.fixed_dictionaries({
        "provider": st.sampled_from(["", "ollama", "ollama-cloud", "vllm", "openai-compatible",
                                     "OLLAMA", "custom"]),
        "base_url": st.sampled_from(["", "http://h:1/v1"]),
        "model": st.sampled_from(["", "m"]),
        "api_key": st.sampled_from(["", "k1"])}),
    env=st.fixed_dictionaries({
        "base_url": st.sampled_from(["", "http://e:2/v1"]),
        "model": st.sampled_from(["", "em"]),
        "api_key": st.sampled_from([None, "", "ek"]),
        "provider": st.sampled_from(["", "vllm", "ollama-cloud"])}),
    stored=st.dictionaries(st.sampled_from(["ollama", "ollama-cloud", "vllm"]),
                           st.sampled_from(["", "sk"])),
)
def test_providers_load_inference(model, doc, env, stored):
    variables = {"AUTOSE_BASE_URL": env["base_url"], "AUTOSE_MODEL": env["model"],
                 "AUTOSE_PROVIDER": env["provider"]}
    variables = {k: v for k, v in variables.items() if v}
    if env["api_key"] is not None:
        variables["AUTOSE_API_KEY"] = env["api_key"]
    _Store.stored = stored
    with mock.patch.dict(os.environ, {}, clear=False):
        for name in [n for n in os.environ if n.startswith("AUTOSE_")]:
            del os.environ[name]
        os.environ.update(variables)
        with mock.patch.object(config_module, "CredentialStore", _Store):
            document = {"inference": {k: v for k, v in doc.items() if v}}
            got = config_module._with_stored_key(
                config_module._apply_environment(
                    _from_document(document, source=None), file_base_url=doc["base_url"]
                )).inference
    lean = model("providers_load_inference", doc=doc, env=env, stored=[list(p) for p in stored.items()])
    assert lean == {"provider": got.provider, "base_url": got.base_url, "model": got.model,
                    "api_key": got.api_key}
    assert (lean["model"] != "") == got.is_ready


@mirrors("logic.session._capability_warnings")
@mirrors("logic.inference.catalog.ModelInfo.is_tool_capable")
@pytest.mark.parametrize("supports", [None, True, False, "absent"])
def test_providers_capability(model, supports):
    info = None if supports == "absent" else ModelInfo(name="m", supports_tools=supports,
                                                       context_length=65536)
    warnings = session_module._capability_warnings(info, "ollama", floor=8192)
    lean = model("providers_capability",
                 info=None if info is None else {"supports_tools": supports})
    assert lean["tool_warning"] == any("no tool-calling support" in w for w in warnings)
    assert lean["is_tool_capable"] == (info is not None and info.is_tool_capable)


def test_providers_setup_sites(model):
    """DR-015.c3's fact table: every setup carrying `model_info` takes its warnings from
    `_capability_warnings`."""
    tree = ast.parse((SRC / "logic/session.py").read_text())
    sites = []
    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef):
            continue
        for call in ast.walk(fn):
            # A setup is built by `SessionSetup(...)` or copied by `replace(self, ...)`;
            # `Session.from_setup` only hands an existing setup's info on.
            if (isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
                    and call.func.id in ("SessionSetup", "replace")
                    and any(k.arg == "model_info" for k in call.keywords)):
                warn = next((k.value for k in call.keywords if k.arg == "warnings"), None)
                ok = (isinstance(warn, ast.Call) and isinstance(warn.func, ast.Name)
                      and warn.func.id == "_capability_warnings")
                sites.append([fn.name, ok])
    assert sorted(sites) == sorted(model("providers_setup_sites"))


@mirrors("logic.common.context.reserved_output_for")
@PSETTINGS
@given(limit=st.one_of(st.none(), st.integers(-5, 400_000)), num=st.integers(0, 1024),
       lo=st.integers(-1, 4096), hi=st.integers(-1, 16384))
def test_providers_reserved_output(model, limit, num, lo, hi):
    expected = reserved_output_for(limit, fraction=num / 1024, minimum=lo, maximum=hi)
    assert model("providers_reserved_output", limit=limit, num=num, lo=lo, hi=hi) == expected


INF = st.fixed_dictionaries({
    "provider": st.sampled_from(["ollama", "vllm", "openai-compatible", "ollama-cloud"]),
    "base_url": st.sampled_from(["http://gpu-box:8000/v1", "http://localhost:11434/v1"]),
    "model": st.sampled_from(["", "m"]),
    "api_key": st.sampled_from(["", "k"])})


@mirrors("logic.session.setup_from_config")
@mirrors("logic.session._names_an_endpoint")
@mirrors("logic.session._setup_on_named_endpoint")
@PSETTINGS
@given(configured=INF, discover=st.booleans(),
       found=st.one_of(st.none(), st.fixed_dictionaries({
           "provider": st.sampled_from(["ollama", "lm-studio"]),
           "base_url": st.just("http://localhost:11434/v1"),
           "model": st.sampled_from(["qwen3:8b", "llama3"])})),
       listed=st.sampled_from([None, "big"]))
def test_providers_setup(model, configured, discover, found, listed):
    probed: list[int] = []

    def fake_enumerate(settings):
        if listed is None:
            return None
        return DetectedRuntime(provider=settings.provider, base_url=settings.base_url,
                               reachable=True, models=(ModelInfo(name=listed),))

    def fake_discover(**_):
        probed.append(1)
        if found is None:
            return ()
        return (DetectedRuntime(provider=found["provider"], base_url=found["base_url"],
                                reachable=True, models=(ModelInfo(name=found["model"]),)),)

    settings_ = InferenceSettings(**configured)
    with mock.patch.object(session_module, "discover_local_runtimes", fake_discover), \
            mock.patch.object(session_module, "_enumerate", fake_enumerate):
        setup = session_module.setup_from_config(
            config_module.AutoSEConfig(inference=settings_), discover=discover)
    missing = _missing_key_warning(settings_) != ""  # DR-036's mirror decides this input
    lean = model("providers_setup", configured=configured, missing_key=missing,
                 discover=discover, found=found, listed=listed)
    got = setup.inference
    assert lean == {"inference": {"provider": got.provider, "base_url": got.base_url,
                                  "model": got.model, "api_key": got.api_key},
                    "probed": bool(probed)}


OUTCOME = st.one_of(st.builds(lambda n: {"kind": "models", "n": n}, st.integers(0, 2)),
                    st.just({"kind": "autose_error"}), st.just({"kind": "other_error"}))


@mirrors("logic.inference.discovery.probe_runtime")
@mirrors("logic.inference.discovery.discover_local_runtimes")
@PSETTINGS
@given(probes=st.lists(st.fixed_dictionaries({
    "provider": st.sampled_from(["a", "b", "c", "d"]),
    "base_url": st.sampled_from(["", "http://h:1/v1", "http://h:2/v1"]),
    "outcome": OUTCOME}), max_size=4, unique_by=lambda p: p["provider"]),
    include=st.booleans())
def test_providers_discover(model, probes, include):
    by_name = {p["provider"]: p for p in probes}
    providers = [types.SimpleNamespace(name=p["provider"], default_base_url=p["base_url"],
                                       description="", shared=False) for p in probes]

    class Catalog:
        def __init__(self, settings_):
            self.outcome = by_name[settings_.provider]["outcome"]

        def list_models(self):
            if self.outcome["kind"] == "autose_error":
                raise InferenceError("unreachable")
            if self.outcome["kind"] == "other_error":
                raise RuntimeError("boom")
            return tuple(ModelInfo(name=f"m{i}") for i in range(self.outcome["n"]))

    with mock.patch.object(discovery_module, "discoverable_providers", lambda: providers), \
            mock.patch.object(discovery_module, "create_model_catalog", Catalog):
        got = discovery_module.discover_local_runtimes(include_unreachable=include)
    py = sorted((r.provider, r.reachable, len(r.models), bool(r.error)) for r in got)
    lean = sorted((d["provider"], d["reachable"], d["models"], d["error"])
                  for d in model("providers_discover", probes=probes, include_unreachable=include))
    assert lean == py


# -- DR-021: the repo-local config ----------------------------------------------


@mirrors("logic.prompt_overrides.resolve_prompt")
@PSETTINGS
@given(name=st.sampled_from(["design", "plan", "x"]),
       overrides=st.dictionaries(st.sampled_from(["design", "plan", "spark_system"]),
                                 st.sampled_from(["", "  ", "custom", " x "])))
def test_providers_resolve_prompt(model, name, overrides):
    assert model("providers_resolve_prompt", name=name, default="dflt",
                 overrides=[list(p) for p in overrides.items()]) == resolve_prompt(
        name, "dflt", overrides)


def test_providers_prompt_sites(model):
    """DR-021.c1's fact table: every module-level `*_PROMPT` text in src/logic, and the
    `prompts:` name that replaces it (`None`: no name)."""
    import importlib

    from logic.workflows.stages import STAGES

    constants = {}
    for path in sorted((SRC / "logic").rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        for node in ast.parse(path.read_text()).body:
            if isinstance(node, ast.Assign):
                for target in node.targets:
                    if (isinstance(target, ast.Name) and target.id.endswith("_PROMPT")
                            and target.id != "SHARED_PROMPT"):
                        constants[f"{module}.{target.id}"] = None
    # Named directly: resolve_prompt("name", CONSTANT, ...).
    for path in sorted((SRC / "logic").rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        for node in ast.walk(ast.parse(path.read_text())):
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                    and node.func.id == "resolve_prompt" and len(node.args) >= 2
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[1], ast.Name)):
                key = f"{module}.{node.args[1].id}"
                if key in constants:
                    constants[key] = node.args[0].value
    # Named by stage: resolve_prompt(stage.name, stage.system_prompt, ...) in the runner.
    staged = (SRC / "logic/workflows/staged.py").read_text()
    assert "resolve_prompt(\n                stage.name, stage.system_prompt" in staged
    for key in constants:
        module, name = key.rsplit(".", 1)
        value = getattr(importlib.import_module(module), name)
        for spec in STAGES.values():
            if spec.system_prompt is value:
                constants[key] = spec.name
    assert sorted([k, v] for k, v in constants.items()) == sorted(model("providers_prompt_sites"))


PYVALS = st.one_of(
    st.just({"t": "none"}), st.builds(lambda b: {"t": "bool", "v": b}, st.booleans()),
    st.builds(lambda i: {"t": "int", "v": i}, st.one_of(st.integers(-5, 50), st.sampled_from(
        # around the least integer float() refuses (OverflowError)
        [2**1024 - 2**970, 2**1024 - 2**970 - 1, 10**400, -(10**400)]))),
    st.builds(lambda t: {"t": "float", "tenths": t}, st.integers(-30, 30)),
    st.builds(lambda s: {"t": "str", "v": s}, st.sampled_from(["12", "-3", "abc", "", " 7", "1.5"])),
    st.just({"t": "list"}), st.just({"t": "dict"}))


def _py(v: dict):
    return {"none": lambda: None, "bool": lambda: v.get("v"), "int": lambda: v.get("v"),
            "float": lambda: v.get("tenths", 0) / 10, "str": lambda: v.get("v"),
            "list": lambda: ["low"], "dict": lambda: {"a": 1}}[v["t"]]()


def _tag(value) -> dict:
    if isinstance(value, bool):
        return {"t": "bool", "v": value}
    if isinstance(value, int):
        return {"t": "int", "v": value}
    if isinstance(value, float):
        return {"t": "float", "tenths": round(value * 10)}
    return {"t": "str"}


@mirrors("logic.tuning._merged")
@mirrors("logic.tuning.Tuning.from_mapping")
@mirrors("logic.tuning._typed")
@PSETTINGS
@given(fields=st.dictionaries(st.sampled_from(["a", "b", "c"]),
                              st.sampled_from(["int", "float", "str"]), min_size=1),
       override=st.one_of(st.just("absent"), st.just("not_mapping"),
                          st.dictionaries(st.sampled_from(["a", "b", "c", "z"]), PYVALS)))
# Each of _typed's branches, and the OverflowError of a float field.
@example(fields={"a": "str"}, override={"a": {"t": "none"}})
@example(fields={"a": "str"}, override={"a": {"t": "str", "v": "abc"}})
@example(fields={"a": "str"}, override={"a": {"t": "int", "v": 3}})
@example(fields={"a": "int"}, override={"a": {"t": "bool", "v": True}})
@example(fields={"a": "int"}, override={"a": {"t": "float", "tenths": 20}})
@example(fields={"a": "int"}, override={"a": {"t": "float", "tenths": 27}})
@example(fields={"a": "int"}, override={"a": {"t": "list"}})
@example(fields={"a": "int"}, override={"a": {"t": "str", "v": "12"}})
@example(fields={"a": "float"}, override={"a": {"t": "list"}})
@example(fields={"a": "float"}, override={"a": {"t": "int", "v": 10**400}})
@example(fields={"a": "float"}, override={"a": {"t": "int", "v": 2**1024 - 2**970 - 1}})
@example(fields={"a": "float"}, override={"a": {"t": "str", "v": "1.5"}})
def test_providers_merged(model, fields, override):
    default = {"int": 0, "float": 0.0, "str": ""}
    cls = dataclasses.make_dataclass(
        "Section", [(n, type(default[t]), dataclasses.field(default=default[t]))
                    for n, t in fields.items()], frozen=True)
    py_override = (None if override == "absent" else 3 if override == "not_mapping"
                   else {k: _py(v) for k, v in override.items()})
    args = {"fields": [[n, t] for n, t in fields.items()]}
    if isinstance(override, dict):
        args.update(override="mapping", kvs=[{"k": k, "v": v} for k, v in override.items()])
    else:
        args.update(override=override)
    lean = model("providers_merged", **args)
    try:
        got = _merged(cls(), py_override, "tuning.x")
    except ConfigurationError as exc:
        text = str(exc)
        if "must be a mapping" in text:
            assert lean == {"error": "not_mapping"}
        elif "unknown key" in text:
            assert lean == {"error": "unknown_keys"}
        else:
            assert lean["error"] == "bad_type" and f"'tuning.x.{lean['key']}'" in text
        return
    assert "ok" in lean
    for name in fields:
        if not isinstance(override, dict) or name not in override:
            assert lean["ok"][name] is None
            continue
        value = getattr(got, name)
        got_lean = lean["ok"][name]
        if isinstance(value, float) and abs(value) > 1e300:
            # an integer near the float range: the model keeps it exactly, Python rounds it
            assert got_lean["t"] == "float" and float(got_lean["tenths"] // 10) == value
            continue
        expected = _tag(value)
        assert got_lean["t"] == expected["t"]
        if expected["t"] != "str":
            assert got_lean == expected
        elif override[name]["t"] == "str":
            assert got_lean["v"] == value


@mirrors("logic.tuning.Tuning.from_mapping")
@pytest.mark.parametrize("doc", [None, {}, ["x"], 3, "text"])
def test_tuning_document(model, doc):
    """A `tuning:` document that is not a mapping is refused before any section is read."""
    kind = "absent" if doc is None else "mapping" if isinstance(doc, dict) else "other"
    try:
        Tuning.from_mapping(doc)
        refused = False
    except ConfigurationError:
        refused = True
    assert model("tuning_doc", doc=kind) == refused


@mirrors("logic.tuning.Tuning.__post_init__")
@pytest.mark.parametrize("given", [[], ["craft"], ["zzz"], ["zzz", "craft", "aaa"]])
def test_tuning_unknown_tiers(model, given):
    expected = model("tuning_unknown_tiers", given=given)
    try:
        Tuning(tiers={name: TierBounds() for name in given})
        assert expected == []
    except ValueError as exc:
        assert str(exc) == f"unknown tier(s) in Tuning.tiers: {', '.join(expected)}"


@mirrors("logic.tuning.ContextTuning.usable_floor")
@pytest.mark.parametrize("value", [-5, -1, 0, 1, 7, 2048])
def test_usable_floor(model, value):
    from logic.tuning import ContextTuning

    assert model("tuning_usable_floor", min_usable=value) == \
        ContextTuning(min_usable_context_tokens=value).usable_floor()


def test_providers_tuning_sections(model):
    """DR-021.c4's fact table, and that the web tools read no tuning."""
    tuning = Tuning()
    sections = [(f.name, getattr(tuning, f.name)) for f in dataclasses.fields(Tuning)
                if f.name != "tiers"] + [(tier, tuning.bounds(tier)) for tier in TIERS]
    py = [[name, [[g.name, type(g.default).__name__] for g in dataclasses.fields(section)]]
          for name, section in sections]
    assert py == model("providers_tuning_sections")
    web = (SRC / "logic/common/tools/web.py").read_text()
    assert "tuning" not in web.lower()


YAML = st.recursive(st.sampled_from(["a", "b"]),
                    lambda inner: st.dictionaries(st.sampled_from(["x", "y", "z"]), inner,
                                                  max_size=3), max_leaves=8)
DOCS = st.dictionaries(st.sampled_from(["x", "y", "z"]), YAML, max_size=3)


@mirrors("logic.config._deep_merge")
@PSETTINGS
@given(base=DOCS, overlay=DOCS)
def test_providers_deep_merge(model, base, overlay):
    assert model("providers_deep_merge", base=base, overlay=overlay) == _deep_merge(base, overlay)


@mirrors("logic.config._overlay_workspace_config")
@pytest.mark.parametrize("exists", [False, True])
@pytest.mark.parametrize("same_file", [False, True])
def test_providers_overlay(model, tmp_path, exists, same_file):
    doc = {"inference": {"provider": "vllm", "model": "m"}, "tuning": {"craft": {"a": "1"}}}
    overlay = {"inference": {"model": "repo"}, "tuning": {"craft": {"b": "2"}}}
    target = tmp_path / ".autose" / "config.yaml"
    if exists:
        target.parent.mkdir()
        target.write_text(json.dumps(overlay))  # JSON is YAML
    loaded = target if same_file else tmp_path / "user.yaml"
    got = _overlay_workspace_config(doc, root=tmp_path, already_loaded=loaded)
    assert model("providers_overlay", doc=doc, exists=exists, same_file=same_file,
                 overlay=overlay) == got


BOUNDS = st.fixed_dictionaries({k: st.integers(-1, 50) for k in (
    "max_tool_rounds", "max_validation_iterations", "time_budget_seconds",
    "max_format_retries")})


@mirrors("logic.workflows.staged._bounds_from_tuning")
@mirrors("logic.tuning.TierBounds")
@mirrors("logic.tuning.Tuning.__post_init__")
@mirrors("logic.tuning.Tuning.bounds")
@PSETTINGS
@given(tier=st.sampled_from(["spark", "craft", "forge"]),
       given_sections=st.dictionaries(st.sampled_from(["spark", "craft", "forge"]), BOUNDS))
def test_providers_bounds(model, tier, given_sections):
    """A tier left out of `Tuning(tiers=...)` gets the default bounds, in both (#35)."""
    tuning = Tuning(tiers={name: TierBounds(**b) for name, b in given_sections.items()})
    got = _bounds_from_tuning(tier, tuning)
    lean = model("providers_bounds", tier=tier, tuning=given_sections)
    assert lean == {k: getattr(got, k) for k in lean}
