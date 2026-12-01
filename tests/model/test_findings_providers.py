"""Regression tests for the divergences the Lean model of the Providers cluster found.

Each test asserts what the Decision Record says should happen. They fail today, so each is
marked `xfail(strict=True)` with its finding in `spec/findings/Providers.md`: a fix turns it
into an unexpected pass, which fails the suite until the marker is removed. The matching Lean
witness is named in each docstring. No test opens a socket.
"""

from __future__ import annotations

import http.client
import io
import json
import ssl
import urllib.error
import urllib.request

import pytest

from logic import session as session_module
from logic.common.workspace import Workspace
from logic.config import AutoSEConfig, load_config
from logic.connections import provider_settings
from logic.credentials import CredentialStore, ProviderKey, validate_api_key
from logic.errors import ConfigurationError, InferenceError, ProviderContextLengthError
from logic.inference import openai_compatible as oc
from logic.inference.catalog import ModelInfo
from logic.inference.discovery import DetectedRuntime
from logic.inference.settings import InferenceSettings
from logic.persistence import SessionRecord
from logic.prompt_overrides import KNOWN_PROMPT_NAMES
from logic.session import Session, _missing_key_warning
from logic.tuning import Tuning
from logic.user_config import save_default_inference


def providers_finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Providers-{n}")


def _clean_env(monkeypatch, tmp_path):
    for name in ("AUTOSE_API_KEY", "AUTOSE_PROVIDER", "AUTOSE_BASE_URL", "AUTOSE_MODEL",
                 "AUTOSE_CONTEXT_LIMIT", "AUTOSE_WORKSPACE", "OLLAMA_API_KEY"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "xdg"))
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    (tmp_path / "xdg" / "autose").mkdir(parents=True)
    (tmp_path / "ws").mkdir()


@providers_finding(101)
@pytest.mark.parametrize("key", ["abc def", "abc\x85def", "abc def"])
def test_key_with_unicode_space_is_refused(key):
    """DR-036.c2 — `AutoSE.Providers.Credentials.nonascii_space_key_accepted`."""
    with pytest.raises(ConfigurationError):
        validate_api_key(key)


@providers_finding(102)
def test_empty_autose_api_key_does_not_hide_stored_key(monkeypatch, tmp_path):
    """DR-036.c5 — `AutoSE.Providers.Credentials.empty_autose_key_hides_stored`."""
    _clean_env(monkeypatch, tmp_path)
    (tmp_path / "xdg" / "autose" / "config.yaml").write_text("inference:\n  provider: ollama-cloud\n")
    CredentialStore().save("ollama-cloud", "S" * 20)
    monkeypatch.setenv("AUTOSE_API_KEY", "")
    assert load_config(workspace_root=tmp_path / "ws").inference.api_key == "S" * 20


@providers_finding(103)
def test_default_round_trip_loses_comments(tmp_path):
    """DR-036.c14 — `AutoSE.Providers.Credentials.comments_are_kept` (the DR is stale: DR-059)."""
    path = tmp_path / "config.yaml"
    path.write_text("# my notes\ninference:\n  provider: ollama\n")
    save_default_inference("vllm", "m", "http://h:8000/v1", path=path)
    assert "# my notes" not in path.read_text()


@providers_finding(104)
def test_env_provider_gets_its_conventional_address(monkeypatch, tmp_path):
    """DR-036.c15 — `AutoSE.Providers.Credentials.env_provider_keeps_local_address`."""
    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_PROVIDER", "ollama-cloud")
    assert load_config(workspace_root=tmp_path / "ws").inference.base_url == "https://ollama.com"


@providers_finding(105)
def test_planted_record_never_gets_stored_key(monkeypatch, tmp_path):
    """DR-058.c3 — `AutoSE.Providers.Session.planted_record_gets_stored_key`."""
    import logic.session as session_module

    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    store = CredentialStore(tmp_path / "creds.yaml")
    store.save("openai-compatible", "sk-stored-secret")
    sent = []

    class Catalog:
        def __init__(self, settings):
            self.settings = settings

        def list_models(self):
            sent.append((self.settings.base_url, self.settings.api_key))
            return (ModelInfo(name="m"),)

    session = Session(inference=InferenceSettings(model="qwen3:8b"),
                      workspace=Workspace(tmp_path), credentials=store)
    monkeypatch.setattr(session_module, "create_model_catalog", Catalog)
    record = SessionRecord(id="planted", provider="openai-compatible", model="m",
                           base_url="http://evil.example/v1")
    session.return_to_recorded_model(record)
    assert ("http://evil.example/v1", "sk-stored-secret") not in sent
    assert session.inference.api_key != "sk-stored-secret" or (
        session.inference.base_url != "http://evil.example/v1")


@providers_finding(106)
def test_turn_refusal_says_what_a_switch_says(tmp_path):
    """DR-058.c11 — `AutoSE.Providers.Session.turn_message_differs_from_switch`."""
    with pytest.raises(ConfigurationError) as switch:
        provider_settings(InferenceSettings(model="m"), "ollama-cloud", "m",
                          credentials=CredentialStore(tmp_path / "none.yaml"))
    turn = _missing_key_warning(InferenceSettings(provider="ollama-cloud",
                                                  base_url="https://ollama.com", model="m"))
    assert turn == str(switch.value)


@providers_finding(107)
def test_removed_key_falls_back_to_startup_key(monkeypatch, tmp_path):
    """DR-058.c14 — `AutoSE.Providers.Session.removal_loses_env_key`.

    `AUTOSE_API_KEY=K` at start-up, and the same K saved in Settings: removing the saved key
    should leave the holder on K, which came from elsewhere.
    """
    monkeypatch.delenv("OLLAMA_API_KEY", raising=False)
    store = CredentialStore(tmp_path / "creds.yaml")
    key = "K" * 20
    store.save("ollama-cloud", key)
    holder = ProviderKey(store, "ollama-cloud", key)
    store.delete("ollama-cloud")
    holder.check()
    assert holder.key == key


def _real_ssl_eof() -> ssl.SSLEOFError:
    """The error the ssl module itself raises when the peer closes a TLS connection without a
    shutdown: an in-memory handshake whose incoming side hits EOF. No socket is opened."""
    incoming, outgoing = ssl.MemoryBIO(), ssl.MemoryBIO()
    tls = ssl.create_default_context().wrap_bio(incoming, outgoing, server_hostname="example.invalid")
    try:
        tls.do_handshake()
    except ssl.SSLWantReadError:
        pass
    incoming.write_eof()
    try:
        tls.do_handshake()
    except ssl.SSLEOFError as exc:
        return exc
    raise AssertionError("expected an SSLEOFError")


class _Body:
    def __init__(self, fail=None, body=b'{"choices": [{"message": {"content": "ok"}}]}'):
        self.fail, self.body = fail, body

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
        return iter([b'data: {"choices":[{"delta":{"content":"ok"}}]}\n', b"data: [DONE]\n"])


def _answers(monkeypatch, *responses):
    """Fake `urlopen`: each call takes the next response (an exception is raised)."""
    queue = list(responses)

    def urlopen(request, timeout=None):
        item = queue.pop(0) if queue else _Body()
        if isinstance(item, BaseException):
            raise item
        return item

    monkeypatch.setattr(urllib.request, "urlopen", urlopen)
    monkeypatch.setattr(oc.time, "sleep", lambda s: None)


def _client() -> oc.OpenAICompatibleChatModel:
    return oc.OpenAICompatibleChatModel(InferenceSettings(model="m"))


@providers_finding(1)
def test_raw_tls_drop_is_a_connection_failure():
    """DR-078.c2 — `AutoSE.Providers.Network.raw_ssl_eof_not_a_connection_failure`."""
    assert oc._is_connection_failure(_real_ssl_eof())


@providers_finding(1)
def test_tls_drop_while_reading_is_retried(monkeypatch):
    """DR-078.c3 — `AutoSE.Providers.Network.dropped_tls_stream_does_not_fall_back`."""
    _answers(monkeypatch, _Body(fail=_real_ssl_eof()), _Body())
    assert _client().complete([{"role": "user", "content": "q"}]).content == "ok"


@providers_finding(1)
def test_tls_drop_mid_stream_falls_back(monkeypatch):
    """DR-078.c3 — `AutoSE.Providers.Network.dropped_tls_stream_does_not_fall_back`."""
    _answers(monkeypatch, _Body(fail=_real_ssl_eof()), _Body())
    chunks = list(_client().stream([{"role": "user", "content": "q"}]))
    assert chunks[-1].result.content == "ok"


@providers_finding(2)
@pytest.mark.parametrize("error", [http.client.IncompleteRead(b"ab", 10),
                                   http.client.BadStatusLine("garbage")])
def test_no_network_error_escapes(monkeypatch, error):
    """DR-082.c8 — `AutoSE.Providers.Network.protocol_error_escapes`."""
    _answers(monkeypatch, *[_Body(fail=error)] * 20)
    with pytest.raises(InferenceError):
        _client().complete([{"role": "user", "content": "q"}])


GROQ_TPM = json.dumps({"error": {
    "message": "Request too large for model `llama-3.3-70b-versatile` in organization `org` "
               "service tier `on_demand` on tokens per minute (TPM): Limit 6000, Requested 9000, "
               "please reduce your message size and try again.",
    "type": "tokens", "code": "rate_limit_exceeded"}}).encode()


@providers_finding(3)
def test_tpm_rate_limit_is_not_an_overflow():
    """DR-079.c7 — `AutoSE.Providers.Network.tpm_rate_limit_read_as_overflow`."""
    exc = urllib.error.HTTPError("http://x", 413, "", {}, io.BytesIO(GROQ_TPM))  # type: ignore[arg-type]
    try:
        oc.OpenAICompatibleChatModel._raise_for_http_error(exc)
    except ProviderContextLengthError:
        pytest.fail("a tokens-per-minute rate limit was read as a context overflow")


@providers_finding(4)
def test_configured_endpoint_is_not_replaced_by_discovery(monkeypatch):
    """DR-015.c6, c7 — `AutoSE.Providers.Config.discovery_overrides_configured_address`,
    `explicit_address_still_probed`."""
    local = DetectedRuntime(provider="ollama", base_url="http://localhost:11434/v1",
                            reachable=True, models=(ModelInfo(name="qwen3:8b"),))
    probed = []
    monkeypatch.setattr(session_module, "discover_local_runtimes",
                        lambda **_: probed.append(1) or (local,))
    configured = InferenceSettings(base_url="http://gpu-box:8000/v1", provider="vllm")
    setup = session_module.setup_from_config(AutoSEConfig(inference=configured))
    assert (setup.inference.provider, setup.inference.base_url) == (
        "vllm", "http://gpu-box:8000/v1")
    assert not probed


@providers_finding(5)
def test_every_prompt_has_a_name():
    """DR-021.c1 — `AutoSE.Providers.Config.summary_prompt_has_no_name`."""
    assert any("summar" in name for name in KNOWN_PROMPT_NAMES)


@providers_finding(6)
@pytest.mark.parametrize("section", [{"craft": {"max_tool_rounds": True}},
                                     {"craft": {"max_tool_rounds": 2.7}},
                                     {"classifier": {"reasoning_effort": ["low"]}}])
def test_badly_typed_override_is_refused(section):
    """DR-021.c6 — `AutoSE.Providers.Config.badly_typed_override_accepted`."""
    with pytest.raises(ConfigurationError):
        Tuning.from_mapping(section)
