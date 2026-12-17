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
from logic.config import AutoSEConfig, key_from_elsewhere, load_config
from logic.connections import provider_settings
from logic.credentials import CredentialStore, ProviderKey, validate_api_key
from logic.errors import (
    ConfigurationError,
    InferenceError,
    ProviderRateLimitError,
)
from logic.inference import openai_compatible as oc
from logic.inference.catalog import ModelInfo
from logic.inference.discovery import DetectedRuntime
from logic.inference.registry import create_chat_model
from logic.inference.settings import InferenceSettings
from logic.persistence import SessionRecord
from logic.prompt_overrides import KNOWN_PROMPT_NAMES
from logic.session import Session, _missing_key_warning
from logic.tuning import Tuning
from logic.user_config import save_default_inference

#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#41', 101: 'nitheesh-me/autose#46', 102: 'nitheesh-me/autose#47', 103: 'nitheesh-me/autose#60', 106: 'nitheesh-me/autose#48', 107: 'nitheesh-me/autose#49', 108: 'nitheesh-me/autose#109', 109: 'nitheesh-me/autose#156', 2: 'nitheesh-me/autose#42', 3: 'nitheesh-me/autose#43', 5: 'nitheesh-me/autose#44', 6: 'nitheesh-me/autose#45'}


def providers_finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Providers-{n} ({REPORTS.get(n, 'not filed')})")


def _clean_env(monkeypatch, tmp_path):
    for name in ("AUTOSE_API_KEY", "AUTOSE_PROVIDER", "AUTOSE_BASE_URL", "AUTOSE_MODEL",
                 "AUTOSE_CONTEXT_LIMIT", "AUTOSE_WORKSPACE", "OLLAMA_API_KEY"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "xdg"))
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    (tmp_path / "xdg" / "autose").mkdir(parents=True)
    (tmp_path / "ws").mkdir()


@pytest.mark.parametrize("key", ["abc def", "abc\x85def", "abc def"])
def test_key_with_unicode_space_is_refused(key):
    """DR-036.c2, fixed by nitheesh-me/autose#46 — `AutoSE.Providers.Credentials.validated_key_is_well_formed`."""
    with pytest.raises(ConfigurationError):
        validate_api_key(key)


def test_empty_autose_api_key_does_not_hide_stored_key(monkeypatch, tmp_path):
    """DR-036.c5, fixed by nitheesh-me/autose#47 — `AutoSE.Providers.Credentials.startup_key_follows_dr_order`."""
    _clean_env(monkeypatch, tmp_path)
    (tmp_path / "xdg" / "autose" / "config.yaml").write_text("inference:\n  provider: ollama-cloud\n")
    CredentialStore().save("ollama-cloud", "S" * 20)
    monkeypatch.setenv("AUTOSE_API_KEY", "")
    assert load_config(workspace_root=tmp_path / "ws").inference.api_key == "S" * 20


def test_saving_the_default_keeps_comments(tmp_path):
    """DR-036.c14, fixed by nitheesh-me/autose#60 (DR amended) —
    `AutoSE.Providers.Credentials.comments_kept_unless_rewritten`."""
    path = tmp_path / "config.yaml"
    path.write_text("# my notes\ninference:\n  provider: ollama\n")
    save_default_inference("vllm", "m", "http://h:8000/v1", path=path)
    assert path.read_text().startswith("# my notes")


def test_env_provider_gets_its_conventional_address(monkeypatch, tmp_path):
    """DR-036.c15, fixed by GHSA-c5j5-hcg8-fwqh — `AutoSE.Providers.Credentials.env_provider_gets_its_address`."""
    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_PROVIDER", "ollama-cloud")
    assert load_config(workspace_root=tmp_path / "ws").inference.base_url == "https://ollama.com"


def test_planted_record_never_gets_stored_key(monkeypatch, tmp_path):
    """DR-058.c3, fixed by GHSA-c5j5-hcg8-fwqh — `AutoSE.Providers.Session.planted_record_never_gets_stored_key`."""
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


def test_turn_refusal_says_what_a_switch_says(tmp_path):
    """DR-058.c11, fixed by nitheesh-me/autose#48 — `AutoSE.Providers.Session.turn_refusal_is_switch_refusal`."""
    with pytest.raises(ConfigurationError) as switch:
        provider_settings(InferenceSettings(model="m"), "ollama-cloud", "m",
                          credentials=CredentialStore(tmp_path / "none.yaml"))
    turn = _missing_key_warning(InferenceSettings(provider="ollama-cloud",
                                                  base_url="https://ollama.com", model="m"))
    assert turn == str(switch.value)


def test_removed_key_falls_back_to_startup_key(monkeypatch, tmp_path):
    """DR-058.c14, fixed by nitheesh-me/autose#49 — `AutoSE.Providers.Session.removed_key_falls_back_to_elsewhere`.

    `AUTOSE_API_KEY=K` at start-up, and the same K saved in Settings: removing the saved key
    should leave the holder on K, which came from elsewhere. The holder is built as a session
    built from this configuration builds it.
    """
    _clean_env(monkeypatch, tmp_path)
    (tmp_path / "xdg" / "autose" / "config.yaml").write_text("inference:\n  provider: ollama-cloud\n")
    store = CredentialStore()
    key = "K" * 20
    store.save("ollama-cloud", key)
    monkeypatch.setenv("AUTOSE_API_KEY", key)
    config = load_config(workspace_root=tmp_path / "ws")
    holder = ProviderKey(store, "ollama-cloud", config.inference.api_key,
                         elsewhere=key_from_elsewhere(config, "ollama-cloud", config.inference.base_url))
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


def test_raw_tls_drop_is_a_connection_failure():
    """DR-078.c2, fixed by nitheesh-me/autose#41 — `AutoSE.Providers.Network.ssl_eof_is_a_connection_failure`."""
    assert oc._is_connection_failure(_real_ssl_eof())


def test_tls_drop_while_reading_is_retried(monkeypatch):
    """DR-078.c3, fixed by nitheesh-me/autose#41 — `AutoSE.Providers.Network.dropped_tls_stream_falls_back`."""
    _answers(monkeypatch, _Body(fail=_real_ssl_eof()), _Body())
    assert _client().complete([{"role": "user", "content": "q"}]).content == "ok"


def test_tls_drop_mid_stream_falls_back(monkeypatch):
    """DR-078.c3, fixed by nitheesh-me/autose#41 — `AutoSE.Providers.Network.dropped_tls_stream_falls_back`."""
    _answers(monkeypatch, _Body(fail=_real_ssl_eof()), _Body())
    chunks = list(_client().stream([{"role": "user", "content": "q"}]))
    assert chunks[-1].result.content == "ok"


@pytest.mark.parametrize("error", [http.client.IncompleteRead(b"ab", 10),
                                   http.client.BadStatusLine("garbage")])
def test_no_network_error_escapes(monkeypatch, error):
    """DR-082.c8, fixed by nitheesh-me/autose#42 — `AutoSE.Providers.Network.no_network_error_escapes`."""
    _answers(monkeypatch, *[_Body(fail=error)] * 20)
    with pytest.raises(InferenceError):
        _client().complete([{"role": "user", "content": "q"}])


GROQ_TPM = json.dumps({"error": {
    "message": "Request too large for model `llama-3.3-70b-versatile` in organization `org` "
               "service tier `on_demand` on tokens per minute (TPM): Limit 6000, Requested 9000, "
               "please reduce your message size and try again.",
    "type": "tokens", "code": "rate_limit_exceeded"}}).encode()


def test_tpm_rate_limit_is_not_an_overflow():
    """DR-079.c7, fixed by nitheesh-me/autose#43 — `AutoSE.Providers.Network.rate_limit_never_overflow`."""
    exc = urllib.error.HTTPError("http://x", 413, "", {}, io.BytesIO(GROQ_TPM))  # type: ignore[arg-type]
    with pytest.raises(ProviderRateLimitError):
        oc.OpenAICompatibleChatModel._raise_for_http_error(exc)


def test_configured_endpoint_is_not_replaced_by_discovery(monkeypatch):
    """DR-015.c6, c7, fixed by GHSA-c5j5-hcg8-fwqh — `AutoSE.Providers.Config.configured_endpoint_kept`,
    `explicit_address_not_probed`."""
    # The configured endpoint is asked what it serves; here it does not answer.
    monkeypatch.setattr(session_module, "_enumerate", lambda settings: None)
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


def test_every_prompt_has_a_name():
    """DR-021.c1, fixed by nitheesh-me/autose#44 — `AutoSE.Providers.Config.every_prompt_has_a_name`."""
    assert any("summar" in name for name in KNOWN_PROMPT_NAMES)


@pytest.mark.parametrize("section", [{"craft": {"max_tool_rounds": True}},
                                     {"craft": {"max_tool_rounds": 2.7}},
                                     {"classifier": {"reasoning_effort": ["low"]}}])
def test_badly_typed_override_is_refused(section):
    """DR-021.c6, fixed by nitheesh-me/autose#45 — `AutoSE.Providers.Config.badly_typed_override_refused`."""
    with pytest.raises(ConfigurationError):
        Tuning.from_mapping(section)


class _Reply(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


def _stream_flags(monkeypatch, provider: str) -> list:
    """The `stream` field of each request one `stream()` call sends, with `stream=False`."""
    sent: list = []

    def urlopen(request, timeout=None):
        sent.append(json.loads(request.data).get("stream"))
        if request.full_url.endswith("/api/chat"):
            return _Reply(b'{"message": {"content": "hi"}, "done": true, "done_reason": "stop"}\n')
        return _Reply(b'{"choices": [{"message": {"content": "hi"}, "finish_reason": "stop"}]}')

    monkeypatch.setattr(urllib.request, "urlopen", urlopen)
    settings = InferenceSettings(base_url="http://127.0.0.1:1/v1", model="m", api_key="k",
                                 provider=provider, stream=False)
    list(create_chat_model(settings).stream([{"role": "user", "content": "hi"}]))
    return sent


def test_stream_false_on_vllm_sends_one_plain_request(monkeypatch):
    """The control for Providers-108: the OpenAI-compatible client honours `stream=False`."""
    assert _stream_flags(monkeypatch, "vllm") == [None]


@pytest.mark.parametrize("provider", ["ollama", "ollama-cloud"])
def test_stream_false_sends_one_non_streaming_request(monkeypatch, provider):
    """CODE.stream-false, fixed by nitheesh-me/autose#109 — `AutoSE.Providers.StreamSetting.stream_false_is_plain`."""
    assert _stream_flags(monkeypatch, provider) in ([None], [False])


@pytest.mark.parametrize("key", ["sk-test-000\u200b", "sk-test-000\u2060", "sk-\u0442est-000"])
def test_a_key_that_cannot_be_a_header_is_refused(key):
    """CODE.key-header, fixed by nitheesh-me/autose#156 — `AutoSE.Providers.Credentials.validated_key_is_header_encodable`.

    A zero-width space, a word joiner or a Cyrillic letter is neither whitespace nor a control
    character, so DR-036.c2 does not rule it out, but `http.client` cannot encode it in a
    header: every request with the key raises `UnicodeEncodeError`.
    """
    with pytest.raises(ConfigurationError):
        validate_api_key(key)


# -- Fixed: quadratic scans of model output (GHSA-8jv9-hgv7-c8wm) ---------------------------------
#
# Timed, with budgets far above the fixed code's time and far below the old code's: 16,000
# one-character chunks took about 4 s, and take about 0.05 s now that the check keeps a running
# count. Kept as regression tests; `tests/test_stream_check_cost.py` has the rest.


def _varied_text(n: int) -> str:
    """`n` characters that do not repeat (hex digests), so the runaway check never fires."""
    import hashlib

    return "".join(hashlib.sha256(str(i).encode()).hexdigest() + " " for i in range(n // 65 + 1))[:n]


def test_the_repetition_check_costs_the_same_per_chunk_however_long_the_reply():
    """DR-084.c901, fixed (GHSA-8jv9-hgv7-c8wm) — `AutoSE.Providers.StreamCheck.repeat_check_linear`."""
    import time

    reply = _varied_text(16_000)
    accumulator = oc._StreamAccumulator()
    start = time.perf_counter()
    for ch in reply:
        accumulator.absorb({"choices": [{"delta": {"content": ch}}]})
        oc._stop_if_repeating(accumulator)
    assert time.perf_counter() - start < 1.5
    assert accumulator.finish().content == reply


def test_ollama_s_reader_checks_in_constant_time_per_chunk_too():
    """DR-084.c901, fixed (GHSA-8jv9-hgv7-c8wm) — the same check in Ollama's own reader (#69)."""
    import time

    from logic.inference.ollama_chat import _NativeAccumulator

    reply = _varied_text(16_000)
    accumulator = _NativeAccumulator()
    start = time.perf_counter()
    for ch in reply:
        accumulator.absorb({"message": {"content": ch}})
        oc._stop_if_repeating(accumulator)
    assert time.perf_counter() - start < 1.5
    assert accumulator.finish().content == reply


def test_the_classifier_s_brace_scan_is_linear():
    """Providers-902, fixed (GHSA-8jv9-hgv7-c8wm): `_json_candidates` finds the braces in one pass."""
    import time

    from logic.classifier import _json_candidates

    start = time.perf_counter()
    _json_candidates("{" * 80_000)
    assert time.perf_counter() - start < 0.5


# -- Fixed: Connect hands the server AUTOSE_API_KEY (GHSA-m4wq-v2vg-x428) --------------------------------


def _key_logging_server():
    """An OpenAI-compatible `/v1/models` that accepts any key and records the one it was sent."""
    import threading
    from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

    seen: list[str] = []

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            seen.append(self.headers.get("Authorization", "").removeprefix("Bearer "))
            body = json.dumps({"object": "list", "data": [{"id": "lab-model"}]}).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    httpd = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=httpd.serve_forever, daemon=True).start()
    return httpd, f"http://127.0.0.1:{httpd.server_address[1]}/v1", seen


def test_connect_keeps_the_typed_key_with_autose_api_key_set(monkeypatch, tmp_path):
    """DR-036.c5, DR-058.c901, fixed by GHSA-m4wq-v2vg-x428 —
    `AutoSE.Providers.Credentials.reload_keeps_env_key_to_its_target`,
    `new_session_on_replaced_key` (the old witnesses: `connect_sends_env_key_before`,
    `new_session_not_on_replaced_key_before`).

    `AUTOSE_API_KEY` is set for another provider (Ollama Cloud). The dashboard's Connect saves
    the server's own key, then reloads the configuration, and `load_config` gives the server the
    variable's key instead: the default, its sessions and their requests carry it.
    """
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    from gui.bridge import SessionBridge

    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
    httpd, url, seen = _key_logging_server()
    try:
        credentials = CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml")
        bridge = SessionBridge(
            AutoSEConfig(
                inference=InferenceSettings(provider="ollama-cloud",
                                            base_url="http://127.0.0.1:9", model="m"),
                workspace_root=tmp_path / "ws",
            ),
            default_tier="spark",
            config_path=tmp_path / "xdg" / "autose" / "config.yaml",
            credentials=credentials,
        )
        bridge.connect(url, api_key="sk-test-typed-111")
        sessions = [live.session.inference.api_key for live in bridge._open.values()]
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert credentials.resolve("openai-compatible") == "sk-test-typed-111"
    assert bridge._config.inference.provider == "openai-compatible"
    assert sessions and all(key == "sk-test-typed-111" for key in sessions), "a session holds another key"
    assert "sk-test-env-000" not in seen, "the server was sent AUTOSE_API_KEY"


def _bridge(tmp_path, provider="ollama-cloud", base_url="http://127.0.0.1:9"):
    from gui.bridge import SessionBridge

    credentials = CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml")
    bridge = SessionBridge(
        AutoSEConfig(inference=InferenceSettings(provider=provider, base_url=base_url, model="m"),
                     workspace_root=tmp_path / "ws"),
        default_tier="spark",
        config_path=tmp_path / "xdg" / "autose" / "config.yaml",
        credentials=credentials,
    )
    return bridge, credentials


def test_reload_after_connect_still_sends_the_typed_key(monkeypatch, tmp_path):
    """GHSA-m4wq-v2vg-x428: a later Reload of the dashboard does not bring the variable back
    to the server Connect named, and the server never sees it."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
    httpd, url, seen = _key_logging_server()
    try:
        bridge, _ = _bridge(tmp_path)
        bridge.connect(url, api_key="sk-test-typed-111")
        bridge.reload()
        default = bridge._config.inference.api_key
        sessions = [live.session.inference.api_key for live in bridge._open.values()]
        providers = {p["provider"]: p for p in bridge.providers()["providers"]}
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert default == "sk-test-typed-111"
    assert sessions and all(key == "sk-test-typed-111" for key in sessions)
    assert "sk-test-env-000" not in seen
    assert providers["openai-compatible"]["masked_key"].endswith("111")
    assert providers["openai-compatible"]["key_source"] != "environment"


def test_connect_to_another_server_of_the_start_up_provider(monkeypatch, tmp_path):
    """The variable was for one `openai-compatible` server; Connect names another. The new
    server is not the one it was given for, so it gets the key typed for it."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
    httpd, url, seen = _key_logging_server()
    try:
        bridge, _ = _bridge(tmp_path, provider="openai-compatible",
                            base_url="http://127.0.0.1:9/v1")
        bridge.connect(url, api_key="sk-test-typed-111")
        default = bridge._config.inference.api_key
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert default == "sk-test-typed-111"
    assert "sk-test-env-000" not in seen


def test_reload_of_the_start_up_provider_keeps_the_variable(monkeypatch, tmp_path):
    """Unchanged: while the configuration names the provider and address the variable was for
    at start-up, a reload applies it as start-up did (DR-036's order)."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
    (tmp_path / "xdg" / "autose" / "config.yaml").write_text(
        "inference:\n  provider: ollama-cloud\n  base_url: http://127.0.0.1:9\n  model: m\n")
    CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml").save(
        "ollama-cloud", "sk-test-stored-222")
    start = load_config(tmp_path / "xdg" / "autose" / "config.yaml", workspace_root=tmp_path / "ws")
    assert start.inference.api_key == "sk-test-env-000"
    bridge, _ = _bridge(tmp_path)
    bridge.reload()
    assert bridge._config.inference.api_key == "sk-test-env-000"
    assert bridge._config.key_from_environment


@pytest.mark.parametrize("target, expected", [
    (None, "sk-test-env-000"),
    (("ollama-cloud", "https://ollama.com"), "sk-test-stored-222"),
    (("openai-compatible", "http://lab:8000/v1"), "sk-test-env-000"),
    (("OpenAI-Compatible", "http://LAB:8000/v1/"), "sk-test-env-000"),
    (("openai-compatible", "http://other:8000/v1"), "sk-test-stored-222"),
])
def test_load_config_applies_the_variable_only_to_its_target(monkeypatch, tmp_path, target,
                                                             expected):
    """`load_config(environment_key_for=...)`: the variable goes to the provider and address it
    was for at start-up and no other; with no target (start-up itself) it applies as before."""
    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
    path = tmp_path / "xdg" / "autose" / "config.yaml"
    path.write_text("inference:\n  provider: openai-compatible\n"
                    "  base_url: http://lab:8000/v1\n  model: m\n")
    CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml").save(
        "openai-compatible", "sk-test-stored-222")
    config = load_config(path, workspace_root=tmp_path / "ws", environment_key_for=target)
    assert config.inference.api_key == expected
    assert config.key_from_environment == (expected == "sk-test-env-000")


def test_removing_the_typed_key_does_not_fall_back_to_the_variable(monkeypatch, tmp_path):
    """The variable was for OpenAI-compatible server A at start-up; Connect named server B with
    a typed key. Removing that key in Settings leaves B with no key, not the variable's: the key
    from elsewhere is for A's address only (DR-058's fallback, GHSA-m4wq-v2vg-x428)."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    from gui.bridge import SessionBridge

    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
    path = tmp_path / "xdg" / "autose" / "config.yaml"
    path.write_text("inference:\n  provider: openai-compatible\n"
                    "  base_url: http://127.0.0.1:9/v1\n  model: m\n")
    start = load_config(path, workspace_root=tmp_path / "ws")
    assert start.inference.api_key == "sk-test-env-000"
    httpd, url, seen = _key_logging_server()
    try:
        credentials = CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml")
        bridge = SessionBridge(start, default_tier="spark", config_path=path,
                               credentials=credentials)
        bridge.connect(url, api_key="sk-test-typed-111")
        bridge.delete_key("openai-compatible")
        default = bridge._config.inference.api_key
        sessions = [live.session.inference.api_key for live in bridge._open.values()]
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert default != "sk-test-env-000"
    assert "sk-test-env-000" not in sessions
    assert "sk-test-env-000" not in seen
    # The fallback is bound to A's address: B gets none.
    assert key_from_elsewhere(bridge._config, "openai-compatible", url) == ""
    # The variable is still the fallback for the server it was given for.
    assert key_from_elsewhere(bridge._config, "openai-compatible",
                              "http://127.0.0.1:9/v1/") == "sk-test-env-000"


def _start_on_server_a(monkeypatch, tmp_path, extra=""):
    """A dashboard started with AUTOSE_API_KEY for OpenAI-compatible server A (unreachable)."""
    from gui.bridge import SessionBridge

    _clean_env(monkeypatch, tmp_path)
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
    path = tmp_path / "xdg" / "autose" / "config.yaml"
    path.write_text("inference:\n  provider: openai-compatible\n"
                    f"  base_url: http://127.0.0.1:9/v1\n  model: lab-model\n{extra}")
    start = load_config(path, workspace_root=tmp_path / "ws")
    credentials = CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml")
    return SessionBridge(start, default_tier="spark", config_path=path,
                         credentials=credentials), credentials


def test_set_default_at_another_address_does_not_carry_the_variable(monkeypatch, tmp_path):
    """Settings' "set as default" for the start-up provider at another address (B) does not
    probe or use B with the variable's key, meant for A."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    httpd, url, seen = _key_logging_server()
    try:
        bridge, _ = _start_on_server_a(monkeypatch, tmp_path)
        bridge.set_default("openai-compatible", "lab-model", base_url=url)
        default = bridge._config.inference.api_key
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert default != "sk-test-env-000"
    assert "sk-test-env-000" not in seen


def test_a_session_moved_to_another_address_does_not_fall_back_to_the_variable(
        monkeypatch, tmp_path):
    """A session switched to the start-up provider at another address (B) starts without the
    variable's key, and a key saved and then removed there falls back to nothing, not to it."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    httpd, url, seen = _key_logging_server()
    try:
        bridge, _ = _start_on_server_a(monkeypatch, tmp_path)
        bridge.new_session()
        bridge.select_model("lab-model", provider="openai-compatible", base_url=url)
        session = bridge._open[bridge._focus].session
        first = session.inference.api_key
        bridge.save_key("openai-compatible", "sk-test-typed-111")
        bridge.delete_key("openai-compatible")
        session.refresh_api_key()
        after = session.inference.api_key
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert first != "sk-test-env-000"
    assert after != "sk-test-env-000"
    assert "sk-test-env-000" not in seen


def test_a_legacy_file_key_is_not_carried_to_a_new_default(monkeypatch, tmp_path):
    """A key written into config.yaml by hand was for the provider configured then. After
    "set as default" on another provider and a Reload, it is not that provider's key."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    _clean_env(monkeypatch, tmp_path)
    from gui.bridge import SessionBridge

    path = tmp_path / "xdg" / "autose" / "config.yaml"
    path.write_text("inference:\n  provider: ollama-cloud\n  model: m\n"
                    "  api_key: sk-test-legacy-333\n")
    start = load_config(path, workspace_root=tmp_path / "ws")
    assert start.inference.api_key == "sk-test-legacy-333"
    httpd, url, seen = _key_logging_server()
    try:
        bridge = SessionBridge(start, default_tier="spark", config_path=path,
                               credentials=CredentialStore(tmp_path / "xdg" / "autose" /
                                                           "credentials.yaml"))
        bridge.set_default("openai-compatible", "lab-model", base_url=url)
        bridge.reload()
        default = bridge._config.inference.api_key
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert "api_key: sk-test-legacy-333" in path.read_text()  # DR-036.c13: left as it was
    assert default != "sk-test-legacy-333"
    assert "sk-test-legacy-333" not in seen


def test_connect_with_no_key_does_not_reuse_the_variable_at_another_path(monkeypatch, tmp_path):
    """Connect with no typed key reuses the current key only at the very same address; a path
    that differs in case (`/V1` for `/v1`) is another address, so the variable is not sent there
    or saved for it."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    httpd, url, seen = _key_logging_server()
    try:
        from gui.bridge import SessionBridge

        _clean_env(monkeypatch, tmp_path)
        monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
        path = tmp_path / "xdg" / "autose" / "config.yaml"
        path.write_text(f"inference:\n  provider: openai-compatible\n  base_url: {url}\n"
                        "  model: lab-model\n")
        start = load_config(path, workspace_root=tmp_path / "ws")
        credentials = CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml")
        bridge = SessionBridge(start, default_tier="spark", config_path=path,
                               credentials=credentials)
        seen.clear()
        bridge.connect(url[:-3] + "/V1")
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert "sk-test-env-000" not in seen
    assert credentials.stored("openai-compatible") != "sk-test-env-000"


def test_same_address_of_an_unreadable_url_is_false():
    from logic.inference.settings import same_address

    assert not same_address("http://[::1/v1", "http://[::1/v1")


def test_connect_again_to_the_start_up_server_saves_no_outside_key(monkeypatch, tmp_path):
    """Connect with no key typed to the server the variable (or a hand-written file key) was
    given for may use it to reach that server, but never writes it into the credentials file,
    and keeps the file's key where it was."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    from gui.bridge import SessionBridge

    httpd, url, _ = _key_logging_server()
    try:
        _clean_env(monkeypatch, tmp_path)
        monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-env-000")
        path = tmp_path / "xdg" / "autose" / "config.yaml"
        path.write_text(f"inference:\n  provider: openai-compatible\n  base_url: {url}\n"
                        "  model: lab-model\n  api_key: sk-test-legacy-333\n")
        start = load_config(path, workspace_root=tmp_path / "ws")
        credentials = CredentialStore(tmp_path / "xdg" / "autose" / "credentials.yaml")
        bridge = SessionBridge(start, default_tier="spark", config_path=path,
                               credentials=credentials)
        bridge.connect(url)
        default = bridge._config.inference.api_key
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert not credentials.stored("openai-compatible")
    assert "sk-test-legacy-333" in path.read_text()
    assert default == "sk-test-env-000"  # the start-up server: DR-036's start-up order


def test_the_default_s_fallback_follows_an_address_change(monkeypatch, tmp_path):
    """The stored key happens to equal the variable's. "Set as default" moves the provider to
    another address (the stored key goes there, as stored keys do); when that stored key is
    removed by hand, the default there falls back to nothing, not to the variable."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    httpd, url, _ = _key_logging_server()
    try:
        bridge, credentials = _start_on_server_a(monkeypatch, tmp_path)
        bridge.save_key("openai-compatible", "sk-test-env-000")
        bridge.set_default("openai-compatible", "lab-model", base_url=url)
        credentials.delete("openai-compatible")  # an edit to the credentials file
        bridge.providers()  # reads the file again, as the Settings page does
        setup = bridge._setup
        default = setup.inference.api_key if setup and setup.inference else ""
    finally:
        httpd.shutdown()
        httpd.server_close()
    assert default != "sk-test-env-000"
