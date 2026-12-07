"""How Ollama's native client handles a failed request (DR-078, DR-079, DR-082, #13).

`OllamaChatModel` inherits `complete` (and so the retried `_post`) from the
OpenAI-compatible client but has its own `stream`. These check that its stream
handles failures the same way: a rate limit, a gateway error, a dropped
connection or an HTTP protocol error falls back to the retried non-streaming
request; anything else ends with AutoSE's own error; and only a refused request can be a context overflow.
"""

from __future__ import annotations

import http.client
import io
import json
import urllib.error

import pytest

from logic.errors import (
    InferenceError,
    InferenceTimeoutError,
    MalformedToolCallError,
    ProviderContextLengthError,
)
from logic.inference.ollama_chat import OllamaChatModel
from logic.inference.openai_compatible import OpenAICompatibleChatModel
from logic.inference.settings import InferenceSettings

_ANSWER = json.dumps({"message": {"role": "assistant", "content": "ok"}, "done": True}).encode()


class _Response(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


class _StreamThenRaise(_Response):
    """An NDJSON stream that sends one chunk and then raises *error*."""

    def __init__(self, error: BaseException) -> None:
        super().__init__(b"")
        self._error = error

    def __iter__(self):
        yield b'{"message": {"content": "Hel"}, "done": false}\n'
        raise self._error


def _http_error(code: int, body: str) -> urllib.error.HTTPError:
    return urllib.error.HTTPError(
        "http://127.0.0.1:11434/api/chat", code, "", {}, io.BytesIO(body.encode())  # type: ignore[arg-type]
    )


def _model() -> OllamaChatModel:
    return OllamaChatModel(
        InferenceSettings(provider="ollama", base_url="http://127.0.0.1:11434/v1", model="m")
    )


def _network(monkeypatch, *first, answer: bytes = _ANSWER):
    """`urlopen` raising or returning each of *first* in turn, then answering."""
    calls: list[int] = []

    def urlopen(request, timeout=None):
        calls.append(1)
        if len(calls) <= len(first):
            item = first[len(calls) - 1]
            if isinstance(item, BaseException):
                raise item
            return item
        return _Response(answer)

    monkeypatch.setattr("urllib.request.urlopen", urlopen)
    return calls


def _stream(model):
    return list(model.stream([{"role": "user", "content": "hi"}]))


@pytest.mark.parametrize("code", [429, 502, 503, 504])
def test_a_rate_limit_or_gateway_error_on_the_stream_is_retried(monkeypatch, code):
    """#13: a 429 "rate limit exceeded" was read as a context overflow and ended the run."""
    calls = _network(monkeypatch, _http_error(code, '{"error": "rate limit exceeded"}'))
    assert _stream(_model())[-1].result.content == "ok"
    assert len(calls) == 2


@pytest.mark.parametrize("error", [
    ConnectionResetError(104, "Connection reset by peer"),
    http.client.IncompleteRead(b"ab", 10),
], ids=["reset", "incomplete-read"])
def test_a_dropped_stream_falls_back_to_the_retried_request(monkeypatch, error):
    """DR-078, DR-082: a connection dropped part-way through the stream."""
    calls = _network(monkeypatch, _StreamThenRaise(error))
    chunks = _stream(_model())
    assert chunks[0].content == "Hel"
    assert chunks[-1].result.content == "ok"
    assert len(calls) == 2


@pytest.mark.parametrize("error", [
    http.client.BadStatusLine("garbage"),
    OSError(5, "Input/output error"),
    ConnectionRefusedError(111, "Connection refused"),
], ids=["bad-status", "eio", "refused-never-reached"])
def test_any_other_network_error_ends_with_autose_s_own_error(monkeypatch, error):
    """DR-082: no network error escapes as a traceback. A refused connection
    before the endpoint ever answered is retried, and then reported."""
    _network(monkeypatch, *[error] * 20)
    with pytest.raises(InferenceTimeoutError):
        _stream(_model())


def test_a_refused_request_naming_the_context_is_still_an_overflow(monkeypatch):
    _network(monkeypatch, _http_error(400, '{"error": "input length exceeds the context length"}'))
    with pytest.raises(ProviderContextLengthError):
        _stream(_model())


@pytest.mark.parametrize("code", [401, 403, 500])
def test_auth_and_server_errors_are_never_an_overflow(monkeypatch, code):
    """DR-079.c1: whatever the body says."""
    _network(monkeypatch, *[_http_error(code, '{"error": "context length exceeded"}')] * 20)
    with pytest.raises(InferenceError) as raised:
        _stream(_model())
    assert not isinstance(raised.value, ProviderContextLengthError)


def test_a_tool_call_ollama_could_not_parse_is_recognised_at_any_status(monkeypatch):
    """DR-039: Ollama answers its parser's failure with a 500."""
    _network(monkeypatch, _http_error(500, '{"error": "error parsing tool call: XML syntax error"}'))
    with pytest.raises(MalformedToolCallError):
        _stream(_model())


def test_an_error_inside_the_stream_naming_the_context_is_an_overflow(monkeypatch):
    """An error Ollama sends inside a stream has no status; its text decides."""
    _network(monkeypatch, _Response(b'{"error": "context window exceeded"}\n'))
    with pytest.raises(ProviderContextLengthError):
        _stream(_model())


@pytest.mark.parametrize("client", ["ollama", "openai-compatible"])
def test_a_one_off_protocol_error_on_a_stream_is_recovered_from(monkeypatch, client):
    """DR-082: a garbled status line once falls back to the retried request,
    which answers; only a repeat ends the run (with AutoSE's own error)."""
    if client == "ollama":
        model, answer = _model(), _ANSWER
    else:
        model = OpenAICompatibleChatModel(InferenceSettings(model="m"))
        answer = json.dumps({"choices": [{"message": {"content": "ok"}}]}).encode()
    calls = _network(monkeypatch, http.client.BadStatusLine("garbage"), answer=answer)
    assert _stream(model)[-1].result.content == "ok"
    assert len(calls) == 2
