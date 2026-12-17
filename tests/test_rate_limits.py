"""A rate limit that is not a 429 is not read as a context overflow (DR-079, #43, #173).

* Groq refuses a request over its tokens-per-minute budget with 413 and
  ``"code": "rate_limit_exceeded"``: that is its own error, naming the limit,
  on both clients and both paths, and it is not retried.
* Ollama's ``{"error": "rate limit exceeded"}`` inside a stream is retried like
  a 429: the stream falls back to the non-streaming request, which waits.
"""

from __future__ import annotations

import io
import json
import urllib.error

import pytest

from logic.errors import (
    InferenceError,
    MalformedToolCallError,
    ProviderContextLengthError,
    ProviderRateLimitError,
)
from logic.inference.ollama_chat import OllamaChatModel
from logic.inference.openai_compatible import OpenAICompatibleChatModel
from logic.inference.settings import InferenceSettings

#: Groq's body for a request over its per-minute budget.
GROQ_TPM = json.dumps({"error": {
    "message": "Request too large for model `llama-3.3-70b-versatile` on tokens per minute "
               "(TPM): Limit 6000, Requested 9000, please reduce your message size and try again.",
    "type": "tokens", "code": "rate_limit_exceeded"}})


class _Response(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


def _http_error(code: int, body: str) -> urllib.error.HTTPError:
    return urllib.error.HTTPError("http://backend.test/v1", code, "err", {},
                                  io.BytesIO(body.encode()))


def _openai(**overrides) -> OpenAICompatibleChatModel:
    fields = {"base_url": "http://backend.test/v1", "model": "m", "provider": "vllm"}
    return OpenAICompatibleChatModel(InferenceSettings(**{**fields, **overrides}))


def _ollama(**overrides) -> OllamaChatModel:
    fields = {"base_url": "http://127.0.0.1:11434/v1", "model": "m", "provider": "ollama"}
    return OllamaChatModel(InferenceSettings(**{**fields, **overrides}))


def _serve(monkeypatch, replies: list) -> list:
    """Answer each request with the next reply (an exception is raised); return the requests."""
    sent: list = []

    def urlopen(request, timeout=None):
        sent.append(json.loads(request.data))
        reply = replies[min(len(sent), len(replies)) - 1]
        if isinstance(reply, BaseException):
            raise reply
        return _Response(reply)

    monkeypatch.setattr("urllib.request.urlopen", urlopen)
    return sent


def _run(model, streaming: bool):
    messages = [{"role": "user", "content": "x"}]
    return list(model.stream(messages))[-1].result if streaming else model.complete(messages)


# -- the 413 per-minute limit ------------------------------------------------------------------------


@pytest.mark.parametrize("streaming", [True, False])
@pytest.mark.parametrize("client", [_openai, _ollama])
def test_a_413_rate_limit_is_its_own_error_and_not_retried(monkeypatch, client, streaming):
    sent = _serve(monkeypatch, [_http_error(413, GROQ_TPM)])
    with pytest.raises(ProviderRateLimitError) as excinfo:
        _run(client(), streaming)
    assert not isinstance(excinfo.value, ProviderContextLengthError)
    message = str(excinfo.value)
    assert "per-minute token limit" in message and "Send less" in message
    assert "raise the limit" in message and "Limit 6000, Requested 9000" in message
    assert len(sent) == 1


@pytest.mark.parametrize("field", ["code", "type"])
def test_the_rate_limit_code_is_read_from_either_field_and_either_shape(field):
    for body in ({"error": {field: "rate_limit_exceeded", "message": "m"}},
                 {field: "rate_limit_exceeded", "message": "m"}):
        with pytest.raises(ProviderRateLimitError):
            OpenAICompatibleChatModel._raise_for_http_error(_http_error(413, json.dumps(body)))


@pytest.mark.parametrize("code, body", [
    (413, '{"error": {"message": "Request too large: maximum context length is 8192 tokens"}}'),
    (400, json.dumps({"error": {"message": "too many tokens", "code": "rate_limit_exceeded"}})),
    (413, "tokens per minute exceeded, rate_limit_exceeded"),
])
def test_only_a_413_marked_as_a_rate_limit_is_one(code, body):
    """A real overflow under 413, the code under another status, or the words in prose: as before."""
    with pytest.raises(ProviderContextLengthError):
        OpenAICompatibleChatModel._raise_for_http_error(_http_error(code, body))


def test_a_429_is_still_retried(monkeypatch):
    ok = json.dumps({"choices": [{"message": {"content": "ok"}}]}).encode()
    sent = _serve(monkeypatch, [_http_error(429, GROQ_TPM), ok])
    assert _run(_openai(), streaming=False).content == "ok"
    assert len(sent) == 2


# -- Ollama's in-stream rate limit -------------------------------------------------------------------


def _ndjson(*lines: dict) -> bytes:
    return "\n".join(json.dumps(line) for line in lines).encode()


_OK = json.dumps({"message": {"content": "done"}, "done": True, "done_reason": "stop"}).encode()


def test_ollama_s_in_stream_rate_limit_is_retried_like_a_429(monkeypatch):
    sent = _serve(monkeypatch, [
        _ndjson({"error": "rate limit exceeded"}),
        _http_error(429, '{"error": "rate limit exceeded"}'),
        _OK,
    ])
    chunks = list(_ollama().stream([{"role": "user", "content": "x"}]))
    assert chunks[-1].result.content == "done"
    assert [body["stream"] for body in sent] == [True, False, False]


def test_ollama_s_in_stream_overflow_is_still_an_overflow(monkeypatch):
    _serve(monkeypatch, [_ndjson({"error": "context length exceeded"})])
    with pytest.raises(ProviderContextLengthError):
        list(_ollama().stream([{"role": "user", "content": "x"}]))


def test_any_other_in_stream_error_still_ends_the_run(monkeypatch):
    _serve(monkeypatch, [_ndjson({"error": "model crashed"})])
    with pytest.raises(InferenceError) as excinfo:
        list(_ollama().stream([{"role": "user", "content": "x"}]))
    assert not isinstance(excinfo.value, ProviderContextLengthError)


@pytest.mark.parametrize("streaming", [True, False])
@pytest.mark.parametrize("client", [_openai, _ollama])
def test_a_413_body_too_deep_to_parse_is_still_an_autose_error(monkeypatch, client, streaming):
    """`json.loads` raises `RecursionError` on deep nesting: the body is then read as text."""
    _serve(monkeypatch, [_http_error(413, "[" * 100_000)])
    with pytest.raises(InferenceError):
        _run(client(), streaming)


def test_ollama_still_reads_a_tool_call_parse_error_first_under_413():
    """DR-039: a tool call Ollama could not parse is recognised at any status, 413 included."""
    body = json.dumps({"error": {"code": "rate_limit_exceeded", "message": "error parsing tool call"}})
    with pytest.raises(MalformedToolCallError):
        OllamaChatModel._raise_for_http_error(_http_error(413, body))
