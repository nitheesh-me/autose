"""The Lean model of Ollama's client and the Python agree on generated inputs.

DR-079 (Ollama's stream fails as the OpenAI-compatible one does; a rate limit inside the stream
is retried like a 429) and DR-059 (`loaded_window` asks `/api/ps` alone). The network is faked
with `mock.patch("urllib.request.urlopen", ...)`: no test opens a socket. The exception fakes and
the attempt strategies are `test_differential_providers.py`'s.
"""

from __future__ import annotations

import json
import urllib.error
from unittest import mock

import pytest

pytest.importorskip("hypothesis")
from hypothesis import given
from hypothesis import strategies as st

from logic.errors import (
    InferenceError,
    InferenceTimeoutError,
    MalformedToolCallError,
    ProviderContextLengthError,
    ProviderRateLimitError,
)
from logic.inference import openai_compatible as oc
from logic.inference.ollama import OllamaCatalog
from logic.inference.ollama_chat import OllamaChatModel
from logic.inference.settings import InferenceSettings

from .conftest import mirrors
from .test_differential_providers import (
    MESSAGES,
    PSETTINGS,
    _failure_exc,
    _Response,
    _source_delays,
    os_errors,
)

ROOT = "http://127.0.0.1:1"
#: Words an error body holds: Ollama's tool-call, context and rate-limit hints, and one that is
#: none. "rate_limit_exceeded" stands for a JSON body whose `code` is `rate_limit_exceeded` (#43).
WORDS = ["context", "num_ctx", "exceed", "rate limit", "tool call", "token", "nope"]
HINTS = st.lists(st.sampled_from([*WORDS, "rate_limit_exceeded"]), max_size=3, unique=True).map(
    lambda h: h + (["exceed"] if "rate_limit_exceeded" in h and "exceed" not in h else []))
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
#: The streaming request can also send an `{"error": ...}` line once it is connected.
ERROR_LINE = st.builds(lambda h: {"phase": "error_line", "hints": h},
                       st.lists(st.sampled_from(WORDS), max_size=3, unique=True))
FIRST = st.one_of(ATTEMPT, ERROR_LINE)

REPLY = json.dumps({"message": {"content": "x"}, "done": True}).encode()
NDJSON = [b'{"message": {"content": "x"}}\n', b'{"done": true, "done_reason": "stop"}\n']


def _network(attempts: list[dict]):
    """A fake `urlopen` answering each `/api/chat` call from *attempts*, then `ok`."""
    calls: list[str] = []

    def urlopen(request, timeout=None):
        a = attempts[len(calls)] if len(calls) < len(attempts) else {"phase": "ok"}
        calls.append(request.full_url)
        if a["phase"] == "ok":
            return _Response(body=REPLY, lines=NDJSON)
        if a["phase"] == "error_line":
            text = " ".join(a["hints"]) or "error"
            return _Response(body=REPLY, lines=[json.dumps({"error": text}).encode() + b"\n"])
        f = a["failure"]
        if a["phase"] == "open":
            raise _failure_exc(f)
        if f["kind"] == "bad_json":
            return _Response(body=b"not json", lines=[b"not json\n"])
        return _Response(fail=_failure_exc(f))

    return urlopen, calls


def _ending(call) -> str | None:
    try:
        call()
    except ProviderContextLengthError:
        return "overflow"
    except ProviderRateLimitError:
        return "per_minute"
    except MalformedToolCallError:
        return "malformed_tool_call"
    except InferenceTimeoutError:
        return "unreachable"
    except InferenceError:
        return "inference"
    except Exception:
        return "crash"
    return None


def _run(attempts, reached, call):
    urlopen, calls = _network(attempts)
    sleeps: list[float] = []
    client = OllamaChatModel(InferenceSettings(model="m", base_url=f"{ROOT}/v1", provider="ollama"))
    client._reached = reached
    with mock.patch("urllib.request.urlopen", urlopen), \
            mock.patch.object(oc, "_TRANSIENT_RETRY_DELAYS", _source_delays()), \
            mock.patch.object(oc.time, "sleep", sleeps.append):
        result = _ending(lambda: call(client))
    assert all(url == f"{ROOT}/api/chat" for url in calls)
    return result, sleeps, len(calls)


@mirrors("logic.inference.ollama_chat.OllamaChatModel._raise_for_http_error")
@PSETTINGS
@given(attempts=st.lists(ATTEMPT, max_size=16), reached=st.booleans())
def test_ollama_post(model, attempts, reached):
    result, sleeps, n = _run(attempts, reached,
                             lambda c: c.complete([{"role": "user", "content": "q"}]))
    assert model("ollama_post", attempts=attempts, reached=reached) == {
        "result": result, "sleeps": sleeps, "attempts": n}


@mirrors("logic.inference.ollama_chat.OllamaChatModel.stream")
@mirrors("logic.inference.ollama_chat._RateLimitedInStream")
@PSETTINGS
@given(first=FIRST, attempts=st.lists(ATTEMPT, max_size=15), reached=st.booleans())
def test_ollama_stream(model, first, attempts, reached):
    result, _, _ = _run([first, *attempts], reached,
                        lambda c: list(c.stream([{"role": "user", "content": "q"}])))
    assert model("ollama_stream", first=first, attempts=attempts, reached=reached) == result


def test_ollama_in_stream_rate_limit_is_retried(model):
    """DR-079.c11 on the example #43 names: "rate limit exceeded" in the stream, then a 429 on
    the retried request, then a reply. The run waits once and goes on."""
    first = {"phase": "error_line", "hints": ["rate limit", "exceed"]}
    attempts = [{"phase": "open", "failure": {"kind": "http", "code": 429, "hints": ["rate limit"]}}]
    result, sleeps, n = _run([first, *attempts], True,
                             lambda c: list(c.stream([{"role": "user", "content": "q"}])))
    assert (result, sleeps, n) == (None, [5], 3)
    assert model("ollama_stream", first=first, attempts=attempts, reached=True) is None


ENTRY_NAMES = st.sampled_from([None, "", "qwen3", "qwen3:latest", "qwen3:8b", "llama3"])
ENTRY = st.fixed_dictionaries({
    "name": ENTRY_NAMES,
    "model": ENTRY_NAMES,
    "length": st.one_of(st.none(), st.integers(-2, 9000)),
    "size": st.one_of(st.none(), st.integers(-1, 100)),
    "vram": st.one_of(st.none(), st.integers(-5, 120), st.just("lots")),
})
#: What `/api/ps` answers: its entries, or `unreachable`, or a payload whose `models` is no list.
PS = st.one_of(st.lists(ENTRY, max_size=5), st.sampled_from(["unreachable", "no_list"]))


@mirrors("logic.inference.ollama.OllamaCatalog.loaded_window")
@mirrors("logic.inference.ollama.OllamaCatalog._loaded")
@PSETTINGS
@given(ps=PS, name=st.sampled_from(["qwen3", "qwen3:latest", "qwen3:8b", "llama3", "llama3:8b", ""]))
def test_ollama_loaded_window(model, ps, name):
    requested: list[str] = []

    def urlopen(request, timeout=None):
        requested.append(request.full_url)
        if ps == "unreachable":
            raise urllib.error.URLError(ConnectionRefusedError(111, "Connection refused"))
        if ps == "no_list":
            return _Response(body=json.dumps({"models": None}).encode())
        entries = [{k: v for k, v in e.items() if v is not None} for e in ps]
        for e in entries:
            if "length" in e:
                e["context_length"] = e.pop("length")
            if "vram" in e:
                e["size_vram"] = e.pop("vram")
        return _Response(body=json.dumps({"models": entries}).encode())

    catalog = OllamaCatalog(InferenceSettings(model="m", base_url=f"{ROOT}/v1", provider="ollama"))
    with mock.patch("urllib.request.urlopen", urlopen):
        window = catalog.loaded_window(name)

    lean_ps = None if isinstance(ps, str) else [
        {**e, "vram": e["vram"] if isinstance(e["vram"], int) else None} for e in ps]
    got = model("ollama_loaded_window", ps=lean_ps, name=name)
    assert got["paths"] == [url.removeprefix(ROOT) for url in requested] == ["/api/ps"]
    if window is None:
        assert got["window"] is None
    else:
        assert got["window"] is not None
        assert got["window"]["length"] == window.context_length
        gpu = got["window"]["gpu"]
        assert (None if gpu is None else gpu[0] / gpu[1]) == window.gpu_fraction
