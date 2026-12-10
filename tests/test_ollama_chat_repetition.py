"""Ollama's native reader stops a reply that keeps repeating itself (DR-084, #69).

`OllamaChatModel` has its own `stream` (NDJSON from `/api/chat`), and before #69
it never ran the repetition check the OpenAI-compatible stream runs. Both now
share one check (`_RepetitionCheck`), so these compare the two readers on the
same replies.
"""

from __future__ import annotations

import io
import json
from pathlib import Path

import pytest

from logic.errors import MalformedToolCallError
from logic.inference.ollama_chat import OllamaChatModel
from logic.inference.openai_compatible import OpenAICompatibleChatModel
from logic.inference.settings import InferenceSettings


class _Response(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


def _ollama() -> OllamaChatModel:
    return OllamaChatModel(
        InferenceSettings(base_url="http://127.0.0.1:11434/v1", model="m", provider="ollama")
    )


def _openai() -> OpenAICompatibleChatModel:
    return OpenAICompatibleChatModel(
        InferenceSettings(base_url="http://127.0.0.1:8000/v1", model="m", provider="vllm")
    )


def _ndjson(messages: list[dict]) -> bytes:
    lines = [{"message": m, "done": False} for m in messages]
    lines.append({"message": {}, "done": True, "done_reason": "stop"})
    return "\n".join(json.dumps(line) for line in lines).encode("utf-8")


def _sse(deltas: list[dict]) -> bytes:
    events = [{"choices": [{"delta": d}]} for d in deltas]
    return "".join(f"data: {json.dumps(e)}\n\n" for e in events).encode() + b"data: [DONE]\n\n"


def _serve(monkeypatch, body: bytes) -> None:
    monkeypatch.setattr("urllib.request.urlopen", lambda request, timeout=None: _Response(body))


def _content_seen(model, monkeypatch, body: bytes) -> tuple[str, Exception | None]:
    """The text a reader yielded before it ended, and the error it ended with, if any."""
    _serve(monkeypatch, body)
    seen: list[str] = []
    try:
        for chunk in model.stream([{"role": "user", "content": "x"}]):
            seen.append(chunk.content)
    except MalformedToolCallError as exc:
        return "".join(seen), exc
    return "".join(seen), None


#: One line written over and over, a counter the only change: the shape of a real runaway.
_RUNAWAY = [f"    check({i % 10})  # case\n" for i in range(600)]


def test_ollama_stops_a_runaway_reply_long_before_its_end(monkeypatch):
    seen, error = _content_seen(
        _ollama(), monkeypatch, _ndjson([{"content": part} for part in _RUNAWAY])
    )
    assert isinstance(error, MalformedToolCallError)
    assert "kept repeating itself" in str(error)
    assert len(seen) < 2000 < len("".join(_RUNAWAY))


def test_both_readers_stop_the_same_reply_after_the_same_text(monkeypatch):
    """One shared check: the NDJSON and the SSE reader stop at the same chunk."""
    ollama_seen, ollama_error = _content_seen(
        _ollama(), monkeypatch, _ndjson([{"content": part} for part in _RUNAWAY])
    )
    openai_seen, openai_error = _content_seen(
        _openai(), monkeypatch, _sse([{"content": part} for part in _RUNAWAY])
    )
    assert ollama_error is not None and openai_error is not None
    assert str(ollama_error) == str(openai_error)
    # The words for the person (DR-039.c9, #110) are the same on both readers too.
    assert getattr(ollama_error, "reason", None) == "it kept repeating itself"
    assert getattr(openai_error, "reason", None) == "it kept repeating itself"
    assert ollama_seen == openai_seen


def test_ollama_stops_a_tool_call_whose_arguments_repeat(monkeypatch):
    """Tool arguments count, as on the SSE reader: Ollama sends a call whole."""
    command = "".join(f"echo {i % 10} >> cases.txt\n" for i in range(400))
    call = {"function": {"name": "run_command", "arguments": {"command": command}}}
    _seen, error = _content_seen(_ollama(), monkeypatch, _ndjson([{"tool_calls": [call]}]))
    assert isinstance(error, MalformedToolCallError)


def test_ollama_keeps_a_long_ordinary_reply(monkeypatch):
    import logic.inference.openai_compatible as source_module

    code = Path(source_module.__file__).read_text(encoding="utf-8")[:12000]
    parts = [code[i : i + 40] for i in range(0, len(code), 40)]
    _serve(monkeypatch, _ndjson([{"content": part} for part in parts]))
    final = list(_ollama().stream([{"role": "user", "content": "x"}]))[-1].result
    assert final.content == code


def test_ollama_leaves_repeating_reasoning_to_the_cap(monkeypatch):
    """Reasoning is not run, so it is not checked, on either reader."""
    body = _ndjson([{"thinking": part} for part in _RUNAWAY] + [{"content": "done"}])
    _serve(monkeypatch, body)
    final = list(_ollama().stream([{"role": "user", "content": "x"}]))[-1].result
    assert final.content == "done"
    assert final.reasoning == "".join(_RUNAWAY)


@pytest.mark.parametrize("reader", ["ollama", "openai"])
def test_a_short_repeated_reply_is_too_short_to_judge(monkeypatch, reader):
    """Under 1,500 characters nothing is stopped, however repetitive (DR-084.c3)."""
    parts = ["ok\n"] * 400  # 1,200 characters
    if reader == "ollama":
        seen, error = _content_seen(_ollama(), monkeypatch, _ndjson([{"content": p} for p in parts]))
    else:
        seen, error = _content_seen(_openai(), monkeypatch, _sse([{"content": p} for p in parts]))
    assert error is None and seen == "".join(parts)
