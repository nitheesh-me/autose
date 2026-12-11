"""A streamed round and a non-streamed one agree (#23, #24, #109).

* #23: a tool call with an empty name is kept by the stream, as `complete()`
  keeps it, so the loop answers it with an unknown-tool error either way.
* #24: template markers are stripped from Ollama's `thinking` as from the
  OpenAI-compatible reasoning fields, from a non-streamed reply as from a
  streamed one, and a marker that opens at the end of an over-long fragment is
  still caught.
* #109: `inference.stream: false` sends one non-streaming request on Ollama
  too.
"""

from __future__ import annotations

import io
import json
from pathlib import Path

import pytest

from logic.common.agent import BaseAgent
from logic.common.events import RecordingEventSink
from logic.common.tools import catalog_subset
from logic.common.workspace import Workspace
from logic.inference.ollama_chat import OllamaChatModel
from logic.inference.openai_compatible import (
    OpenAICompatibleChatModel,
    _ControlTokenFilter,
)
from logic.inference.settings import InferenceSettings
from logic.inference.types import StreamChunk


class _Response(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


def _openai(**overrides) -> OpenAICompatibleChatModel:
    fields = {"base_url": "http://127.0.0.1:8000/v1", "model": "m", "provider": "vllm"}
    return OpenAICompatibleChatModel(InferenceSettings(**{**fields, **overrides}))


def _ollama(**overrides) -> OllamaChatModel:
    fields = {"base_url": "http://127.0.0.1:11434/v1", "model": "m", "provider": "ollama"}
    return OllamaChatModel(InferenceSettings(**{**fields, **overrides}))


def _sse(deltas: list[dict], finish: str = "stop") -> bytes:
    events = [{"choices": [{"delta": d}]} for d in deltas]
    events.append({"choices": [{"delta": {}, "finish_reason": finish}]})
    return "".join(f"data: {json.dumps(e)}\n\n" for e in events).encode() + b"data: [DONE]\n\n"


def _ndjson(messages: list[dict]) -> bytes:
    lines = [{"message": m, "done": False} for m in messages]
    lines.append({"message": {}, "done": True, "done_reason": "stop"})
    return "\n".join(json.dumps(line) for line in lines).encode()


def _serve(monkeypatch, body: bytes, sent: list | None = None) -> None:
    def urlopen(request, timeout=None):
        if sent is not None:
            sent.append((request.full_url, json.loads(request.data)))
        return _Response(body)

    monkeypatch.setattr("urllib.request.urlopen", urlopen)


def _run(model) -> list[StreamChunk]:
    return list(model.stream([{"role": "user", "content": "x"}]))


# -- #23: a call with no name ---------------------------------------------------------------------

_NAMELESS = {"id": "c1", "function": {"name": "", "arguments": "{}"}}


def test_a_streamed_call_with_no_name_is_kept_as_complete_keeps_it(monkeypatch):
    _serve(monkeypatch, _sse([{"tool_calls": [{**_NAMELESS, "index": 0}]}], "tool_calls"))
    streamed = _run(_openai())[-1].result
    _serve(monkeypatch, json.dumps({"choices": [{"message": {
        "content": "", "tool_calls": [_NAMELESS]}, "finish_reason": "tool_calls"}]}).encode())
    whole = _openai().complete([{"role": "user", "content": "x"}])
    assert streamed.tool_calls == whole.tool_calls
    assert [(c.id, c.name) for c in streamed.tool_calls] == [("c1", "")]


class _Stage(BaseAgent):
    name = "test"

    def system_prompt(self) -> str:
        return "SYS"


def test_the_loop_answers_a_streamed_nameless_call_and_goes_on(monkeypatch, tmp_path: Path):
    replies = iter([
        _sse([{"tool_calls": [{**_NAMELESS, "index": 0}]}], "tool_calls"),
        _sse([{"content": "done"}]),
    ])
    sent: list = []

    def urlopen(request, timeout=None):
        sent.append(json.loads(request.data))
        return _Response(next(replies))

    monkeypatch.setattr("urllib.request.urlopen", urlopen)
    agent = _Stage(model=_openai(), tools=catalog_subset("read_file"),
                   workspace=Workspace(tmp_path), events=RecordingEventSink())
    stream = agent.stream("q")
    assert "".join(stream) == "done"
    result = stream.result
    assert (result.stop_reason, result.content) == ("answered", "done")
    assert [body["stream"] for body in sent] == [True, True]
    tool = [m for m in sent[-1]["messages"] if m["role"] == "tool"]
    assert len(tool) == 1 and "is not available" in tool[0]["content"]


# -- #24: markers in the reasoning channel ----------------------------------------------------------


def test_ollama_thinking_is_stripped_of_markers_when_streamed(monkeypatch):
    _serve(monkeypatch, _ndjson([{"thinking": "<|chan"}, {"thinking": "nel>plan"},
                                 {"content": "answer"}]))
    chunks = _run(_ollama())
    assert "".join(c.reasoning for c in chunks if c.result is None) == "plan"
    assert chunks[-1].result.reasoning == "plan"
    assert chunks[-1].result.content == "answer"


def test_ollama_thinking_is_stripped_of_markers_when_not_streamed(monkeypatch):
    _serve(monkeypatch, json.dumps({"message": {"content": "answer", "thinking": "<|end|>plan"},
                                    "done": True}).encode())
    assert _ollama().complete([{"role": "user", "content": "x"}]).reasoning == "plan"


def test_openai_reasoning_is_stripped_of_markers_when_not_streamed(monkeypatch):
    _serve(monkeypatch, json.dumps({"choices": [{"message": {
        "content": "answer", "reasoning_content": "<|channel>plan"}, "finish_reason": "stop"}]}
    ).encode())
    assert _openai().complete([{"role": "user", "content": "x"}]).reasoning == "plan"


def test_a_marker_opening_at_the_end_of_a_long_fragment_is_caught():
    f = _ControlTokenFilter()
    out = f.feed("<|" + "a" * 70 + "<|") + f.feed("end|>after") + f.flush()
    assert out == "<|" + "a" * 70 + "after"


def test_a_long_literal_fragment_still_comes_out_whole():
    f = _ControlTokenFilter()
    text = "<|" + "a" * 70 + " x < y"
    assert f.feed(text) + f.flush() == text
    f = _ControlTokenFilter()
    assert f.feed("<|" + "a" * 70 + "<") + f.feed("b") + f.flush() == "<|" + "a" * 70 + "<b"


def test_a_far_closing_angle_bracket_does_not_swallow_prose(monkeypatch):
    """A `<|` whose `>` is more than 64 characters on is prose, in one reply as in a stream."""
    text = "Use x <|y to mean " + "z" * 100 + ". If a > b then done."
    f = _ControlTokenFilter()
    assert "".join(f.feed(c) for c in text) + f.flush() == text
    _serve(monkeypatch, json.dumps({"choices": [{"message": {
        "content": "answer", "reasoning_content": text}, "finish_reason": "stop"}]}).encode())
    assert _openai().complete([{"role": "user", "content": "x"}]).reasoning == text


def test_the_answer_channel_is_still_untouched(monkeypatch):
    _serve(monkeypatch, _ndjson([{"content": "use <|end|> here"}]))
    assert _run(_ollama())[-1].result.content == "use <|end|> here"


# -- #109: inference.stream: false on Ollama -------------------------------------------------------


@pytest.mark.parametrize("provider", ["ollama", "ollama-cloud"])
def test_stream_false_sends_one_plain_request_on_ollama(monkeypatch, provider):
    sent: list = []
    _serve(monkeypatch, json.dumps({"message": {"content": "hi", "thinking": "hm"},
                                    "done": True, "done_reason": "stop"}).encode(), sent)
    chunks = _run(_ollama(stream=False, provider=provider, api_key="k"))
    assert [(url.rsplit("/", 2)[-2:], body["stream"]) for url, body in sent] == [
        (["api", "chat"], False)]
    assert [(c.reasoning, c.content) for c in chunks[:-1]] == [("hm", ""), ("", "hi")]
    assert chunks[-1].result.content == "hi"


def test_stream_true_still_streams_on_ollama(monkeypatch):
    sent: list = []
    _serve(monkeypatch, _ndjson([{"content": "hi"}]), sent)
    chunks = _run(_ollama())
    assert [body["stream"] for _, body in sent] == [True]
    assert chunks[-1].result.content == "hi"
