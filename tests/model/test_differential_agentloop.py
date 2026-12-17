"""The Lean model of the agent loop (`spec/AutoSEModel/AgentLoop/`) and the Python agree.

Each test draws inputs with Hypothesis, runs them through the Python and through its Lean mirror
(`autose-model`, the `agentloop_*` cases), and compares. The fact tables the model holds about the
source (who constructs an `AgentMemory`, who passes `reasoning_effort`, ...) are recomputed from
`src/` here, so a change to the code that breaks a table fails a test.
"""

from __future__ import annotations

import ast
import itertools
import re
import types
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.classifier import TaskClassifier  # noqa: E402
from logic.common.agent import BaseAgent  # noqa: E402
from logic.common.events import Event, RecordingEventSink  # noqa: E402
from logic.common.memory import ArtifactTooLargeError, RequestMemory, SessionMemory  # noqa: E402
from logic.common.tools import catalog_subset  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.errors import InferenceError, MalformedToolCallError  # noqa: E402
from logic.inference.ollama_chat import _NativeAccumulator  # noqa: E402
from logic.inference.openai_compatible import (  # noqa: E402
    OpenAICompatibleChatModel,
    _ControlTokenFilter,
    _reasoning_of,
    _StreamAccumulator,
    _strip_markers,
)
from logic.inference.settings import InferenceSettings  # noqa: E402
from logic.inference.types import CompletionResult, StreamChunk, ToolCall, Usage  # noqa: E402
from logic.session import Session, Turn  # noqa: E402
from logic.tuning import ClassifierTuning  # noqa: E402
from logic.workflows.prompts import SHARED_PROMPT  # noqa: E402
from logic.workflows.run_changes import _fenced, commands_section  # noqa: E402
from logic.workflows.staged import StagedWorkflow  # noqa: E402
from logic.workflows.stages import STAGES, StageAgent  # noqa: E402

from .conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=300, deadline=None)
SRC = Path(__file__).resolve().parents[2] / "src"


# -- the loop ----------------------------------------------------------------


class _OutOfOracle(Exception):
    pass


class _Fake:
    def __init__(self, replies):
        self.replies = list(replies)
        self.calls = 0

    def complete(self, messages, tools=None, max_output_tokens=None, **_):
        self.calls += 1
        if not self.replies:
            raise _OutOfOracle
        reply = self.replies.pop(0)
        if isinstance(reply, Exception):
            raise reply
        return reply


class _Sink:
    def __init__(self):
        self.events = []

    def emit(self, event):
        self.events.append(event)


class _Agent(BaseAgent):
    def system_prompt(self):
        return "system"


CALL = st.sampled_from(["read", "same", "write"])
REPLY = st.one_of(
    st.tuples(st.just("ok"), st.sampled_from(["", " ", "\n", "\xa0", "\u3000\x0b", "Answer.", "Let me look."]),
              st.lists(CALL, max_size=2), st.sampled_from(["stop", "length", ""])),
    st.just(("malformed",)),
    st.just(("failed",)),
)


def _build(replies):
    """Python completions and the Lean replies, with each round's progress worked out."""
    counter = itertools.count()
    py, lean = [], []
    same_seen, same_count = False, 0
    for reply in replies:
        if reply[0] == "malformed":
            py.append(MalformedToolCallError("xml syntax error"))
            lean.append({"kind": "malformed"})
            continue
        if reply[0] == "failed":
            py.append(InferenceError("connection refused"))
            lean.append({"kind": "failed"})
            continue
        _, content, kinds, finish = reply
        calls, lean_calls, progress = [], [], False
        for kind in kinds:
            n = next(counter)
            if kind == "write":
                calls.append(ToolCall(f"c{n}", "write_file",
                                      {"path": f"w{n}.txt", "content": f"v{n}"}))
                lean_calls.append({"name": "write_file", "wrote": True})
                progress, same_seen, same_count = True, False, 0
                continue
            if kind == "read":
                calls.append(ToolCall(f"c{n}", "read_file", {"path": f"missing{n}.txt"}))
                progress = True
            else:
                calls.append(ToolCall(f"c{n}", "read_file", {"path": "same.txt"}))
                same_count += 1
                if same_count <= 2 and not same_seen:
                    progress, same_seen = True, True
            lean_calls.append({"name": "read_file"})
        if calls:
            # A write cut off by the output cap is not run; keep tool rounds below the cap.
            finish = "tool_calls"
        py.append(CompletionResult(content=content, tool_calls=tuple(calls), finish_reason=finish))
        lean.append({"kind": "ok", "content": content, "calls": lean_calls, "finish": finish,
                     "progress": progress})
    return py, lean


@mirrors("logic.common.agent.BaseAgent._iterate")
@mirrors("logic.common.agent.BaseAgent._final_stop_reason")
@mirrors("logic.common.agent.BaseAgent._answer_without_tools")
@SETTINGS
@given(replies=st.lists(REPLY, min_size=1, max_size=9), requires_changes=st.booleans(),
       max_nudges=st.sampled_from([None, 0, 1, 2]), max_rounds=st.sampled_from([None, 1, 3, 6]))
# Random draws rarely give all-`ok` runs, so the #20 cases are pinned here: a
# silent turn out of room after a draft, with nothing drafted, and in an Execute
# stage with no changes; then the forced answer after a stall, out of room or not.
@example(replies=[("ok", "Let me look.", ["read"], "stop"), ("ok", "", [], "length")],
         requires_changes=False, max_nudges=None, max_rounds=None)
@example(replies=[("ok", "", [], "length"), ("ok", "Answer.", [], "stop")],
         requires_changes=False, max_nudges=None, max_rounds=None)
@example(replies=[("ok", "", [], "length"), ("ok", "Answer.", [], "stop")],
         requires_changes=True, max_nudges=None, max_rounds=None)
@example(replies=[("ok", "", ["same"], "stop")] * 7 + [("ok", "", [], "length")],
         requires_changes=False, max_nudges=None, max_rounds=None)
@example(replies=[("ok", "", ["same"], "stop")] * 7 + [("ok", "", [], "stop")],
         requires_changes=False, max_nudges=None, max_rounds=None)
@example(replies=[("ok", "Let me look.", ["same"], "stop")] * 7 + [("ok", "", [], "length")],
         requires_changes=True, max_nudges=None, max_rounds=None)
# #124: a malformed reply in the last round a limit allows is asked again.
@example(replies=[("malformed",), ("ok", "Answer.", [], "stop")],
         requires_changes=False, max_nudges=None, max_rounds=1)
@example(replies=[("ok", "", ["read"], "stop"), ("malformed",), ("malformed",),
                  ("ok", "", ["read"], "stop"), ("ok", "Answer.", [], "stop")],
         requires_changes=False, max_nudges=None, max_rounds=3)
# #79: the forced answer's nudge is emitted before its request, so it is counted even when
# that request fails, comes back malformed, or has no scripted reply.
@example(replies=[("ok", "", ["same"], "stop")] * 7,
         requires_changes=False, max_nudges=None, max_rounds=None)
@example(replies=[("ok", "", ["same"], "stop")] * 7 + [("failed",)],
         requires_changes=False, max_nudges=None, max_rounds=None)
@example(replies=[("ok", "", ["same"], "stop")] * 7 + [("malformed",)],
         requires_changes=False, max_nudges=None, max_rounds=None)
def test_iterate(model, tmp_path_factory, replies, requires_changes, max_nudges, max_rounds):
    py_replies, lean_replies = _build(replies)
    fake, sink = _Fake(py_replies), _Sink()
    agent = _Agent(model=fake, tools=catalog_subset("read_file", "write_file"),
                   workspace=Workspace(tmp_path_factory.mktemp("ws")), events=sink,
                   max_empty_turn_nudges=max_nudges, max_tool_rounds=max_rounds)
    agent.requires_changes = requires_changes
    try:
        result = agent.run("do it")
        py = {"end": "result", "content": result.content,
              "stop": "stalled" if result.stop_reason == "context_thrashing" else result.stop_reason}
    except MalformedToolCallError:
        py = {"end": "raised", "malformed": True}
    except InferenceError:
        py = {"end": "raised", "malformed": False}
    except _OutOfOracle:
        py = {"end": "out"}
    lean = model("agentloop_iterate", replies=lean_replies, requires_changes=requires_changes,
                 max_nudges=max_nudges, max_rounds=max_rounds)
    nudges = sum(e.type == "agent_nudged" for e in sink.events)
    assert {k: lean[k] for k in py} == py
    assert lean["nudges"] == nudges
    assert lean["requests"] == fake.calls - (1 if py["end"] == "out" else 0)


# The third field is `resent` (#22): a re-sent stream's mark, whose content is ignored.
CHUNK = st.tuples(st.sampled_from(["", "a", "<|x>"]), st.sampled_from(["", "r", "<|"]),
                  st.sampled_from([False, False, True]))


@mirrors("logic.common.agent.BaseAgent._stream_round")
@SETTINGS
@given(chunks=st.lists(CHUNK, max_size=5), final=st.one_of(st.none(), st.sampled_from(["", "done"])))
def test_stream_round(model, chunks, final):
    stream = [StreamChunk(content=c, reasoning=r, resent=m) for c, r, m in chunks]
    if final is not None:
        stream.append(StreamChunk(result=CompletionResult(content=final)))
    emitted = []
    stub = types.SimpleNamespace(
        _model=types.SimpleNamespace(stream=lambda *a, **k: iter(stream)),
        _cancel=types.SimpleNamespace(requested=False),
        _tools_schema=[], _budget=types.SimpleNamespace(max_output_tokens=None),
        _emit=lambda kind, message="", **_: emitted.append((kind, message)), name="s")

    def run():
        return (yield from BaseAgent._stream_round(stub, []))

    gen, yielded = run(), []
    try:
        while True:
            yielded.append(next(gen))
    except StopIteration as stop:
        completion = stop.value
    lean = model("agentloop_stream_round",
                 chunks=[{"content": c, "reasoning": r, "resent": m} for c, r, m in chunks]
                 + ([{"result": {"content": final}}] if final is not None else []))
    assert lean["yielded"] == yielded
    assert lean["reasoning"] == [m for k, m in emitted if k == "agent_reasoning_delta"]
    assert lean["content"] == completion.content
    assert lean["resent"] == sum(k == "stream_resent" for k, _ in emitted)


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel.stream")
@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._fall_back_to_complete")
@SETTINGS
@given(deltas=st.lists(st.sampled_from(["", "Hel", "lo"]), max_size=3), dropped=st.booleans(),
       retried=st.sampled_from(["", "Goodbye"]), thinking=st.sampled_from(["", "think"]))
@example(deltas=["Hel"], dropped=True, retried="Goodbye", thinking="")
@example(deltas=[], dropped=True, retried="Goodbye", thinking="")
@example(deltas=["Hel"], dropped=True, retried="", thinking="think")
def test_openai_stream(model, deltas, dropped, retried, thinking):
    """`AutoSE.AgentLoop.openaiStream` (DR-014.c3, amended, #22): the SSE path, and the re-send
    after a drop part-way, with its `resent` mark when text was already shown."""
    import json as _json
    from unittest import mock

    from logic.inference.openai_compatible import OpenAICompatibleChatModel
    from logic.inference.settings import InferenceSettings

    class _Response:
        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

        def __iter__(self):
            for delta in deltas:
                if delta:
                    payload = {"choices": [{"delta": {"content": delta}}]}
                    yield f"data: {_json.dumps(payload)}\n".encode()
            if dropped:
                raise ConnectionResetError("connection reset")
            yield b"data: [DONE]\n"

    chat = OpenAICompatibleChatModel(InferenceSettings(base_url="http://x", model="m"))
    message = {"content": retried, **({"reasoning_content": thinking} if thinking else {})}
    second = {"choices": [{"message": message, "finish_reason": "stop"}]}
    with mock.patch("urllib.request.urlopen", return_value=_Response()), \
            mock.patch.object(OpenAICompatibleChatModel, "_post", return_value=second) as post:
        chunks = list(chat.stream([{"role": "user", "content": "hi"}]))
    py = [{"content": c.content, "reasoning": c.reasoning, "resent": c.resent,
           "result": c.result.content if c.result is not None else None} for c in chunks]
    lean = model("agentloop_openai_stream", deltas=deltas, dropped=dropped, retried=retried,
                 retried_reasoning=thinking)
    assert lean["chunks"] == py
    assert lean["requests"] == 1 + post.call_count
    # The text after the last mark is the answer acted on (DR-014.c3, amended).
    marks = [i for i, c in enumerate(chunks) if c.resent]
    after = chunks[marks[-1] + 1:] if marks else chunks
    assert lean["after_mark"] == [c.content for c in after if c.content and c.result is None]
    assert "".join(lean["after_mark"]) == chunks[-1].result.content


# -- the reasoning channel -------------------------------------------------------

DELTA = st.text(alphabet="<|>a ", max_size=8) | st.sampled_from(
    ["<|" + "a" * 70, "x" * 66 + "<", "<|" + "a" * 70 + "<|", "<|" + "a" * 70 + "<", "<|" + "a" * 4 + "<|" + "b" * 70,
     "a" * 62 + ">", "x <|y " + "z" * 70 + " a > b"])


@mirrors("logic.inference.openai_compatible._ControlTokenFilter.feed")
@mirrors("logic.inference.openai_compatible._ControlTokenFilter.flush")
@mirrors("logic.inference.openai_compatible._ControlTokenFilter._release")
@SETTINGS
@given(deltas=st.lists(DELTA, max_size=5))
def test_filter(model, deltas):
    f = _ControlTokenFilter()
    out = "".join(f.feed(d) for d in deltas) + f.flush()
    assert model("agentloop_filter", deltas=deltas) == out


@mirrors("logic.inference.openai_compatible._strip_markers")
@SETTINGS
@given(parts=st.lists(DELTA, max_size=5))
def test_strip_markers(model, parts):
    """`stripMarkers`: a whole reasoning field is one delta of the filter (#24)."""
    text = "".join(parts)
    assert model("agentloop_filter", deltas=[text]) == _strip_markers(text)


@mirrors("logic.inference.ollama_chat._NativeAccumulator.absorb")
@mirrors("logic.inference.ollama_chat._NativeAccumulator.finish")
@SETTINGS
@given(deltas=st.lists(DELTA, max_size=5))
def test_native_reasoning(model, deltas):
    """`nativeReasoning`: Ollama's `thinking` goes through the same filter (#24)."""
    acc = _NativeAccumulator()
    for d in deltas:
        acc.absorb({"message": {"thinking": d}})
    assert model("agentloop_filter", deltas=deltas) == acc.finish().reasoning


FIELD = st.sampled_from(["reasoning", "reasoning_content", "thinking", "other"])


@mirrors("logic.inference.openai_compatible._reasoning_of")
@SETTINGS
@given(payload=st.dictionaries(FIELD, st.sampled_from(["", "x", "y"]), max_size=4))
def test_reasoning_of(model, payload):
    assert model("agentloop_reasoning_of", payload=list(payload.items())) == _reasoning_of(payload)


@mirrors("logic.inference.types.CompletionResult.to_message")
@SETTINGS
@given(content=st.sampled_from(["", " ", "a"]), names=st.lists(st.sampled_from(["read_file", "x"]),
                                                                max_size=2),
       reasoning=st.sampled_from(["", "think"]))
def test_to_message(model, content, names, reasoning):
    result = CompletionResult(content=content, reasoning=reasoning,
                              tool_calls=tuple(ToolCall(f"c{i}", n) for i, n in enumerate(names)))
    message = result.to_message()
    lean = model("agentloop_to_message", content=content, reasoning=reasoning,
                 calls=[{"name": n} for n in names])
    assert "reasoning" not in message
    assert lean["content"] == message["content"]
    assert lean["calls"] == [c["function"]["name"] for c in message.get("tool_calls", [])]


CALL_DELTA = st.tuples(st.sampled_from([0, 1, None]), st.sampled_from(["", "id1"]),
                       st.sampled_from(["", "read_file"]), st.sampled_from(["", "{", "}", "a"]))


@mirrors("logic.inference.openai_compatible._StreamAccumulator._absorb_tool_call")
@mirrors("logic.inference.openai_compatible._StreamAccumulator.finish")
@SETTINGS
@given(deltas=st.lists(CALL_DELTA, max_size=5))
def test_stream_calls(model, deltas):
    acc = _StreamAccumulator()
    for index, id_, name, args in deltas:
        entry = {"function": {"name": name, "arguments": args}}
        if index is not None:
            entry["index"] = index
        if id_:
            entry["id"] = id_
        acc.absorb({"choices": [{"delta": {"tool_calls": [entry]}}]})
    py = [{"id": c.id, "name": c.name, "args": c.raw_arguments} for c in acc.finish().tool_calls]
    lean = model("agentloop_stream_calls", deltas=[
        {"index": i, "id": d, "name": n, "args": a} for i, d, n, a in deltas])
    assert lean == py


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._normalise")
@SETTINGS
@given(calls=st.lists(st.tuples(st.sampled_from(["", "id1"]), st.sampled_from(["", "read_file"]),
                                st.sampled_from(["", "{}"])), max_size=3))
def test_normalise_calls(model, calls):
    response = {"choices": [{"message": {"content": "", "tool_calls": [
        {"id": i, "function": {"name": n, "arguments": a}} for i, n, a in calls]}}]}
    py = [{"id": c.id, "name": c.name, "args": c.raw_arguments}
          for c in OpenAICompatibleChatModel._normalise(response).tool_calls]
    lean = model("agentloop_normalise_calls",
                 calls=[{"id": i, "name": n, "args": a} for i, n, a in calls])
    assert lean == py


@mirrors("logic.inference.openai_compatible._StreamAccumulator.absorb")
@SETTINGS
@given(deltas=st.lists(st.tuples(st.sampled_from(["", "<|end|>", "a>"]),
                                 st.sampled_from(["", "<|end|>", "b"])), max_size=4))
def test_content_channel(model, deltas):
    acc = _StreamAccumulator()
    yielded = [acc.absorb({"choices": [{"delta": {"content": c, "reasoning": r}}]})[0]
               for c, r in deltas]
    assert yielded == [c for c, _ in deltas]
    assert acc.finish().content == "".join(c for c, _ in deltas)
    # The model's reasoning channel is the filter's: checked against `test_filter`.
    assert model("agentloop_filter", deltas=[r for _, r in deltas]) == acc.finish().reasoning


@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel._request_body")
@SETTINGS
@given(extras=st.dictionaries(st.sampled_from(["reasoning_effort", "top_p"]),
                              st.sampled_from(["low", "high"]), max_size=2),
       effort=st.sampled_from([None, "", "none", "low"]))
def test_effort_field(model, extras, effort):
    chat = OpenAICompatibleChatModel(InferenceSettings(request_extras=extras))
    body = chat._request_body([], None, None, stream=False, reasoning_effort=effort)
    lean = model("agentloop_effort_field", extras=list(extras.items()), effort=effort)
    assert lean == body.get("reasoning_effort")


# -- memory ------------------------------------------------------------------------


@mirrors("logic.common.memory.RequestMemory.record_attempt")
@mirrors("logic.common.memory.RequestMemory.retry_digest")
@SETTINGS
@given(steps=st.lists(st.tuples(st.sampled_from(["plan", "execute"]),
                                st.text(alphabet="ab \n", max_size=12)), max_size=6))
def test_record_attempts(model, steps):
    memory = RequestMemory("q")
    for stage, feedback in steps:
        memory.record_attempt(stage, feedback)
    py = [{"stage": a.stage, "number": a.number, "feedback": a.feedback}
          for a in memory._attempts]
    assert model("agentloop_record_attempts", steps=[list(s) for s in steps]) == py


@mirrors("logic.common.memory.SessionMemory.record")
@mirrors("logic.common.memory.SessionMemory._absorb")
@mirrors("logic.common.memory._cut")
@mirrors("logic.common.memory.cut_marker")
@SETTINGS
@given(records=st.lists(st.tuples(st.sampled_from(["p", "q", "a long prompt"]),
                                  st.sampled_from(["a", "", "a long answer", "x" * 1300])),
                        max_size=6),
       outs=st.lists(st.one_of(st.none(), st.sampled_from(["s", " s2 ", ""])), max_size=6),
       max_verbatim=st.none() | st.integers(-2, 3), max_summary=st.none() | st.integers(-2, 3),
       compress=st.booleans(), max_exchange=st.none() | st.integers(-2, 4) | st.just(1234))
def test_session_record(model, records, outs, max_verbatim, max_summary, compress, max_exchange):
    pending = list(outs)

    def summarise(_summary, _exchange):
        out = pending.pop(0) if pending else None
        if out is None:
            raise RuntimeError("summariser failed")
        return out

    memory = SessionMemory(max_verbatim=max_verbatim, max_summary_chars=max_summary,
                           compress=summarise if compress else None,
                           max_exchange_chars=max_exchange)
    for prompt, answer in records:
        memory.record(prompt, answer)
    lean = model("agentloop_session_record", records=[list(r) for r in records], outs=outs,
                 max_verbatim=max_verbatim, max_summary=max_summary, compress=compress,
                 max_exchange=max_exchange)
    assert lean["exchanges"] == [[e.prompt, e.answer] for e in memory.exchanges]
    assert lean["summary"] == memory.summary
    assert (lean["dropped"], lean["failures"]) == (memory.dropped, memory.compression_failures)


@mirrors("logic.session.Session._record")
@SETTINGS
@given(turns=st.lists(st.tuples(st.sampled_from(["p", "q"]), st.sampled_from(["a", ""]),
                                st.booleans()), max_size=6),
       outs=st.lists(st.one_of(st.none(), st.sampled_from(["s", " s2 ", ""])), max_size=6),
       max_verbatim=st.none() | st.integers(-2, 3), max_summary=st.none() | st.integers(-2, 3))
def test_record_reports_a_dropped_exchange(model, turns, outs, max_verbatim, max_summary):
    """#27: what `Session._record` emits per turn, against `AutoSE.AgentLoop.promote`."""
    pending = list(outs)

    def summarise(_summary, _exchange):
        out = pending.pop(0) if pending else None
        if out is None:
            raise RuntimeError("summariser failed")
        return out

    sink = RecordingEventSink()
    stub = types.SimpleNamespace(
        _turns=[], _usage=Usage(), persist=lambda: None,
        _memory=SessionMemory(max_verbatim=max_verbatim, max_summary_chars=max_summary,
                              compress=summarise),
        _emit=lambda kind, message="", **data: sink.emit(Event(kind, message, data)),
    )
    py_turns = []
    for prompt, answer, succeeded in turns:
        before = len(sink.events)
        Session._record(stub, Turn(prompt=prompt, answer=answer, tier="spark",  # type: ignore[arg-type]
                                   stop_reason="completed" if succeeded else "cancelled"))
        emitted = sink.events[before:]
        py_turns.append({"events": [e.type for e in emitted],
                         "lost": sum(e.data["exchanges"] for e in emitted)})
    lean = model("agentloop_promote", turns=[{"prompt": p, "answer": a, "succeeded": ok}
                                              for p, a, ok in turns],
                 outs=outs, max_verbatim=max_verbatim, max_summary=max_summary)
    assert lean["turns"] == py_turns
    memory = stub._memory
    assert lean["exchanges"] == [[e.prompt, e.answer] for e in memory.exchanges]
    assert (lean["dropped"], lean["failures"]) == (memory.dropped, memory.compression_failures)


@mirrors("logic.common.memory.SessionMemory.record")
@mirrors("logic.common.memory.SessionMemory._absorb")
@SETTINGS
@given(exchanges=st.lists(st.tuples(st.sampled_from(["p", "q"]), st.sampled_from(["a", ""])),
                          max_size=5),
       max_verbatim=st.none() | st.integers(-2, 3), max_summary=st.none() | st.integers(-2, 3),
       compress=st.booleans())
def test_session_record_interrupted(model, exchanges, max_verbatim, max_summary, compress):
    def interrupted(_summary, _exchange):
        raise KeyboardInterrupt

    memory = SessionMemory(max_verbatim=max_verbatim, max_summary_chars=max_summary,
                           compress=interrupted if compress else None)
    memory.restore("", exchanges)
    held = [[e.prompt, e.answer] for e in memory.exchanges]
    lean = model("agentloop_session_record_interrupted", exchanges=held, dropped=memory.dropped,
                 prompt="n", answer="x", max_verbatim=max_verbatim, max_summary=max_summary,
                 compress=compress)
    escaped = False
    try:
        memory.record("n", "x")
    except KeyboardInterrupt:
        escaped = True
    assert lean["exchanges"] == [[e.prompt, e.answer] for e in memory.exchanges]
    assert lean["summary"] == memory.summary
    assert (lean["dropped"], lean["failures"]) == (memory.dropped, memory.compression_failures)
    assert lean["interrupted"] == escaped


@mirrors("logic.session.Session._record")
@SETTINGS
@given(exchanges=st.lists(st.tuples(st.sampled_from(["p", "q"]), st.sampled_from(["a", ""])),
                          max_size=5),
       max_verbatim=st.none() | st.integers(-2, 3), max_summary=st.none() | st.integers(-2, 3),
       compress=st.booleans(), succeeded=st.booleans())
def test_record_interrupted_in_the_summary(model, exchanges, max_verbatim, max_summary, compress,
                                           succeeded):
    """#129: `Session._record` when the summary request is interrupted, against
    `AutoSE.AgentLoop.promoteInterrupted`: what it emits, whether it saves, and the memory left."""
    def interrupted(_summary, _exchange):
        raise KeyboardInterrupt

    memory = SessionMemory(max_verbatim=max_verbatim, max_summary_chars=max_summary,
                           compress=interrupted if compress else None)
    memory.restore("", exchanges)
    held, dropped = [[e.prompt, e.answer] for e in memory.exchanges], memory.dropped
    saves = []
    sink = RecordingEventSink()
    stub = types.SimpleNamespace(
        _turns=[], _usage=Usage(), persist=lambda: saves.append(1), _memory=memory,
        _emit=lambda kind, message="", **data: sink.emit(Event(kind, message, data)),
    )
    escaped = False
    try:
        Session._record(stub, Turn(prompt="n", answer="x", tier="spark",  # type: ignore[arg-type]
                                   stop_reason="completed" if succeeded else "cancelled"))
    except KeyboardInterrupt:
        escaped = True
    lean = model("agentloop_promote_interrupted", exchanges=held, dropped=dropped, prompt="n", answer="x", succeeded=succeeded,
                 max_verbatim=max_verbatim, max_summary=max_summary, compress=compress)
    assert lean["exchanges"] == [[e.prompt, e.answer] for e in memory.exchanges]
    assert lean["summary"] == memory.summary
    assert (lean["dropped"], lean["failures"]) == (memory.dropped, memory.compression_failures)
    assert lean["events"] == [e.type for e in sink.events]
    assert lean["interrupted"] == escaped
    assert (lean["recorded"], lean["saved"]) == (len(stub._turns) == 1, saves == [1])


@mirrors("logic.common.memory.RequestMemory.put")
@SETTINGS
@given(content=st.text(alphabet="ab", max_size=6), limit=st.integers(0, 6))
def test_put(model, content, limit):
    memory = RequestMemory("q", max_artifact_chars=limit)
    try:
        memory.put("a", content)
        stored = memory.get("a") == content
    except ArtifactTooLargeError:
        stored = False
    assert model("agentloop_put", content=content, max=limit) == stored


@mirrors("logic.workflows.staged.StagedWorkflow._final_answer")
@SETTINGS
@given(summary=st.sampled_from(["", "done ", "x"]), plan=st.sampled_from(["", "plan"]))
def test_final_answer(model, summary, plan):
    memory = RequestMemory("q")
    artifacts = [(k, v) for k, v in (("execution_summary", summary), ("plan", plan)) if v]
    for name, value in artifacts:
        memory.put(name, value)
    assert model("agentloop_final_answer", artifacts=artifacts) == StagedWorkflow._final_answer(
        None, memory)  # type: ignore[arg-type]


@mirrors("logic.workflows.run_changes.commands_section")
@SETTINGS
@given(commands=st.lists(st.tuples(st.sampled_from(["pytest", "ls"]),
                                   st.text(alphabet="a`\n ", max_size=8)), min_size=1, max_size=3))
def test_commands_body(model, commands):
    section = commands_section(commands)
    body = model("agentloop_commands_body", commands=[list(c) for c in commands])
    assert section.endswith("\n\n" + body)


@mirrors("logic.workflows.run_changes._fenced")
@SETTINGS
@given(body=st.text(alphabet="a`\n ", max_size=30), info=st.sampled_from(["", "diff"]))
def test_fenced(model, body, info):
    assert model("agentloop_fenced", body=body, info=info) == _fenced(body, info)


# -- prompts and the classifier --------------------------------------------------------


@mirrors("logic.workflows.stages.StageAgent._split_prompt")
@SETTINGS
@given(rest=st.text(alphabet="ab \n", max_size=8), shared=st.booleans(), lead=st.sampled_from(["", "x"]))
def test_split_prompt(model, rest, shared, lead):
    template = (lead + SHARED_PROMPT if shared else "Custom {workspace}\n") + rest
    stub = types.SimpleNamespace(_system_prompt_template=template,
                                 workspace=types.SimpleNamespace(root="/w"))
    system, rules = StageAgent._split_prompt(stub)  # type: ignore[arg-type]
    full = template.format(workspace="/w")
    lean = model("agentloop_split_prompt", full=full, shared=SHARED_PROMPT.format(workspace="/w"))
    assert lean == [system, rules]


@mirrors("logic.common.agent.BaseAgent._with_stage_rules")
@SETTINGS
@given(rules=st.sampled_from(["", "Rules."]), prompt=st.sampled_from(["", "Do it."]))
def test_with_stage_rules(model, rules, prompt):
    stub = types.SimpleNamespace(stage_rules=lambda: rules)
    assert model("agentloop_with_stage_rules", rules=rules, prompt=prompt) == \
        BaseAgent._with_stage_rules(stub, prompt)  # type: ignore[arg-type]


TEXT = st.sampled_from(["", " ", '{"tier": "spark"}', "it is a bug", "forge it", "hmm", "{}"])


@mirrors("logic.classifier.TaskClassifier._read")
@SETTINGS
@given(content=TEXT, reasoning=TEXT)
def test_classifier_read(model, content, reasoning):
    reader = object.__new__(TaskClassifier)
    py = reader._read(content, reasoning=reasoning)
    text, thought = content.strip(), reasoning.strip()
    lean = model("agentloop_classifier_read", content=content, reasoning=reasoning,
                 json=TaskClassifier._read_json(text) if text else None,
                 scan_content=TaskClassifier._scan(text) if text else None,
                 scan_reasoning=TaskClassifier._scan(thought) if thought else None)
    assert lean == [py.tier, py.source]


# -- fact tables, recomputed from the source ---------------------------------------------


def _functions(path: Path):
    """(qualified function name, node) for every function in *path*."""
    module = ".".join(path.relative_to(SRC).with_suffix("").parts)
    tree = ast.parse(path.read_text(encoding="utf-8"))

    def walk(node, prefix):
        for child in ast.iter_child_nodes(node):
            if isinstance(child, ast.ClassDef):
                yield from walk(child, f"{prefix}{child.name}.")
            elif isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                yield f"{module}.{prefix}{child.name}", child
                yield from walk(child, f"{prefix}{child.name}.")

    yield from walk(tree, "")


def _calls(node, predicate):
    return any(isinstance(n, ast.Call) and predicate(n) for n in ast.walk(node))


def _sources():
    return sorted(SRC.rglob("*.py"))


@mirrors("logic.common.agent.BaseAgent.run")
def test_agent_memory_sites(model):
    facts = model("agentloop_facts")

    def is_memory(call):
        return isinstance(call.func, ast.Name) and call.func.id == "AgentMemory"

    sites, attributes = set(), set()
    for path in _sources():
        for name, fn in _functions(path):
            body = [n for n in fn.body if not isinstance(n, (ast.FunctionDef, ast.ClassDef))]
            if any(_calls(n, is_memory) for n in body):
                sites.add(name)
            for n in ast.walk(fn):
                if isinstance(n, ast.Assign) and isinstance(n.value, ast.Call) and is_memory(n.value):
                    attributes.update(ast.unparse(t) for t in n.targets
                                      if isinstance(t, ast.Attribute))
    assert sorted(sites) == facts["agent_memory_sites"]
    assert sorted(attributes) == facts["agent_memory_attributes"]


def test_dropped_readers(model):
    pattern = re.compile(r"compression_failures|\bmemory\.dropped\b")
    readers = [str(p.relative_to(SRC)) for p in _sources()
               if p.name != "memory.py" and pattern.search(p.read_text(encoding="utf-8"))]
    assert readers == model("agentloop_facts")["dropped_readers"]


@mirrors("logic.workflows.stages.StageAgent.system_prompt")
def test_builtin_prompts_share_opening(model):
    table = {r["stage"]: r["shared"] for r in model("agentloop_facts")["builtin_shared"]}
    assert table == {name: spec.system_prompt.startswith(SHARED_PROMPT)
                     for name, spec in STAGES.items()}


@mirrors("logic.classifier.TaskClassifier.__init__")
def test_effort_callers(model):
    facts = model("agentloop_facts")
    callers = set()
    for path in _sources():
        if "inference" in path.relative_to(SRC).parts:
            continue
        for name, fn in _functions(path):
            body = [n for n in fn.body if not isinstance(n, (ast.FunctionDef, ast.ClassDef))]
            if any(_calls(n, lambda c: any(k.arg == "reasoning_effort" for k in c.keywords))
                   for n in body):
                callers.add(name)
    assert sorted(callers) == facts["effort_callers"]
    assert ClassifierTuning().reasoning_effort == facts["classifier_default_effort"]
