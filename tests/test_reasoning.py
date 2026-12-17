"""DR-016: chain of thought is a separate, non-replayed channel."""

from __future__ import annotations

import io
import json

import pytest

from logic.common.agent import BaseAgent
from logic.common.events import RecordingEventSink
from logic.common.tools import catalog_subset
from logic.inference.openai_compatible import (
    OpenAICompatibleChatModel,
    _ControlTokenFilter,
)
from logic.inference.settings import InferenceSettings
from logic.inference.types import CompletionResult, StreamChunk, ToolCall
from tests.support.fakes import ScriptedChatModel, answer, calls, tool_call


class _FakeResponse(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


def _sse(lines):
    return _FakeResponse("".join(f"{line}\n" for line in lines).encode("utf-8"))


class _Stage(BaseAgent):
    name = "test"

    def system_prompt(self) -> str:
        return "SYS"


# -- normalisation at the boundary --------------------------------------------


@pytest.mark.parametrize("field", ["reasoning", "reasoning_content", "thinking"])
def test_every_known_reasoning_field_is_read(monkeypatch, field):
    payload = {
        "choices": [
            {"message": {"content": "answer", field: "the thought"}, "finish_reason": "stop"}
        ]
    }
    monkeypatch.setattr(
        "urllib.request.urlopen",
        lambda request, timeout=None: _FakeResponse(json.dumps(payload).encode()),
    )
    result = OpenAICompatibleChatModel(
        InferenceSettings(base_url="http://x/v1", model="m")
    ).complete([])
    assert result.reasoning == "the thought"
    assert result.content == "answer"


def test_a_thinking_turn_with_tool_calls_keeps_all_three_parts(monkeypatch):
    """The real Ollama shape: empty content, reasoning, and a tool call."""
    payload = {
        "choices": [
            {
                "message": {
                    "content": "",
                    "reasoning": "I should read the file.",
                    "tool_calls": [
                        {
                            "id": "c1",
                            "function": {"name": "read_file", "arguments": '{"path":"m.py"}'},
                        }
                    ],
                },
                "finish_reason": "tool_calls",
            }
        ]
    }
    monkeypatch.setattr(
        "urllib.request.urlopen",
        lambda request, timeout=None: _FakeResponse(json.dumps(payload).encode()),
    )
    result = OpenAICompatibleChatModel(
        InferenceSettings(base_url="http://x/v1", model="m")
    ).complete([])
    assert result.reasoning
    assert result.has_tool_calls
    assert not result.is_empty


def test_streamed_reasoning_arrives_on_its_own_channel(monkeypatch):
    """DR-014: one streamed round carries content, reasoning, and its result."""
    lines = [
        'data: {"choices":[{"delta":{"content":"","reasoning":"think"}}]}',
        'data: {"choices":[{"delta":{"content":"ans"}}]}',
        'data: {"choices":[{"delta":{},"finish_reason":"stop"}]}',
        "data: [DONE]",
    ]
    monkeypatch.setattr("urllib.request.urlopen", lambda request, timeout=None: _sse(lines))
    chunks = list(
        OpenAICompatibleChatModel(
            InferenceSettings(base_url="http://x/v1", model="m")
        ).stream([])
    )
    assert [c.reasoning for c in chunks if c.reasoning] == ["think"]
    assert [c.content for c in chunks if c.content] == ["ans"]
    assert chunks[-1].result.reasoning == "think"
    assert chunks[-1].result.content == "ans"


def test_usage_is_requested_on_streaming_calls(monkeypatch):
    captured: dict = {}

    def fake(request, timeout=None):
        captured["body"] = json.loads(request.data)
        return _sse(['data: {"choices":[{"delta":{},"finish_reason":"stop"}]}', "data: [DONE]"])

    monkeypatch.setattr("urllib.request.urlopen", fake)
    list(
        OpenAICompatibleChatModel(
            InferenceSettings(base_url="http://x/v1", model="m")
        ).stream([])
    )
    assert captured["body"]["stream_options"] == {"include_usage": True}


# -- never replayed -------------------------------------------------------------


def test_reasoning_is_omitted_from_the_message_appended_to_history():
    message = CompletionResult(
        content="answer", reasoning="a very long deliberation"
    ).to_message()
    assert "reasoning" not in message
    assert message["content"] == "answer"


def test_a_second_round_does_not_carry_the_first_rounds_reasoning(workspace):
    (workspace.root / "m.txt").write_text("body", encoding="utf-8")
    model = ScriptedChatModel(
        [
            CompletionResult(
                tool_calls=(tool_call("read_file", path="m.txt"),),
                reasoning="I should read m.txt because the user asked about it.",
            ),
            answer("done"),
        ]
    )
    _Stage(model=model, tools=catalog_subset("read_file"), workspace=workspace).run("go")
    replayed = json.dumps(model.requests[1]["messages"])
    assert "I should read m.txt" not in replayed


# -- delivered as events, not as answer text -------------------------------------


def test_reasoning_reaches_adapters_as_events_not_as_the_answer(workspace):
    events = RecordingEventSink()
    model = ScriptedChatModel(
        [CompletionResult(content="the answer", reasoning="the thought", finish_reason="stop")]
    )
    agent = _Stage(model=model, tools={}, workspace=workspace, events=events)
    result = agent.run("go")
    assert result.content == "the answer"
    assert "the thought" not in result.content
    assert events.of_type("agent_reasoning")[0].message == "the thought"


def test_a_streamed_turn_yields_the_answer_only(workspace):
    events = RecordingEventSink()

    class _Reasoning:
        model = "m"

        def complete(self, messages, *, tools=None, max_output_tokens=None):
            raise AssertionError("should stream")

        def stream(self, messages, *, tools=None, max_output_tokens=None):
            yield StreamChunk(reasoning="think ")
            yield StreamChunk(reasoning="harder")
            yield StreamChunk(content="answer")
            yield StreamChunk(
                result=CompletionResult(
                    content="answer", reasoning="think harder", finish_reason="stop"
                )
            )

    agent = _Stage(model=_Reasoning(), tools={}, workspace=workspace, events=events)
    stream = agent.stream("go")
    assert "".join(stream) == "answer"
    deltas = [event.message for event in events.of_type("agent_reasoning_delta")]
    assert deltas == ["think ", "harder"]
    # The assembled block is not re-emitted on top of the per-delta events.
    assert not events.of_type("agent_reasoning")


# -- an empty turn is reported ----------------------------------------------------


def test_a_turn_that_only_thought_is_not_reported_as_a_successful_answer(workspace):
    """DR-016: a silent turn is reported, never rendered as a blank success."""
    silent = CompletionResult(content="", reasoning="thinking…", finish_reason="stop")
    model = ScriptedChatModel([silent, silent, silent])
    result = _Stage(model=model, tools={}, workspace=workspace).run("go")
    assert result.stop_reason == "empty_answer"
    assert not result.complete


def test_a_silent_turn_is_nudged_before_it_is_given_up_on(workspace):
    """DR-019: ask for the answer rather than discarding the gathered context."""
    events = RecordingEventSink()
    model = ScriptedChatModel(
        [
            CompletionResult(content="", reasoning="thinking…", finish_reason="stop"),
            answer("here is the answer"),
        ]
    )
    result = _Stage(model=model, tools={}, workspace=workspace, events=events).run("go")
    assert result.content == "here is the answer"
    assert result.complete
    assert len(events.of_type("agent_nudged")) == 1
    # The nudge is a turn in the same conversation, so the tool results the
    # model already collected are still in front of it.
    assert model.requests[1]["messages"][-1]["role"] == "user"


def test_a_silence_before_any_tool_call_is_told_to_start_not_to_stop(workspace):
    """Telling a stage that gathered nothing to stop using tools is worse than
    saying nothing (DR-019)."""
    events = RecordingEventSink()
    silent = CompletionResult(content="", reasoning="…", finish_reason="stop")
    model = ScriptedChatModel([silent, answer("done")])
    _Stage(model=model, tools=catalog_subset("read_file"), workspace=workspace, events=events).run("go")

    nudge = model.requests[1]["messages"][-1]["content"]
    assert "use your tools" in nudge
    assert "do not call any more tools" not in nudge
    assert events.of_type("agent_nudged")[0].data["gathered_evidence"] is False


def test_a_silence_after_gathering_is_told_to_stop_and_answer(workspace):
    (workspace.root / "m.txt").write_text("body", encoding="utf-8")
    events = RecordingEventSink()
    model = ScriptedChatModel(
        [
            calls(tool_call("read_file", path="m.txt")),
            CompletionResult(content="", reasoning="…", finish_reason="stop"),
            answer("done"),
        ]
    )
    _Stage(model=model, tools=catalog_subset("read_file"), workspace=workspace, events=events).run("go")

    nudge = model.requests[2]["messages"][-1]["content"]
    assert "do not call any more tools" in nudge
    assert events.of_type("agent_nudged")[0].data["gathered_evidence"] is True


def test_nudging_is_bounded(workspace):
    silent = CompletionResult(content="", reasoning="…", finish_reason="stop")
    events = RecordingEventSink()
    model = ScriptedChatModel([silent] * 5)
    result = _Stage(
        model=model, tools={}, workspace=workspace, events=events, max_empty_turn_nudges=2
    ).run("go")
    assert result.stop_reason == "empty_answer"
    assert len(events.of_type("agent_nudged")) == 2
    assert model.call_count == 3


def test_running_out_of_output_budget_is_reported_distinctly(workspace):
    """'No room left to answer' needs different advice from 'chose to be silent'."""
    truncated = CompletionResult(content="", reasoning="…", finish_reason="length")
    model = ScriptedChatModel([truncated] * 3)
    result = _Stage(model=model, tools={}, workspace=workspace).run("go")
    assert result.stop_reason == "output_budget_exhausted"


def test_running_out_of_room_after_a_draft_is_still_reported(workspace):
    """DR-019, #20: a draft does not hide a silent turn cut off by the output cap;
    the draft is kept as the text, but the call did not answer."""
    model = ScriptedChatModel(
        [
            calls(tool_call("read_file", path="m.txt"), content="let me look"),
            CompletionResult(content="", reasoning="…", finish_reason="length"),
        ]
    )
    result = _Stage(model=model, tools=catalog_subset("read_file"), workspace=workspace).run("go")
    assert (result.stop_reason, result.content, result.complete) == (
        "output_budget_exhausted", "let me look", False
    )


def test_a_silent_turn_out_of_room_is_not_nudged(workspace):
    """DR-019, #20: asking again would hit the same cap, so the first silent
    `length` turn ends the call, with no nudge and no further request."""
    events = RecordingEventSink()
    truncated = CompletionResult(content="", reasoning="…", finish_reason="length")
    model = ScriptedChatModel([truncated, answer("too late")])
    result = _Stage(model=model, tools={}, workspace=workspace, events=events).run("go")
    assert result.stop_reason == "output_budget_exhausted"
    assert not events.of_type("agent_nudged")
    assert model.call_count == 1


def test_an_execute_stage_out_of_room_is_not_asked_for_changes(workspace):
    """DR-019, #20: the no-changes nudge does not apply to a turn out of room either."""
    events = RecordingEventSink()
    truncated = CompletionResult(content="", reasoning="…", finish_reason="length")
    model = ScriptedChatModel([truncated, answer("too late")])
    stage = _Stage(model=model, tools={}, workspace=workspace, events=events)
    stage.requires_changes = True
    assert stage.run("go").stop_reason == "output_budget_exhausted"
    assert not events.of_type("agent_nudged")


def test_a_forced_answer_out_of_room_is_reported_not_stalled(workspace):
    """DR-019, #20: after a stall the answer is asked for without tools; if that
    reply is cut off by the output cap with no text, the call ran out of room,
    and is reported so rather than as going in circles."""
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")

    class _ReadsThenOutOfRoom(ScriptedChatModel):
        def complete(self, messages, *, tools=None, **kwargs):
            if tools is None:
                return CompletionResult(content="", reasoning="…", finish_reason="length")
            return calls(tool_call("read_file", path="m.txt"), content="still looking")

    stage = _Stage(model=_ReadsThenOutOfRoom([]), tools=catalog_subset("read_file"),
                   workspace=workspace)
    result = stage.run("go")
    assert (result.stop_reason, result.content) == ("output_budget_exhausted", "still looking")


def test_the_forced_answer_is_announced_before_it_is_asked_for(workspace):
    """#79: the nudge for the answer without tools comes before that request, so a person
    sees why the run is waiting, and it says it follows a stall: it has no attempt number,
    and it is not a silent turn."""
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")
    events = RecordingEventSink()
    seen: list[int] = []

    class _ReadsThenAnswers(ScriptedChatModel):
        def complete(self, messages, *, tools=None, **kwargs):
            if tools is None:
                seen.append(len(events.of_type("agent_nudged")))
                return answer("the answer")
            return calls(tool_call("read_file", path="m.txt"))

    stage = _Stage(model=_ReadsThenAnswers([]), tools=catalog_subset("read_file"),
                   workspace=workspace, events=events)
    assert stage.run("go").content == "the answer"
    (nudge,) = events.of_type("agent_nudged")
    assert seen == [1]
    assert nudge.data.get("cause") == "stalled"
    assert "attempt" not in nudge.data


def test_each_nudge_says_what_it_follows(workspace):
    """#79: the terminal words a nudge by its cause; a silent turn is "quiet", an Execute
    stage that changed nothing is "no_changes"."""
    events = RecordingEventSink()
    silent = CompletionResult(content="", reasoning="…", finish_reason="stop")
    stage = _Stage(model=ScriptedChatModel([silent] + [answer("done")] * 4),
                   tools={}, workspace=workspace, events=events)
    stage.requires_changes = True
    stage.run("go")
    assert [e.data.get("cause") for e in events.of_type("agent_nudged")] == [
        "quiet", "no_changes", "no_changes", "no_changes"
    ]


def test_a_turn_with_a_prior_draft_is_still_an_answer(workspace):
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")
    model = ScriptedChatModel(
        [
            calls(tool_call("read_file", path="m.txt"), content="let me look"),
            CompletionResult(content="", finish_reason="stop"),
        ]
    )
    result = _Stage(model=model, tools=catalog_subset("read_file"), workspace=workspace).run("go")
    assert result.stop_reason == "answered"
    assert result.content == "let me look"


@pytest.mark.parametrize("blank", ["\n", "  ", "\n\t \n"])
def test_a_blank_turn_after_a_draft_answers_with_the_draft(workspace, blank):
    """DR-016, #19: a last turn of only whitespace is as empty as "", so the draft
    is the answer rather than the whitespace reported as a successful one."""
    model = ScriptedChatModel(
        [
            calls(tool_call("read_file", path="m.txt"), content="let me look"),
            CompletionResult(content=blank, finish_reason="stop"),
        ]
    )
    result = _Stage(model=model, tools=catalog_subset("read_file"), workspace=workspace).run("go")
    assert (result.content, result.stop_reason) == ("let me look", "answered")


def test_a_blank_turn_with_nothing_drafted_is_an_empty_answer(workspace):
    """DR-016, #19: with no draft, a whitespace-only turn is `empty_answer`, and
    the result carries no text rather than the whitespace."""
    blank = CompletionResult(content="\n", finish_reason="stop")
    model = ScriptedChatModel([blank, blank, blank])
    result = _Stage(model=model, tools={}, workspace=workspace).run("go")
    assert (result.content, result.stop_reason, result.complete) == ("", "empty_answer", False)


def test_is_empty_distinguishes_a_tool_call_from_nothing():
    assert CompletionResult(content="").is_empty
    assert CompletionResult(content="   ").is_empty
    assert not CompletionResult(content="x").is_empty
    assert not CompletionResult(tool_calls=(ToolCall("c", "read_file"),)).is_empty


# -- control-token filtering ---------------------------------------------------------


def test_a_marker_split_across_deltas_is_still_stripped():
    filt = _ControlTokenFilter()
    pieces = ["I need ", "<|", "channel", ">", "to think", "<|end|>", " now"]
    assert "".join(filt.feed(p) for p in pieces) + filt.flush() == "I need to think now"


def test_literal_angle_brackets_in_prose_survive():
    filt = _ControlTokenFilter()
    assert "".join(filt.feed(p) for p in ["if a < b ", "and c ", "> d"]) + filt.flush() == (
        "if a < b and c > d"
    )


def test_an_unterminated_marker_is_released_rather_than_swallowing_everything():
    filt = _ControlTokenFilter()
    text = "start <| " + "x" * 100
    assert "x" * 100 in filt.feed(text) + filt.flush()


def test_the_answer_channel_is_not_filtered(monkeypatch):
    lines = [
        'data: {"choices":[{"delta":{"content":"use <|typing|> syntax"}}]}',
        'data: {"choices":[{"delta":{},"finish_reason":"stop"}]}',
        "data: [DONE]",
    ]
    monkeypatch.setattr("urllib.request.urlopen", lambda request, timeout=None: _sse(lines))
    final = list(
        OpenAICompatibleChatModel(
            InferenceSettings(base_url="http://x/v1", model="m")
        ).stream([])
    )[-1].result
    assert final.content == "use <|typing|> syntax"


# -- a stream that drops part-way (DR-014, amended; #22) ----------------------


class _DroppedThenResent(ScriptedChatModel):
    """Streams "Let me", then the stream drops and the round is sent again."""

    def stream(self, messages, **kwargs):
        self.requests.append({"messages": messages})
        yield StreamChunk(content="Let me")
        yield StreamChunk(resent=True)
        yield StreamChunk(content="The answer is 4.")
        yield StreamChunk(result=answer("The answer is 4."))


def test_a_resent_stream_is_said_before_the_answer_that_replaces_it(workspace):
    """#22: `_stream_round` emits `stream_resent` where the stream was sent again, after the
    cut-off text and before the re-sent answer, and the loop acts on that answer."""
    events = RecordingEventSink()
    order: list[str] = []

    class _Sink:
        def emit(self, event):
            events.emit(event)
            order.append(f"event:{event.type}")

    stage = _Stage(model=_DroppedThenResent([]), tools={}, workspace=workspace, events=_Sink())
    stream = stage.stream("what is 2 + 2?")
    for text in stream:
        order.append(f"text:{text}")
    assert [o for o in order if o != "event:round_usage"] == [
        "text:Let me", "event:stream_resent", "text:The answer is 4."]
    (resent,) = events.of_type("stream_resent")
    assert "the text above was cut off, and the answer below replaces it" in resent.message
    assert stream.result.content == "The answer is 4."


def test_the_stream_marks_the_resend_before_it_is_sent():
    """#22: the `resent` chunk comes before the re-sent request goes out, so the wait for it is
    explained while it lasts; a drop before any text gets no mark."""
    from unittest import mock

    from logic.inference.openai_compatible import OpenAICompatibleChatModel

    class _Dropping:
        def __init__(self, text):
            self.text = text

        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

        def __iter__(self):
            if self.text == "(reasoning)":
                # Only reasoning streamed: no answer text on screen to mark.
                yield b'data: {"choices":[{"delta":{"reasoning_content":"hmm"}}]}\n'
            elif self.text:
                yield (b'data: {"choices":[{"delta":{"content":"' + self.text.encode() + b'"}}]}\n')
            raise ConnectionResetError("connection reset")

    for shown in ("Hel", "", "(reasoning)"):
        chat = OpenAICompatibleChatModel(InferenceSettings(base_url="http://x", model="m"))
        second = {"choices": [{"message": {"content": "Goodbye"}, "finish_reason": "stop"}]}
        seen: list[str] = []
        with mock.patch("urllib.request.urlopen", return_value=_Dropping(shown)), \
                mock.patch.object(OpenAICompatibleChatModel, "_post",
                                  side_effect=lambda *a, seen=seen, second=second, **k:
                                  seen.append("post") or second):
            for chunk in chat.stream([{"role": "user", "content": "hi"}]):
                seen.append("resent" if chunk.resent else "result" if chunk.result else
                            f"text:{chunk.content}" if chunk.content else "reasoning")
        # Reasoning alone is not answer text on screen: no mark after it.
        before = {"Hel": ["text:Hel", "resent"], "": [], "(reasoning)": ["reasoning"]}[shown]
        expected = before + ["post", "text:Goodbye", "result"]
        assert seen == expected


def test_a_resent_reasoning_chain_is_marked_off_from_the_cut_off_one():
    """#22: a stream that drops while reasoning shows no answer text, so it gets no `resent`
    mark; the re-sent answer's reasoning is shown, after a line on the reasoning channel saying
    the reasoning above was cut off, so the two chains do not run together."""
    from unittest import mock

    from logic.inference.openai_compatible import OpenAICompatibleChatModel

    class _ReasoningThenDrop:
        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

        def __iter__(self):
            yield b'data: {"choices":[{"delta":{"reasoning_content":"First I should check"}}]}\n'
            raise ConnectionResetError("connection reset")

    chat = OpenAICompatibleChatModel(InferenceSettings(base_url="http://x", model="m"))
    second = {"choices": [{"message": {"content": "Goodbye", "reasoning_content": "The user wants"},
                           "finish_reason": "stop"}]}
    with mock.patch("urllib.request.urlopen", return_value=_ReasoningThenDrop()), \
            mock.patch.object(OpenAICompatibleChatModel, "_post", return_value=second):
        chunks = list(chat.stream([{"role": "user", "content": "hi"}]))
    assert not any(c.resent for c in chunks)
    reasoning = [c.reasoning for c in chunks if c.reasoning]
    assert reasoning[0] == "First I should check" and reasoning[-1] == "The user wants"
    assert "the reasoning above was cut off" in reasoning[1]
    assert [c.content for c in chunks if c.content] == ["Goodbye"]
