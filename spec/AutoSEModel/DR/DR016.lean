/-
DR-016: A Reasoning Model's Chain of Thought Is a Separate, Non-Replayed Channel.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-016.toml`, with their reasons:
* DR-016.c8: Terminal rendering: how the activity indicator labels a stage's draft text. Tested in Python (tests/model/test_findings_agentloop.py).
-/
import AutoSEModel.AgentLoop.Loop
import AutoSEModel.AgentLoop.Stream
import AutoSEModel.DR.DR016Py

namespace AutoSE.DR.DR_016

/-- "The provider implementation reads whichever of the known non-standard fields the runtime used and populates them." (DR-016.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.reasoning_read_from_any_field

/-- "`CompletionResult.to_message()` — the assistant message appended to the running history — deliberately omits reasoning." (DR-016.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.to_message_omits_reasoning

/-- "The agent loop consumes reasoning deltas and re-emits them as `agent_reasoning_delta` events." (DR-016.c3) -/
def c3 : Prop := type_of% @AutoSE.AgentLoop.reasoning_deltas_are_events

/-- "A turn with no answer text and no tool call gets the distinct stop reason `empty_answer` rather than being reported as a successful blank response" (DR-016.c4) -/
def c4 : Prop := type_of% @AutoSE.AgentLoop.answered_is_not_blank

/-- "Template markers are stripped from the reasoning channel by a filter that holds text back from an opening `<|` until its closing `>` arrives, so a marker split across deltas is still caught." (DR-016.c5) -/
def c5 : Prop := type_of% @AutoSE.AgentLoop.split_marker_caught

/-- "A held-back fragment that never closes is released after a bounded length, so literal `<` in prose is not swallowed." (DR-016.c6) -/
def c6 : Prop := type_of% @AutoSE.AgentLoop.held_fragment_bounded

/-- "Only the reasoning channel is filtered: the answer channel is passed through untouched, because a legitimate answer may contain those characters." (DR-016.c7) -/
def c7 : Prop := type_of% @AutoSE.AgentLoop.answer_channel_untouched

/-- "Every reasoning text goes through the filter: Ollama's `thinking`, read by its native `/api/chat` reader, as much as the OpenAI-compatible fields, and the reasoning of a non-streamed reply as much as a streamed one." (DR-016.c9) -/
def c9 : Prop := type_of% @AutoSE.AgentLoop.every_reasoning_filtered

/-- "An over-long fragment is released only up to its last `<|`, which stays held when what follows it fits the bound, so a marker that opens at the end of a long fragment and closes in the next delta is still caught." (DR-016.c10) -/
def c10 : Prop := type_of% @AutoSE.AgentLoop.release_holds_last_open

/-- "A `<|` whose `>` comes 64 or more characters later is literal text, so prose between it and a far `>` is not swallowed." (DR-016.c11) -/
def c11 : Prop := type_of% @AutoSE.AgentLoop.far_close_is_literal

/-- DR-016 decides: a reasoning model's chain of thought is its own channel: read from whichever
field the runtime uses, streamed as its own events, never replayed into the history, filtered of
template markers (bounded, so literal `<` survives) while the answer passes untouched; a turn
with neither answer nor tool call is `empty_answer`. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c9 ∧ c10 ∧ c11

/-- **DR-016**, the headline. -/
@[dr_claim "DR-016"]
theorem holds : spec :=
  ⟨@AutoSE.AgentLoop.reasoning_read_from_any_field, @AutoSE.AgentLoop.to_message_omits_reasoning, @AutoSE.AgentLoop.reasoning_deltas_are_events, @AutoSE.AgentLoop.answered_is_not_blank, @AutoSE.AgentLoop.split_marker_caught, @AutoSE.AgentLoop.held_fragment_bounded, @AutoSE.AgentLoop.answer_channel_untouched, @AutoSE.AgentLoop.every_reasoning_filtered, @AutoSE.AgentLoop.release_holds_last_open, @AutoSE.AgentLoop.far_close_is_literal⟩

end AutoSE.DR.DR_016

