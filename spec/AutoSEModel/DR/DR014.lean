/-
DR-014: Streaming Rounds Carry Their Own Tool Calls (One Generation per Round).

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.AgentLoop.StoppedReply
import AutoSEModel.AgentLoop.Stream
import AutoSEModel.Providers.Network

namespace AutoSE.DR.DR_014

/-- "the **final** chunk of every stream carries `StreamChunk.result`, a fully assembled `CompletionResult` equivalent to what `complete()` would have returned for the same request — content, tool calls, usage, and finish reason." (DR-014.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.stream_calls_equal_complete

/-- "in particular stitching tool-call arguments back together across chunks, which are addressed by `index` rather than by `id` — is the responsibility of the provider implementation, at the DR-006 integration boundary." (DR-014.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.stitched_by_index

/-- "A streaming round never issues a second request to recover its tool calls, and the text the user sees is the text of the turn the loop acted on; the one exception is a stream that drops part-way, which is sent again once, with the text already shown marked as cut off and the re-sent answer shown below the mark." (DR-014.c3) -/
def c3 : Prop := type_of% @AutoSE.AgentLoop.resent_once_and_marked

/-- "A provider that ends a stream without a usable terminal state yields an empty result for that round, and the stream is not re-sent. The loop treats it like any silent turn: DR-019 nudges the model, and the call ends `empty_answer` (DR-016)." (DR-014.c4) -/
def c4 : Prop := type_of% @AutoSE.AgentLoop.empty_stream_is_a_silent_turn

/-- "The reference `openai-compatible` implementation already does exactly this when a backend rejects `stream: true`, so a non-SSE backend remains fully usable." (DR-014.c5) -/
def c5 : Prop := type_of% @AutoSE.Providers.Network.refused_stream_falls_back

/-- "The `tool_call_malformed` event follows it before any text of the next round" (DR-014.c6) -/
def c6 : Prop := type_of% @AutoSE.AgentLoop.StoppedReply.retried_round_marked

/-- "When no later reply is malformed, the text streamed after the last such line comes only from the replies that followed it." (DR-014.c7) -/
def c7 : Prop := type_of% @AutoSE.AgentLoop.StoppedReply.after_last_mark_from_later_rounds

/-- "The provider then sends the round again, once, as a non-streaming request" (DR-014.c8) -/
def c8 : Prop := type_of% @AutoSE.AgentLoop.resent_once_and_marked

/-- "A stream that drops before any answer text was shown (reasoning alone does not count) is sent
again with no mark, since no answer text on screen needs one." (DR-014.c9) -/
def c9 : Prop := type_of% @AutoSE.AgentLoop.resent_once_and_marked

/-- DR-014 decides: one streamed generation per round: its final chunk carries the assembled result,
the provider stitching tool calls by index, so no second request recovers them; a stream that
ends unusably is an empty round, not resent, a non-streaming backend still works, and the text
shown after a malformed reply comes only from the replies that followed it. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9

/-- **DR-014**, the headline. -/
@[dr_claim "DR-014"]
theorem holds : spec :=
  ⟨@AutoSE.AgentLoop.stream_calls_equal_complete, @AutoSE.AgentLoop.stitched_by_index, @AutoSE.AgentLoop.resent_once_and_marked, @AutoSE.AgentLoop.empty_stream_is_a_silent_turn, @AutoSE.Providers.Network.refused_stream_falls_back, @AutoSE.AgentLoop.StoppedReply.retried_round_marked, @AutoSE.AgentLoop.StoppedReply.after_last_mark_from_later_rounds, @AutoSE.AgentLoop.resent_once_and_marked, @AutoSE.AgentLoop.resent_once_and_marked⟩

end AutoSE.DR.DR_014

