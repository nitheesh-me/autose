/-
DR-019: Nudge a Silent Turn Rather Than Restarting the Stage.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.AgentLoop.Loop

namespace AutoSE.DR.DR_019

/-- "When a turn returns no content and no tool call, and nothing has been drafted earlier in the call, the shared agent loop appends a short user turn asking for the final answer — **within the same call**, so every tool result already gathered is still in context — and continues the loop." (DR-019.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.silent_turn_nudged

/-- "**After at least one tool call** — the model has what it needs; it is told not to call further tools and to write the complete response now." (DR-019.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.silent_turn_nudged

/-- "**Before any tool call** — nothing has been gathered, so it is told to start: read what it needs from the workspace, then write the response." (DR-019.c3) -/
def c3 : Prop := type_of% @AutoSE.AgentLoop.silent_turn_nudged

/-- "This is bounded at two nudges per agent call by default. After that the call ends with its existing `empty_answer` outcome and the stage-level retry takes over as before" (DR-019.c4) -/
def c4 : Prop := type_of% @AutoSE.AgentLoop.silent_nudged_twice_everywhere

/-- "The nudge is emitted as an `agent_nudged` event" (DR-019.c5) -/
def c5 : Prop := type_of% @AutoSE.AgentLoop.silent_turn_nudged

/-- "A turn stopped by the output cap (`finish_reason: "length"`) gets the distinct outcome `output_budget_exhausted` rather than `empty_answer`." (DR-019.c6) -/
def c6 : Prop := type_of% @AutoSE.AgentLoop.out_of_room_ends_the_call

/-- "A nudge is not a re-invocation: it is a continuation of one call that has produced nothing to inherit." (DR-019.c7) -/
def c7 : Prop := type_of% @AutoSE.AgentLoop.silent_turn_nudged

/-- "A silent turn stopped by the output cap is not nudged, by either nudge (the silent-turn nudge above or an Execute stage's "make the changes" nudge), and a draft earlier in the call does not turn it into an answer: the call ends `output_budget_exhausted` in that round, with the draft, if any, as its text. The same holds for the answer asked for without tools after a stall (DR-030): cut off by the output cap, it ends the call `output_budget_exhausted`, not `stalled`." (DR-019.c8) -/
def c8 : Prop := type_of% @AutoSE.AgentLoop.out_of_room_ends_the_call

/-- DR-019 decides: a silent turn with nothing drafted is answered within the same call by a short
nudge (write the answer after a tool call, start reading before one), at most twice, recorded as
an event; a turn stopped by the output cap is not nudged and ends as output_budget_exhausted. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8

/-- **DR-019**, the headline. -/
@[dr_claim "DR-019"]
theorem holds : spec :=
  ⟨@AutoSE.AgentLoop.silent_turn_nudged, @AutoSE.AgentLoop.silent_turn_nudged, @AutoSE.AgentLoop.silent_turn_nudged, @AutoSE.AgentLoop.silent_nudged_twice_everywhere, @AutoSE.AgentLoop.silent_turn_nudged, @AutoSE.AgentLoop.out_of_room_ends_the_call, @AutoSE.AgentLoop.silent_turn_nudged, @AutoSE.AgentLoop.out_of_room_ends_the_call⟩

end AutoSE.DR.DR_019

