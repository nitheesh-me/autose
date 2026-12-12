/-
DR-033: The Dashboard's Live View Survives a Reload, and Shows Usage as It Is Spent.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-033.toml`, with their reasons:
* DR-033.c6: Browser-side rendering in gui/static/app.js.
* DR-033.c8: Superseded by the #181 amendment (DR-033.c10): a full timeline keeps each `stage_started` too, so the entry it drops is the oldest that is neither the first, nor `workflow_started`, nor a `stage_started`.
-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Live

namespace AutoSE.DR.DR_033

/-- "every event except the two streaming deltas (`agent_reasoning_delta`, `stage_output_delta`), up to 400 entries. When full, the oldest entry after the first is dropped, so `workflow_started` survives." (DR-033.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Live.workflow_started_survives

/-- "The deltas are kept as a 6,000-character **tail** of the current stage's output and of the reasoning. All of it resets when the next turn starts." (DR-033.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Live.stream_tails_bounded

/-- "The rail's per-session summaries do not, so six open sessions do not put six timelines on the socket." (DR-033.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Facts.rail_rows_stay_small

/-- "An event is recorded into the timeline and published to the bus under one lock. The snapshot reads the timeline and the bus sequence under that same lock." (DR-033.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Live.snapshot_consistent

/-- "replaying the timeline and then streaming draws each event exactly once." (DR-033.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Live.each_event_once

/-- "`BaseAgent` emits `round_usage` after every completion with the stage, the round, that round's `prompt_tokens` and `completion_tokens`, and the budget's own `estimated_input_tokens` and `context_limit`." (DR-033.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Facts.round_usage_fields

/-- "A reload, a second tab, or switching to a session mid-run shows the stages" (DR-033.c9) -/
def c9 : Prop := type_of% @AutoSE.Dashboard.Live.stages_survive

/-- "A full timeline also keeps each `stage_started`, which marks its station: it drops its oldest entry that is neither the first, nor `workflow_started`, nor a `stage_started`." (DR-033.c10) -/
def c10 : Prop := type_of% @AutoSE.Dashboard.Live.full_timeline_drops_oldest_unpinned

/-- "Only if every later entry is one of those does it drop the oldest `stage_started`, so the timeline stays bounded." (DR-033.c11) -/
def c11 : Prop := type_of% @AutoSE.Dashboard.Live.all_pinned_drops_oldest_stage_started

/-- DR-033 decides: The Dashboard's Live View Survives a Reload, and Shows Usage as It Is Spent. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c7 ∧ c9 ∧ c10 ∧ c11

/-- **DR-033**, the headline. -/
@[dr_claim "DR-033"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Live.workflow_started_survives, @AutoSE.Dashboard.Live.stream_tails_bounded, @AutoSE.Dashboard.Facts.rail_rows_stay_small, @AutoSE.Dashboard.Live.snapshot_consistent, @AutoSE.Dashboard.Live.each_event_once, @AutoSE.Dashboard.Facts.round_usage_fields, @AutoSE.Dashboard.Live.stages_survive, @AutoSE.Dashboard.Live.full_timeline_drops_oldest_unpinned, @AutoSE.Dashboard.Live.all_pinned_drops_oldest_stage_started⟩

end AutoSE.DR.DR_033

