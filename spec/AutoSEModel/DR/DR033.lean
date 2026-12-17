/-
DR-033: The Dashboard's Live View Survives a Reload, and Shows Usage as It Is Spent.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-033.toml`, with their reasons:
* DR-033.c6: Browser-side rendering in gui/static/app.js.
* DR-033.c8: Superseded by the #181 amendment (DR-033.c10): a full timeline keeps each `stage_started` too, so the entry it drops is the oldest that is neither the first, nor `workflow_started`, nor a `stage_started`.
  Stated as written (`dropsOldestNotWorkflowStarted`) and refuted by its successor
  (`drop_rule_superseded`).
-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Live
import AutoSEModel.DR.DR033Py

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

open AutoSE.Dashboard.Live in
/-- "a full timeline drops its oldest entry that is neither the first nor `workflow_started`"
(DR-033.c8, as written; superseded by the #181 amendment, DR-033.c10): a `stage_started` is
dropped like any other entry. -/
def dropsOldestNotWorkflowStarted : Prop :=
  ∀ (st : LiveSt) (k h x : Kind) (pre post : List Kind),
    timelineLimit ≤ st.timeline.length → st.timeline = h :: pre ++ x :: post →
    (∀ y ∈ pre, y = .workflowStarted) → x ≠ .workflowStarted → streamed k = false →
    (record st k []).timeline = h :: pre ++ post ++ [k]

open AutoSE.Dashboard.Live in
/-- DR-033.c8 as written and DR-033.c10 cannot both hold: a full timeline whose oldest droppable
entry is a `stage_started` keeps it and drops the next entry instead. -/
theorem drop_rule_superseded : ¬ (dropsOldestNotWorkflowStarted ∧ c10) := by
  rintro ⟨h8, h10⟩
  let rest : List Kind := List.replicate 399 (.other 0)
  let st : LiveSt := { timeline := .workflowStarted :: .stageStarted :: .other 0 :: rest }
  have hlen : timelineLimit ≤ st.timeline.length := by
    simp only [st, rest, List.length_cons, List.length_replicate, timelineLimit]; omega
  have a := h8 st (.other 1) .workflowStarted .stageStarted [] (.other 0 :: rest) hlen rfl
    (by simp) (by decide) rfl
  have b := h10 st (.other 1) .workflowStarted (.other 0) [.stageStarted] rest hlen rfl
    (by decide) rfl rfl
  rw [a] at b
  have h2 := congrArg (fun l => l[1]?) b
  simp only [List.nil_append, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.some.injEq] at h2
  cases h2

/-- DR-033 decides: the bridge keeps each open session's timeline: every event but the two
streaming deltas, bounded at 400 entries, dropping the oldest that is not the first,
`workflow_started` or a `stage_started` (and the oldest `stage_started` only when nothing else can
go), plus a 6,000-character tail of the stage output and the reasoning, reset each turn; the
rail's summaries carry no timeline; recording and publishing happen under one lock, so a snapshot
replayed then streamed shows each event exactly once, and a reload, a second tab or a switch mid-
run shows the stages; and every completion reports its round's token use. -/
def spec : Prop := (c1 ∧ c10 ∧ c11 ∧ c2 ∧ c3) ∧ (c4 ∧ c5 ∧ c9) ∧ c7

/-- **DR-033**, the headline. -/
@[dr_claim "DR-033"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Dashboard.Live.workflow_started_survives, @AutoSE.Dashboard.Live.full_timeline_drops_oldest_unpinned, @AutoSE.Dashboard.Live.all_pinned_drops_oldest_stage_started, @AutoSE.Dashboard.Live.stream_tails_bounded, @AutoSE.Dashboard.Facts.rail_rows_stay_small⟩, ⟨@AutoSE.Dashboard.Live.snapshot_consistent, @AutoSE.Dashboard.Live.each_event_once, @AutoSE.Dashboard.Live.stages_survive⟩, @AutoSE.Dashboard.Facts.round_usage_fields⟩

end AutoSE.DR.DR_033

