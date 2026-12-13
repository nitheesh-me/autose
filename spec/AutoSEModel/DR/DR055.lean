/-
DR-055: A Run's Steps and Usage Are Kept With It.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Session.Steps
import AutoSEModel.Session.Store
import AutoSEModel.DR.DR055Py

namespace AutoSE.DR.DR_055

/-- "It is armed when a turn starts and gives up a `RunTrace` when the workflow returns, raises or is stopped." (DR-055.c1) -/
def c1 : Prop := type_of% @AutoSE.Session.Steps.trace_given_up_on_every_exit

/-- "A refused call, which never reaches the executor, is kept as a step with the refusal's reason." (DR-055.c2) -/
def c2 : Prop := type_of% @AutoSE.Session.Steps.refused_call_kept

/-- "Stage artifacts and the validator's feedback, which DR-026 already keeps off disk (the route stores the shape, not the words); reasoning text; streamed output." (DR-055.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.Steps.artifacts_feedback_reasoning_left_out

/-- "An argument value is cut at 200 characters, nested values at three levels and twenty items; a result preview keeps its first 400 and last 200 characters" (DR-055.c4) -/
def c4 : Prop := type_of% @AutoSE.Session.Steps.arguments_and_previews_bounded

/-- "A turn keeps at most 200 steps and 400 rounds: past that, the first half and the most recent, with a count of what was dropped and where." (DR-055.c5) -/
def c5 : Prop := type_of% @AutoSE.Session.Steps.head_and_tail_kept

/-- "A session file spends at most 2 MiB on traces, newest turn first; an older turn past that keeps its stage times and the counts. A stored trace is read back through the same caps and keeps only known fields." (DR-055.c6) -/
def c6 : Prop := type_of% @AutoSE.Session.Store.trace_past_budget_keeps_counts

/-- "a session written before this loads with `None`, and a turn without a trace writes no `trace` key. `restore()` carries it; nothing reads it into `SessionMemory` or a prompt." (DR-055.c7) -/
def c7 : Prop := type_of% @AutoSE.Session.Steps.trace_optional_and_kept_out_of_memory

/-- "`GET /api/steps?session=…&turn=N` returns one turn's steps, rounds, stage times and ledger, the latest turn without `turn`; 404 for a turn that does not exist, 400 for one that is not a number." (DR-055.c8) -/
def c8 : Prop := type_of% @AutoSE.Session.Steps.steps_endpoint

/-- "Per tool call: the tool, its arguments, the stage, `done` / `failed` / `refused`, the elapsed
milliseconds, and the result preview the event carried." (DR-055.c9) -/
def c9 : Prop := type_of% @step_keeps_what_the_event_carried

/-- DR-055 decides: a run's steps are recorded from its start to however it ends, refused calls
included, bounded in size, count and storage (newest first), kept with the turn and read back
through `GET /api/steps`; stored traces stay out of the model's memory. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9

/-- **DR-055**, the headline. -/
@[dr_claim "DR-055"]
theorem holds : spec :=
  ⟨@AutoSE.Session.Steps.trace_given_up_on_every_exit, @AutoSE.Session.Steps.refused_call_kept, @AutoSE.Session.Steps.artifacts_feedback_reasoning_left_out, @AutoSE.Session.Steps.arguments_and_previews_bounded, @AutoSE.Session.Steps.head_and_tail_kept, @AutoSE.Session.Store.trace_past_budget_keeps_counts, @AutoSE.Session.Steps.trace_optional_and_kept_out_of_memory, @AutoSE.Session.Steps.steps_endpoint, step_keeps_what_the_event_carried⟩

end AutoSE.DR.DR_055

