/-
DR-009: Bound Agent Loops with Time Budgets and Iteration Caps.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Messages
import AutoSEModel.Pipeline.Runner
import AutoSEModel.Staged
import AutoSEModel.DR.DR009Py

namespace AutoSE.DR.DR_009

/-- "every one of them now defaults to unlimited, and a user-held stop replaces the default numbers." (DR-009.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Facts.defaults_unlimited

/-- "a configurable cap on how many times the verifying stage may send work back before the runner stops the workflow itself, independent of what the verifying stage's own verdict says." (DR-009.c2) -/
def c2 : Prop := type_of% @AutoSE.Staged.cap_counts_send_backs

/-- "An overall wall-clock time budget** for the request" (DR-009.c3) -/
def c3 : Prop := type_of% @AutoSE.Staged.request_bounded

/-- "Exhausting either bound is treated as a distinct, typed failure outcome (not an ordinary exception), and the runner does not present a task as completed/successful when either bound is hit" (DR-009.c4) -/
def c4 : Prop := type_of% @AutoSE.Staged.completed_within_bounds

/-- "A stage that cannot produce a valid output because of context-budget failure (see DR-010) is likewise raised as a typed stage failure rather than allowed to silently produce a degraded artifact." (DR-009.c5) -/
def c5 : Prop := type_of% @AutoSE.Pipeline.Runner.context_overflow_fails_stage

/-- "manual cancellation is implemented rather than merely "available" — cooperative, keeping the partial result, offered by every Adapter" (DR-009.c6) -/
def c6 : Prop := type_of% @AutoSE.Pipeline.Facts.cancellation_offered_and_kept

/-- "so a stage overruns the budget by at most one such wait." (DR-009.c7) -/
def c7 : Prop := type_of% @AutoSE.Staged.stage_end_bounded

/-- "The stop is reported through `agent_cancelled` with the reason "the time budget ran out", and the run ends `time_budget_exhausted`, naming what was kept and the files already changed, as a stopped run does (DR-030), and keeping nothing of the stopped stage, as a person's stop keeps nothing of it." (DR-009.c8) -/
def c8 : Prop := type_of% @AutoSE.Pipeline.Messages.time_budget_stop

/-- "If both have happened when the stage first sees its stop, the person's stop wins." (DR-009.c9) -/
def c9 : Prop := type_of% @AutoSE.Staged.person_stop_wins

/-- DR-009 decides: the runner bounds a workflow with a cap on validation send-backs and a
wall-clock budget, unlimited by default since DR-030 with the person's stop in their place;
exhausting a bound, or a context budget a stage cannot meet, is a typed failure never shown as
completed; a stop is cooperative and keeps the partial result, overruns the budget by at most
one wait, and the person's stop wins over the budget's. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9

/-- **DR-009**, the headline. -/
@[dr_claim "DR-009"]
theorem holds : spec :=
  ⟨@AutoSE.Pipeline.Facts.defaults_unlimited, @AutoSE.Staged.cap_counts_send_backs, @AutoSE.Staged.request_bounded, @AutoSE.Staged.completed_within_bounds, @AutoSE.Pipeline.Runner.context_overflow_fails_stage, @AutoSE.Pipeline.Facts.cancellation_offered_and_kept, @AutoSE.Staged.stage_end_bounded, @AutoSE.Pipeline.Messages.time_budget_stop, @AutoSE.Staged.person_stop_wins⟩

end AutoSE.DR.DR_009

