/-
DR-037: The Dashboard Has an Inspector That Shows the Run in Full; the Conversation Stays Compact.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-037.toml`, with their reasons:
* DR-037.c5: Responsive layout of the dashboard page.
* DR-037.c6: Superseded by DR-055: a run's steps are kept with its turn (TurnRecord.trace) and read back by GET /api/steps.

Amended by DR-055: c6 is stated as written (`stepsNotPersisted`), and `superseded_by_DR_055`
proves it cannot hold beside DR-055.c1. The headline keeps what DR-037 still decides in code:
the tool events carry what an inspector needs.
-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.DR.DR055

namespace AutoSE.DR.DR_037
open AutoSE.Session.Steps

/-- "`tool_called` and `tool_completed` both carry the call's `call_id`, so a result is matched to its call without guessing." (DR-037.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Facts.call_id_on_both

/-- "`preview`: the result the model was handed, up to 1,200 characters (`TOOL_PREVIEW_CHARS`)." (DR-037.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Facts.preview_is_prefix

/-- "`failed`: whether the result is an error." (DR-037.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Facts.failed_flag

/-- "`elapsed_ms`: how long the tool took." (DR-037.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Facts.elapsed_reported

/-- "A finished turn's steps are not persisted, so a page opened afterwards shows the receipt
but no step list." (DR-037.c6, as written; superseded by DR-055): whatever a run does and however
it ends, it leaves no trace. -/
def stepsNotPersisted : Prop := ∀ (r : Recorder) (e : Exit), (runTraced r id e).1 = none

/-- DR-037.c6 as written and DR-055.c1 cannot both hold. -/
theorem superseded_by_DR_055 : ¬ (stepsNotPersisted ∧ DR_055.c1) := by
  rintro ⟨h, h'⟩
  have := (h' {} id (fun _ hx => hx) .returned).1
  rw [h {} .returned] at this
  cases this

/-- DR-037 decides, of what is code: `tool_called` and `tool_completed` share the call's
`call_id`, and `tool_completed` carries the bounded preview, whether it failed and how long it
took, so an inspector can show each call in full. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4

/-- **DR-037**, the headline. -/
@[dr_claim "DR-037"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Facts.call_id_on_both, @AutoSE.Dashboard.Facts.preview_is_prefix, @AutoSE.Dashboard.Facts.failed_flag, @AutoSE.Dashboard.Facts.elapsed_reported⟩

end AutoSE.DR.DR_037

