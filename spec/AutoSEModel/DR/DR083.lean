/-
DR-083: Craft and Forge Have No Validate Stage; Execute Checks Its Own Work.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.SmallModels.Claims

namespace AutoSE.DR.DR_083

/-- "**`craft` is Plan → Execute; `forge` is Design → Plan → Execute.**" (DR-083.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Facts.no_validate_stage

/-- "The final answer is Execute's summary and the ledger as Execute left it (`Implemented`, `In Progress` or `Blocked`); nothing is marked `Verified`." (DR-083.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Facts.nothing_marked_verified

/-- "The run ends when Execute reports." (DR-083.c3) -/
def c3 : Prop := type_of% @AutoSE.SmallModels.ends_after_execute

/-- "The constructor's "has no validation stage to gate on" error is removed; with no Validate in the list, the runner already completes after its last stage." (DR-083.c4) -/
def c4 : Prop := type_of% @AutoSE.SmallModels.no_validate_required

/-- "It says nothing checks the work after it, so before finishing it checks the work against the original request, not only the plan, by running what it changed and fixing what fails, and leaves no test data or scratch files in the user's files." (DR-083.c5) -/
def c5 : Prop := type_of% @AutoSE.SmallModels.execute_checks_own_work

/-- "Its prompt no longer says a later stage will verify its claims." (DR-083.c6) -/
def c6 : Prop := type_of% @AutoSE.SmallModels.no_later_check_promised

/-- "a file the request asks to add to or create that does not exist yet is part of the plan, not a reason to stop." (DR-083.c7) -/
def c7 : Prop := type_of% @AutoSE.SmallModels.plan_missing_file_sentence

/-- "The Validate stage itself (`VALIDATE` in `stages.py`, `verdict.py`, the loopback code in `staged.py`) is left in place, unused, until this is confirmed" (DR-083.c8) -/
def c8 : Prop := type_of% @AutoSE.SmallModels.validate_left_unused

/-- "The paragraph about findings sent back by Validate is removed." (DR-083.c9) -/
def c9 : Prop := type_of% @AutoSE.SmallModels.no_later_check_promised

/-- DR-083 decides: `craft` is Plan → Execute and `forge` is Design → Plan → Execute: the run ends
when Execute reports, with its summary and ledger and nothing marked verified; Execute checks its
own work against the request because nothing checks it after; the Validate code is left in
place, unused. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9

/-- **DR-083**, the headline. -/
@[dr_claim "DR-083"]
theorem holds : spec :=
  ⟨@AutoSE.Pipeline.Facts.no_validate_stage, @AutoSE.Pipeline.Facts.nothing_marked_verified, @AutoSE.SmallModels.ends_after_execute, @AutoSE.SmallModels.no_validate_required, @AutoSE.SmallModels.execute_checks_own_work, @AutoSE.SmallModels.no_later_check_promised, @AutoSE.SmallModels.plan_missing_file_sentence, @AutoSE.SmallModels.validate_left_unused, @AutoSE.SmallModels.no_later_check_promised⟩

end AutoSE.DR.DR_083

