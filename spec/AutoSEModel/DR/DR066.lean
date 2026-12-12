/-
DR-066: A No-Op Entry in an Edit Batch Is Skipped, Not Fatal.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Tools.EditClaims

namespace AutoSE.DR.DR_066

/-- "An entry whose `old_str` equals its `new_str` is skipped. The other entries are validated and applied exactly as DR-007 describes, and the result names the skipped entries" (DR-066.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Edit.noop_skipped

/-- "A batch made up only of such entries is still an error, because the model believes it changed the file and has to be told it did not." (DR-066.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Edit.all_noop_error

/-- "The error says whether that text is already in the file." (DR-066.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Edit.noop_error_says_present

/-- "Every other problem still rejects the whole batch." (DR-066.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.Edit.other_problem_rejects

/-- "The file content is identical to what applying the no-op would give. Nothing the model meant to change is lost or partly applied." (DR-066.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Edit.noop_is_identity

/-- "A no-op entry is no longer checked for matching once. If its `old_str` does not occur in the file, nothing reports it." (DR-066.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Edit.absent_noop_unreported

/-- DR-066 decides: A No-Op Entry in an Edit Batch Is Skipped, Not Fatal. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6

/-- **DR-066**, the headline. -/
@[dr_claim "DR-066"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.Edit.noop_skipped, @AutoSE.Tools.Edit.all_noop_error, @AutoSE.Tools.Edit.noop_error_says_present, @AutoSE.Tools.Edit.other_problem_rejects, @AutoSE.Tools.Edit.noop_is_identity, @AutoSE.Tools.Edit.absent_noop_unreported⟩

end AutoSE.DR.DR_066

