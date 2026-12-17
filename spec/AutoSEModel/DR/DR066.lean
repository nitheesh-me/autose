/-
DR-066: A No-Op Entry in an Edit Batch Is Skipped, Not Fatal.

Every rule of the decision as a named `Prop` (the statement of the theorem that proves it),
each quoting the sentence it states. The headline: a batch with no failing entry either applies
its other entries and names the no-ops (c1, c5, c6) or, when nothing is left, is an error that
says whether the text is there and what to do (c2, c3, c7); any failing entry rejects it all
(c4). DR-007's rule this amends, and the conflict, are `DR_007.amended_by_DR_066`.

-/
import AutoSEModel.Tools.EditClaims
import AutoSEModel.DR.DR066Py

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
def c6 : Prop := type_of% @AutoSE.Tools.Edit.noops_never_checked

/-- "If it is, it tells the model that if this is the result it wants, the edit is already done and it should go on; if it meant to change the text, it must send a `new_str` that differs. If the text is not in the file, the error says so and asks for a `new_str` that differs." (DR-066.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.Edit.noop_error_wording

/-- DR-066 decides: an entry whose `old_str` equals its `new_str` is skipped and named, not
fatal; a batch of nothing else is an error that says whether its text is already there; every
other problem still rejects the whole batch. -/
def spec : Prop := (c1 ∧ c5 ∧ c6) ∧ (c2 ∧ c3 ∧ c7) ∧ c4

/-- **DR-066**, the headline. -/
@[dr_claim "DR-066"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Tools.Edit.noop_skipped, @AutoSE.Tools.Edit.noop_is_identity,
     @AutoSE.Tools.Edit.noops_never_checked⟩,
   ⟨@AutoSE.Tools.Edit.all_noop_error, @AutoSE.Tools.Edit.noop_error_says_present,
     @AutoSE.Tools.Edit.noop_error_wording⟩,
   @AutoSE.Tools.Edit.other_problem_rejects⟩

end AutoSE.DR.DR_066

