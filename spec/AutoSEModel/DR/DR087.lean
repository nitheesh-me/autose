/-
DR-087: Execute Tests What It Changed Until It Is Satisfied.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-087.toml`: c6 to c11, which regular expressions over
command text, output or source decide; tests/test_check_before_finish.py tests them.
-/
import AutoSEModel.AgentLoop.SelfCheck

namespace AutoSE.DR.DR_087

/-- "A stage that must change files and changed code does not finish on its own word." (DR-087.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.SelfCheck.finishes_only_when_proven

/-- "it is sent back with the first of these that applies" (DR-087.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.SelfCheck.first_that_applies

/-- "At most `agent.max_self_check_rounds` times (6) in one call; then it finishes as before." (DR-087.c3) -/
def c3 : Prop := type_of% @AutoSE.AgentLoop.SelfCheck.reminders_bounded

/-- "When the person refuses a check, the stage is not sent back for one again." (DR-087.c4) -/
def c4 : Prop := type_of% @AutoSE.AgentLoop.SelfCheck.refused_is_not_asked_again

/-- "When the stage finishes with code not run since its last change, or with a failed check, its ledger may not say `Implemented`" (DR-087.c5) -/
def c5 : Prop := type_of% @AutoSE.AgentLoop.SelfCheck.claim_kept_iff_proven

/-- DR-087 decides: a stage that changed code finishes only when that code was checked since it
last changed, the check passed, and the model, asked what its tests miss, changed nothing; the
reminders that enforce this are bounded and respect a refusal, and work that ends unproven is not
reported as implemented. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5

/-- **DR-087**, the headline. -/
@[dr_claim "DR-087"]
theorem holds : spec :=
  ⟨@AutoSE.AgentLoop.SelfCheck.finishes_only_when_proven, @AutoSE.AgentLoop.SelfCheck.first_that_applies, @AutoSE.AgentLoop.SelfCheck.reminders_bounded, @AutoSE.AgentLoop.SelfCheck.refused_is_not_asked_again, @AutoSE.AgentLoop.SelfCheck.claim_kept_iff_proven⟩

end AutoSE.DR.DR_087
