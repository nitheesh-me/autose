/-
DR-068: One Approving Validation Pass Ends the Run.

Every rule of the DR as a named `Prop` (the statement of the theorem that proves it), each
quoting the sentence it states, and the headline `spec`. The rules are about `run`
(`AutoSEModel.Staged`) with a Validate stage in its list, and the verdict (`AutoSEModel.Verdict`).

DR-083 stopped running Validate in `craft` and `forge`, so these rules no longer apply to any
tier: they are dormant, not false, since they describe what `StagedWorkflow` does whenever a
Validate stage runs, and that code is left in place (DR-083.c8). `compatible_with_DR_083` shows
the headline holds beside DR-083's stage lists.
-/
import AutoSEModel.Pipeline.Review
import AutoSEModel.Pipeline.Facts

namespace AutoSE.DR.DR_068
open AutoSE

/-- "A Validate pass that approves ends the run. There is no second, confirming pass." (DR-068.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Runner.approving_pass_ends_run

/-- "a failing pass sends work back (DR-005), a pass that checked nothing is run again once" (DR-068.c2) -/
def c2 : Prop := type_of% @AutoSE.Staged.failing_pass_sent_back

/-- "Validate can mark work Verified without running anything." (DR-068.c3) -/
def c3 : Prop := type_of% @AutoSE.Pipeline.Runner.verified_without_running

/-- "check scripts from an earlier pass are run again by the next pass after a loopback." (DR-068.c4) -/
def c4 : Prop := type_of% @AutoSE.Staged.earlier_checks_handed_on

/-- "A pass that checked nothing is one that left at least one requirement unmet, and every unmet requirement `Unverified`, whatever its verdict line says." (DR-068.c5) -/
def c5 : Prop := type_of% @AutoSE.Staged.checked_nothing_from_ledger

/-- "When such a pass wrote `VERDICT: FAIL` with a reason, the pass run again is told that reason along with the requirements it has to check." (DR-068.c6) -/
def c6 : Prop :=
  type_of% @AutoSE.Staged.recheck_handed_reason ∧ type_of% @AutoSE.Staged.recheck_told_reason

/-- DR-068 decides: one approving Validate pass ends the run, with no confirming pass, and a
pass may approve without running anything; a failing pass sends the work back, and a pass that
checked nothing (judged on the ledger alone) is run again once, told its reason; earlier passes'
check scripts are run again by the next. -/
def spec : Prop := (c1 ∧ c3) ∧ (c2 ∧ c4) ∧ (c5 ∧ c6)

/-- **DR-068**, the headline. -/
@[dr_claim "DR-068"]
theorem holds : spec :=
  ⟨⟨@Pipeline.Runner.approving_pass_ends_run, @Pipeline.Runner.verified_without_running⟩,
   ⟨@Staged.failing_pass_sent_back, @Staged.earlier_checks_handed_on⟩,
   ⟨@Staged.checked_nothing_from_ledger,
    ⟨@Staged.recheck_handed_reason, @Staged.recheck_told_reason⟩⟩⟩

/-- DR-068 and DR-083 hold together: no tier runs Validate now, and what DR-068 says about a
Validate stage still holds of the code that runs one. -/
theorem compatible_with_DR_083 :
    spec ∧ Pipeline.Facts.craftStages = ["plan", "execute"] ∧
      Pipeline.Facts.forgeStages = ["design", "plan", "execute"] :=
  ⟨holds, Pipeline.Facts.no_validate_stage.1, Pipeline.Facts.no_validate_stage.2.1⟩

end AutoSE.DR.DR_068
