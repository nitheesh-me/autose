/-
Decision #148 (https://github.com/nitheesh-me/autose/discussions/148, issue #66): should a
completed run suggest finishing a requirement that nothing verified?

Each option is a property of a suggester `U` with the shape of `_unmet_requirements`
(`AutoSE.Session.FollowUps.unmetRequirements`), on completed runs with no check (every craft
and forge run since DR-083) and one requirement left `Implemented` or `In Progress`.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Session.FollowUps

namespace AutoSE.Decisions.D148

open AutoSE.Session.FollowUps

abbrev Suggester := TurnF → List FollowUp

/-- A completed craft run with no check, R1 left in `status`. -/
def completedWith (status : String) : TurnF :=
  { prompt := "add a date parser", answer := "Done.", stopReason := "completed",
    requirements := [⟨"R1", status, "parse dates", ""⟩] }

/-- R1 is offered as a follow-up. -/
def offersR1 (U : Suggester) (status : String) : Prop :=
  (U (completedWith status)).map (·.1) = ["Finish R1: parse dates"]

/-- Option A, DR-063 amended: with no check, a completed run suggests only requirements Execute
left unfinished: `In Progress` is offered, `Implemented` is not. -/
def optionA (U : Suggester) : Prop :=
  offersR1 U "In Progress" ∧ U (completedWith "Implemented") = []

/-- Option B, DR-063 as written: "in a run that completed, requirements it never verified" are
offered, so `Implemented` is offered too. -/
def optionB (U : Suggester) : Prop := offersR1 U "In Progress" ∧ offersR1 U "Implemented"

theorem current_code_satisfies_A : optionA unmetRequirements := by
  unfold optionA offersR1 completedWith; decide +kernel

theorem current_code_violates_B : ¬ optionB unmetRequirements := by
  unfold optionB offersR1 completedWith; decide +kernel

theorem options_conflict (U : Suggester) : optionA U → optionB U → False := by
  intro ⟨_, ha⟩ ⟨_, hb⟩
  unfold offersR1 at hb; rw [ha] at hb; cases hb

end AutoSE.Decisions.D148
