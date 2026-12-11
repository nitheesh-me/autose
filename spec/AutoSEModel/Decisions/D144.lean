/-
Decision #144 (https://github.com/nitheesh-me/autose/discussions/144, issue #8, #17 pair 4):
does `max_validation_iterations` count send-backs (DR-009) or Validate rounds (the code)?

Each option is a property of a runner `R` with the shape of the staged runner
(`AutoSE.Staged.run`, `StagedWorkflow.stream`), on craft with a Validate stage that rejects
every round, for caps 1 and 2. Option C ("wait for DR-083") is a scheduling choice with no
proposition. Decided: A; the code keeps option A since #8's fix (before it, option B, kept here
with `roundsCap`). Since DR-083 no shipped tier has the Validate stage this runner needs
(`AutoSE.Pipeline.Facts.craftStages`).

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Staged

namespace AutoSE.Decisions.D144

open AutoSE AutoSE.Staged

abbrev Runner := Bounds → List Obs → St → Outcome × St

/-- How many Validate rounds run before the cap stops a run whose Validate rejects everything. -/
def validateRounds (R : Runner) (cap : Nat) : Nat :=
  ((R { cap := some cap } (List.replicate 12 {}) {}).2.route.filter (· == .validate)).length

/-- The run ends because the cap was reached. -/
def stopsAtCap (R : Runner) (cap : Nat) : Prop :=
  (R { cap := some cap } (List.replicate 12 {}) {}).1 = .attemptsExhausted

/-- Option A, DR-009: the cap is "how many times the verifying stage may send work back".
A cap of `n` allows `n` send-backs, so `n + 1` Validate rounds. -/
def optionA (R : Runner) : Prop :=
  ∀ n ∈ [1, 2], stopsAtCap R n ∧ validateRounds R n = n + 1

/-- Option B, the code and `WorkflowBounds`' docstring ("a cap of 3 permits two loopbacks"):
a cap of `n` allows `n` Validate rounds, so `n - 1` send-backs. -/
def optionB (R : Runner) : Prop :=
  ∀ n ∈ [1, 2], stopsAtCap R n ∧ validateRounds R n = n

/-- Decided: A (#8). Today's runner satisfies option A. -/
theorem current_code_satisfies_A : optionA (run craft) := by
  unfold optionA stopsAtCap validateRounds; decide +kernel

/-- So today's runner violates option B. -/
theorem current_code_violates_B : ¬ optionB (run craft) := by
  unfold optionB stopsAtCap validateRounds; decide +kernel

/-- The runner before the decision (`roundsCap`) satisfied option B: with a cap of 1, work was
never sent back. -/
theorem code_before_satisfied_B :
    optionB (fun b => run craft { b with roundsCap := true }) := by
  unfold optionB stopsAtCap validateRounds; decide +kernel

/-- The options conflict on a cap of 1. -/
theorem options_conflict (R : Runner) : optionA R → optionB R → False := by
  intro ha hb
  have h1 := (ha 1 (by decide)).2
  have h2 := (hb 1 (by decide)).2
  rw [h1] at h2; cases h2

end AutoSE.Decisions.D144
