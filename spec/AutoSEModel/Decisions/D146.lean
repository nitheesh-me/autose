/-
Decision #146 (https://github.com/nitheesh-me/autose/discussions/146, issue #25): may session
memory keep Execute's whole summary as the turn's answer?

Each option is a property of a recorder `rec` with the shape of `Session._record`'s memory part
(`AutoSE.AgentLoop.promote`): a completed craft turn whose Execute artifact is `art` gives the
exchanges kept. Observed on one artifact (a small explicit abstraction): the options differ on
any artifact that would be shortened.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.AgentLoop.Memory

namespace AutoSE.Decisions.D146

open AutoSE.AgentLoop

abbrev Recorder := Turn → List (String × String)

/-- A completed craft turn with Execute's summary `art` and no ledger. -/
def craftTurn (art : String) : Turn :=
  ⟨"q", finalAnswer [("execution_summary", art)] none, true, [("execution_summary", art)], []⟩

/-- Today's recorder: the exchanges after promoting the turn into empty memory. -/
def today : Recorder := fun t => (promote {} [] t {}).1.exchanges

def art : String := "EXEC ARTIFACT FULL TEXT"

/-- Option A, DR-004 amended: a staged turn promotes the answer the person saw, which is
Execute's summary (`StagedWorkflow._final_answer`). -/
def optionA (rec : Recorder) : Prop := rec (craftTurn art) = [("q", (craftTurn art).answer)]

/-- Option B, DR-004 as written: session memory "Never sees … full per-stage artifacts". The
stored answer is a shorter digest of the artifact. -/
def optionB (rec : Recorder) : Prop :=
  ∃ digest, rec (craftTurn art) = [("q", digest)] ∧ digest.length < art.length

/-- Today's recorder satisfies A: the whole artifact is the stored answer
(`session_keeps_stage_artifact_before`). -/
theorem current_code_satisfies_A : optionA today := by
  unfold optionA today craftTurn art; decide +kernel

theorem current_code_violates_B : ¬ optionB today := by
  intro ⟨d, h, hl⟩
  have ha := current_code_satisfies_A
  unfold optionA at ha
  rw [ha] at h
  have : (craftTurn art).answer = d := by injection h with h; injection h
  subst this
  revert hl; unfold craftTurn art; decide +kernel

/-- The options conflict: the answer the person saw is the whole artifact. -/
theorem options_conflict (rec : Recorder) : optionA rec → optionB rec → False := by
  intro ha ⟨d, h, hl⟩
  rw [ha] at h
  have : (craftTurn art).answer = d := by injection h with h; injection h
  subst this
  revert hl; unfold craftTurn art; decide +kernel

end AutoSE.Decisions.D146
