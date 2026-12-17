/-
Decision #161 (https://github.com/nitheesh-me/autose/discussions/161, follow-up to #130/#132):
should a stage whose failure reason quotes the model count as "the same reason" each time?

Two parts of the code are involved, so the options are stated over two things:

* a reason function `R` with the shape of `_failure_reason`
  (`AutoSE.Pipeline.Runner.failureReason`), on two "malformed ledger line" complaints that
  quote different model lines;
* a stage runner `S` with the shape of `_run_stage` (`AutoSE.Pipeline.Runner.runStageFrom`, no
  `stage_attempts` set), on 25 failed attempts whose reasons all differ (each quoted a new
  line; in the runner model a reason is an abstract number).

Decided: B; the code keeps option B since the fix (before it, option A, kept here with
`failureReasonBefore`).

Writing them down showed that B and C are about different functions and do not conflict:
B ∧ C is consistent, as the discussion's "B and C can be combined" says. A conflicts with both.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Pipeline.Runner

namespace AutoSE.Decisions.D161

open AutoSE.Pipeline.Runner

abbrev ReasonFn := Str → Str
abbrev StageRunner := List AttemptObs → StageRes

def lineA : Str := "Malformed ledger line: '- R1 a'.".toList
def lineB : Str := "Malformed ledger line: '- R1 b'.".toList
def missing : Str := "Missing the '## REQUIREMENTS STATUS' section.".toList

/-- 25 failed attempts, each for a different reason. -/
def changing : List AttemptObs := (List.range 25).map fun i => { attempt := .incomplete i }

/-- Today's runner with no retry cap (`stage_attempts` unset), and with a cap of 20. -/
def today : StageRunner := runStageFrom none false {} none 0 1
def capped20 : StageRunner := runStageFrom (some 20) false {} none 0 1

/-- The runner gives up within 25 attempts that all fail for different reasons. -/
def stopsOnChanging (S : StageRunner) : Prop := S changing = .failed

/-- Option A, leave it: two malformed lines are two reasons, and failures with changing reasons
never stop the stage (DR-030: no default limit). -/
def optionA (R : ReasonFn) (S : StageRunner) : Prop := R lineA ≠ R lineB ∧ ¬ stopsOnChanging S

/-- Option B: the model's quoted text is left out, so every malformed line is one reason; a
malformed line and a missing section stay different reasons. -/
def optionB (R : ReasonFn) : Prop := R lineA = R lineB ∧ R lineA ≠ R missing

/-- Option C: an overall cap when `max_format_retries` is unset (20 attempts, say), so the stage
stops whatever the reasons. -/
def optionC (S : StageRunner) : Prop := stopsOnChanging S

/-- Decided: B. Today's reason function satisfies option B (#161). -/
theorem current_code_satisfies_B : optionB failureReason := by
  unfold optionB lineA lineB missing; decide +kernel

/-- So today's code violates option A, and, with no retry cap set, still not option C. -/
theorem current_code_violates_A_C : ¬ optionA failureReason today ∧ ¬ optionC today := by
  unfold optionA optionC stopsOnChanging today changing lineA lineB; decide +kernel

/-- The code before the decision satisfied option A (`failureReasonBefore`). -/
theorem code_before_satisfied_A : optionA failureReasonBefore today := by
  unfold optionA stopsOnChanging today changing lineA lineB; decide +kernel

theorem A_conflicts_B (R : ReasonFn) (S : StageRunner) : optionA R S → optionB R → False :=
  fun ha hb => ha.1 hb.1

theorem A_conflicts_C (R : ReasonFn) (S : StageRunner) : optionA R S → optionC S → False :=
  fun ha hc => ha.2 hc

/-- A reason function that drops a malformed line's quoted text: B is satisfiable. -/
def withoutQuote (s : Str) : Str :=
  if "malformed ledger line".toList.isPrefixOf (fold s) then "text:malformed ledger line".toList
  else failureReasonBefore s

/-- B and C can be combined: `withoutQuote` with a capped runner meets both. -/
theorem B_and_C_together : optionB withoutQuote ∧ optionC capped20 := by
  unfold optionB optionC stopsOnChanging withoutQuote capped20 changing lineA lineB missing
  decide +kernel

end AutoSE.Decisions.D161
