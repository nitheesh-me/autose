/-
When a stage that changed code may finish (DR-087), and the rewrite offered before a stuck one
ends (DR-070, amended): the decisions `BaseAgent._iterate` takes through `_self_check_cause` and
`_offers_rewrite` (`src/logic/common/agent.py`).

What a command's text and output mean (`_is_check`, `_compares`, `_FAILED_OUTPUT`) is read by
regular expressions in the Python; here it is the oracle's `unchecked` and `failed`.
-/
import AutoSEModel.Trace

namespace AutoSE.AgentLoop.SelfCheck

/-- Why a stage is sent back: the `cause` of its `agent_nudged`. -/
inductive Cause where
  | unchecked | failedCheck | satisfied
  deriving DecidableEq, Repr

/-- The Python's string for it. -/
def Cause.name : Cause → String
  | .unchecked => "unchecked"
  | .failedCheck => "failed_check"
  | .satisfied => "satisfied"

/-- What the loop knows when the model says it is done. -/
structure Facts where
  codeChanged : Bool
  /-- Code written since the last check. -/
  unchecked : Bool
  /-- The last check failed. -/
  failed : Bool
  /-- Asked what its tests miss, and no code changed since. -/
  satisfied : Bool
  /-- The person refused a check. -/
  denied : Bool
  /-- Two reminders in a row were answered without a tool call. -/
  gaveUp : Bool
  deriving DecidableEq, Repr

/-- `_self_check_cause`: why the stage is sent back, or `none` to let it finish. -/
@[py_mirror "logic.common.agent._self_check_cause"]
def cause (f : Facts) (rounds limit : Nat) : Option Cause :=
  if !f.codeChanged || f.denied || f.gaveUp || decide (rounds ≥ limit) then none
  else if f.unchecked then some .unchecked
  else if f.failed then some .failedCheck
  else if f.satisfied then none else some .satisfied

/-- DR-087: "A stage that must change files and changed code does not finish on its own word."
Let go with rounds left, no refusal and no silence, its code was checked since it last changed,
that check passed, and it was asked what its tests miss and changed nothing. -/
@[dr_claim "DR-087.c1"]
theorem finishes_only_when_proven (f : Facts) (rounds limit : Nat) (hc : f.codeChanged = true)
    (hd : f.denied = false) (hg : f.gaveUp = false) (hr : rounds < limit)
    (h : cause f rounds limit = none) :
    f.unchecked = false ∧ f.failed = false ∧ f.satisfied = true := by
  have hn : ¬ limit ≤ rounds := by omega
  cases hu : f.unchecked <;> cases hf : f.failed <;> cases hs : f.satisfied <;>
    simp_all [cause]

/-- DR-087: "it is sent back with the first of these that applies": untested code before a
failed check, a failed check before the look for what is missing. -/
@[dr_claim "DR-087.c2"]
theorem first_that_applies (f : Facts) (rounds limit : Nat) :
    (cause f rounds limit = some .failedCheck → f.unchecked = false) ∧
    (cause f rounds limit = some .satisfied → f.unchecked = false ∧ f.failed = false) := by
  cases hu : f.unchecked <;> cases hf : f.failed <;> cases hs : f.satisfied <;>
    simp only [cause, hu, hf, hs] <;> split <;> simp

/-- DR-087: "When the person refuses a check, the stage is not sent back for one again." -/
@[dr_claim "DR-087.c4"]
theorem refused_is_not_asked_again (f : Facts) (rounds limit : Nat) (h : f.denied = true) :
    cause f rounds limit = none := by simp [cause, h]

/-- The reminders sent over one call, given what the loop knows at each attempt to finish. -/
def reminders (limit : Nat) : List Facts → Nat → Nat
  | [], rounds => rounds
  | f :: fs, rounds =>
    match cause f rounds limit with
    | none => rounds
    | some _ => reminders limit fs (rounds + 1)

/-- DR-087: "At most `agent.max_self_check_rounds` times (6) in one call", whatever the model
does: the loop ends. -/
@[dr_claim "DR-087.c3"]
theorem reminders_bounded (limit : Nat) (fs : List Facts) :
    ∀ rounds, rounds ≤ limit → reminders limit fs rounds ≤ limit := by
  induction fs with
  | nil => intro rounds h; simpa [reminders] using h
  | cons f fs ih =>
    intro rounds h
    simp only [reminders]
    split
    · exact h
    · rename_i c hc
      refine ih _ ?_
      by_cases hr : limit ≤ rounds
      · simp [cause, hr] at hc
      · omega

/-- `_MAX_SELF_CHECK_ROUNDS`. -/
@[py_mirror "logic.common.agent._MAX_SELF_CHECK_ROUNDS"]
def maxRounds : Nat := 6

/-- `_without_unproven_claims`: whether a ledger line that says `Implemented` keeps saying so. -/
@[py_mirror "logic.common.agent.BaseAgent._without_unproven_claims"]
def keepsClaim (unchecked failed : Bool) : Bool := !unchecked && !failed

/-- DR-087: "When the stage finishes with code not run since its last change, or with a failed
check, its ledger may not say `Implemented`", and it may in every other case. -/
@[dr_claim "DR-087.c5"]
theorem claim_kept_iff_proven (unchecked failed : Bool) :
    keepsClaim unchecked failed = true ↔ unchecked = false ∧ failed = false := by
  cases unchecked <;> cases failed <;> decide

/-- `_offers_rewrite`: whether a stuck stage is offered a full rewrite before it ends. -/
@[py_mirror "logic.common.agent._offers_rewrite"]
def offersRewrite (requiresChanges writeFailed offered canWrite stopped : Bool) : Bool :=
  requiresChanges && writeFailed && !offered && canWrite && !stopped

/-- DR-070 (amended): "It is asked once": having been offered, it is not offered again, and a
stage that need not change files, or one a person stopped, never is. -/
@[dr_claim "DR-070.c10"]
theorem rewrite_offered_once (requiresChanges writeFailed canWrite stopped : Bool) :
    offersRewrite requiresChanges writeFailed true canWrite stopped = false ∧
    offersRewrite false writeFailed false canWrite stopped = false ∧
    offersRewrite requiresChanges writeFailed false canWrite true = false := by
  cases requiresChanges <;> cases writeFailed <;> cases canWrite <;> cases stopped <;> decide

end AutoSE.AgentLoop.SelfCheck
