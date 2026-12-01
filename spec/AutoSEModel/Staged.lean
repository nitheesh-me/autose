/-
The staged pipeline (craft / forge): `StagedWorkflow.stream` in
`src/logic/workflows/staged.py`, at the level of its control flow.

The model is a transition system driven by an *oracle* list: each element is what the world
did while one stage ran (how long it took, whether a stop was requested during it, whether the
agent noticed that stop, and, for Validate, the verdict the runner derived).

What the code checks, and where, is modelled exactly:
* the time budget and the cancel flag are checked at the top of each stage (`_check_time`,
  `_check_cancelled`) and nowhere inside a stage;
* inside a stage, a stop is honoured only if the agent loop notices it (`stop_reason ==
  "cancelled"`); the forced answer and the format repair make model calls without looking at the
  cancel token, so the oracle may say "requested but not noticed";
* a failed verdict increments `loopbacks`, raises `attempts_exhausted` when `loopbacks ≥ cap`,
  re-routes an all-`Unverified` failure to Validate once (`rechecked`), else jumps to the target.

Stage retries for malformed output are folded into one oracle step (they only add time).
-/
import AutoSEModel.Trace
import AutoSEModel.Verdict

namespace AutoSE.Staged

structure Bounds where
  /-- `max_validation_iterations`; `none` is unlimited (`-1`, DR-030). -/
  cap : Option Nat := none
  /-- `time_budget_seconds`; `none` is unlimited. -/
  budget : Option Nat := none
  deriving Repr

/-- What the runner sees of a validation round (`Verdict.passed/target/unchecked_only`). -/
structure Judged where
  passed : Bool
  target : Stage := .execute
  uncheckedOnly : Bool := false
  deriving Repr, DecidableEq

/-- One stage run, as the world produced it. -/
structure Obs where
  duration : Nat := 1
  stopRequested : Bool := false
  agentNoticedStop : Bool := false
  judged : Judged := ⟨false, .execute, false⟩
  deriving Repr

inductive Outcome where
  | completed | cancelled | attemptsExhausted | timeBudgetExhausted | outOfOracle
  deriving DecidableEq, Repr

structure St where
  index : Nat := 0
  loopbacks : Nat := 0
  rechecked : Bool := false
  elapsed : Nat := 0
  cancel : Bool := false
  /-- Stages run so far, for stating route properties. -/
  route : List Stage := []
  deriving Repr

def overBudget (b : Bounds) (elapsed : Nat) : Bool :=
  match b.budget with
  | some t => decide (elapsed > t)
  | none => false

/-- `cap is not None and loopbacks >= cap`. -/
def capReached (b : Bounds) (lb : Nat) : Bool :=
  match b.cap with
  | some c => decide (lb ≥ c)
  | none => false

def indexOf (stages : List Stage) (s : Stage) : Nat :=
  (stages.findIdx? (· == s)).getD 0

/-- `StagedWorkflow.stream`'s main loop. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow.stream"
  "logic.workflows.staged.StagedWorkflow._run_stage"]
def run (stages : List Stage) (b : Bounds) : List Obs → St → Outcome × St
  | [], s => (.outOfOracle, s)
  | o :: os, s =>
    if s.index ≥ stages.length then (.completed, s) else
    -- `_check_time`, `_check_cancelled`: between stages only.
    if overBudget b s.elapsed then (.timeBudgetExhausted, s) else
    if s.cancel then (.cancelled, s) else
    let stage := stages[s.index]!
    let s := { s with elapsed := s.elapsed + o.duration,
                      cancel := s.cancel || o.stopRequested,
                      route := s.route ++ [stage] }
    if o.stopRequested && o.agentNoticedStop then (.cancelled, s) else
    if stage == .validate then
      if o.judged.passed then (.completed, s) else   -- DR-068: one pass ends the run
      let lb := s.loopbacks + 1
      let s := { s with loopbacks := lb }
      if capReached b lb then (.attemptsExhausted, s) else
      let (target, rc) :=
        if o.judged.uncheckedOnly && !s.rechecked then (Stage.validate, true)
        else (o.judged.target, false)
      run stages b os { s with index := indexOf stages target, rechecked := rc }
    else
      run stages b os { s with index := s.index + 1 }

def craft : List Stage := [.plan, .execute, .validate]

/-! ### Proved claims -/

/-- A stop seen at a stage boundary always ends the run as `cancelled` (DR-030). -/
@[dr_claim "DR-030.stop-is-not-completed"]
theorem cancel_at_boundary (st : List Stage) (b : Bounds) (o : Obs) (os : List Obs) (s : St)
    (hi : s.index < st.length) (ht : overBudget b s.elapsed = false) (hc : s.cancel = true) :
    (run st b (o :: os) s).1 = .cancelled := by
  simp [run, Nat.not_le.mpr hi, ht, hc]

/-- With a cap, the loopback counter never exceeds it (DR-009). -/
@[dr_claim "DR-009.iteration-cap"]
theorem loopbacks_le_cap (st : List Stage) (b : Bounds) (c : Nat) (hb : b.cap = some c)
    (os : List Obs) (s : St) (hs : s.loopbacks < c) :
    (run st b os s).2.loopbacks ≤ c := by
  induction os generalizing s with
  | nil => simp [run]; omega
  | cons o os ih =>
    simp only [run]
    split; · simp; omega
    split; · simp; omega
    split; · simp; omega
    split; · simp; omega
    split
    · split; · simp; omega
      split
      · simp; omega
      · rename_i h; apply ih; simp [capReached, hb] at h ⊢; omega
    · apply ih; simpa using hs

/-! ### Refuted claims -/

/-- DR-009: the time budget bounds a run "in absolute terms", and a bound being hit is "never a
success". The budget is checked only at stage boundaries, so the last stage is unbounded: a
600 s budget whose Validate stage runs 3600 s and passes is reported `completed`. (An earlier
stage that overruns is stopped only once it finishes: see `overrun_stopped_late`.) -/
@[dr_refutes "DR-009.time-budget-absolute"]
theorem over_budget_completes :
    let r := run craft { budget := some 600 }
      [{ duration := 10 }, { duration := 10 },
       { duration := 3600, judged := ⟨true, .execute, false⟩ }] {}
    r.1 = .completed ∧ r.2.elapsed = 3620 := by decide +kernel

/-- An Execute stage that overruns is not interrupted: the budget is noticed at the next
boundary, after the whole stage has run. -/
theorem overrun_stopped_late :
    let r := run craft { budget := some 600 } [{ duration := 10 }, { duration := 3600 }, {}] {}
    r.1 = .timeBudgetExhausted ∧ r.2.elapsed = 3610 := by decide +kernel

/-- DR-030: a run the person stopped is `cancelled`, never `completed`. A stop pressed while
Validate is in its forced answer (or a format repair) is not noticed by the agent; the answer is
judged, passes, and the run ends `completed` with the stop flag set. -/
@[dr_refutes "DR-030.stop-is-not-completed"]
theorem stop_during_forced_answer_completes :
    let r := run craft {}
      [{}, {}, { stopRequested := true, agentNoticedStop := false,
                 judged := ⟨true, .execute, false⟩ }] {}
    r.1 = .completed ∧ r.2.cancel = true := by decide +kernel

/-- DR-009: the cap is "how many times the verifying stage may send work back". With
`max_validation_iterations: 1` it may send work back zero times. -/
@[dr_refutes "DR-009.cap-counts-loopbacks"]
theorem cap_one_allows_no_loopback :
    let r := run craft { cap := some 1 } [{}, {}, {}] {}
    r.1 = .attemptsExhausted ∧ r.2.route = [.plan, .execute, .validate] := by decide +kernel

/-- An explicit `FAIL execute` naming a defect, with the remaining items `Unverified`, is
re-routed to Validate instead of Execute: the defect is never sent to the stage that can fix it,
and the extra round counts against the cap. -/
@[dr_refutes "DR-068.recheck-only-unchecked"]
theorem explicit_fail_rerouted_to_validate :
    let r := run craft {}
      [{}, {}, { judged := ⟨false, .execute, true⟩ }, { judged := ⟨true, .execute, false⟩ }] {}
    r.1 = .completed ∧ r.2.route = [.plan, .execute, .validate, .validate] := by decide +kernel

end AutoSE.Staged
