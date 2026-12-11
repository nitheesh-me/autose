/-
The staged runner's pieces that `AutoSE.Staged.run` folds away: one stage's attempts
(`_run_stage`, `_adopt`, `_repair_format`), the plan review (`_review_plan`, DR-045), and the
main loop with the review step added (`stream`). All in `src/logic/workflows/staged.py`.

Effects are oracles, as in `Staged`: what each attempt's model call returned, what the
reviewer answered, whether an Execute pass wrote a file.

* An attempt's output is abstract content `c : Nat` with two verdicts the code computes from
  it: whether `parse_requirements` (and, for a downstream stage, `require_same_ids`) accepts it,
  and whether it fits `RequestMemory`'s artifact cap. Those are given by `Checks`.
* The reviewer's answer is `PlanDecision`.
-/
import AutoSEModel.Trace
import AutoSEModel.Staged
import AutoSEModel.Tier

namespace AutoSE.Pipeline.Runner

open AutoSE AutoSE.Staged

/-! ## `RequestMemory` and `_adopt` -/

/-- What a stage output is, as far as `_adopt` decides: its ledger's IDs if it parses (`none`
when `parse_requirements` raises), and whether it fits the artifact cap. -/
structure Output where
  content : Nat
  ledger : Option (List String)
  fits : Bool := true
  deriving DecidableEq, Repr

/-- The canonical state a stage may change: its artifact and the ledger. -/
structure Mem where
  plan : Option Nat := none
  reqs : List String := []
  deriving DecidableEq, Repr

inductive Problem where
  | format | idsChanged | tooLarge
  deriving DecidableEq, Repr

def sameIdSet (a b : List String) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- `_adopt` for the Plan stage (it owns the ledger and the `plan` artifact). Parsing and the
ID check happen before `memory.put`, and `memory.requirements` is assigned after it, so a raise
at any step leaves `Mem` as it was. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._adopt"]
def adopt (rescope : Bool) (o : Output) (m : Mem) : Except Problem Mem :=
  match o.ledger with
  | none => .error .format
  | some ids =>
    if !m.reqs.isEmpty && !rescope && !sameIdSet m.reqs ids then .error .idsChanged
    else if !o.fits then .error .tooLarge
    else .ok { plan := some o.content, reqs := ids }

/-! ## One stage's attempts (`_run_stage`) -/

inductive Attempt where
  /-- `ContextBudgetError` from the model call. -/
  | contextOverflow
  /-- The agent noticed a stop (`stop_reason == "cancelled"`). -/
  | cancelled
  /-- `result.complete` is false. -/
  | incomplete
  /-- A finished output, and what `_repair_format` returned for it if `_adopt` refused it with
  a format error (`none`: the repair call raised, made tool calls, or was empty). -/
  | output (o : Output) (repair : Option Output := none)
  deriving Repr

structure AttemptObs where
  /-- `_check_cancelled` before the attempt saw a stop. -/
  stopBefore : Bool := false
  attempt : Attempt
  deriving Repr

inductive StageRes where
  | adopted (m : Mem) (viaRepair : Bool)
  | failed
  | cancelled
  | outOfOracle
  deriving DecidableEq, Repr

/-- `counted(limit)` has run out before attempt `n`. -/
def exceeded (cap : Option Nat) (n : Nat) : Bool :=
  match cap with | some c => decide (n > c) | none => false

/-- `for attempt in counted(bounds.stage_attempts)`: `n` is the 1-based attempt number. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._run_stage"
  "logic.workflows.staged.StagedWorkflow._repair_format"]
def runStage (cap : Option Nat) (rescope : Bool) (m : Mem) : Nat → List AttemptObs → StageRes
  | n, [] => if exceeded cap n then .failed else .outOfOracle
  | n, a :: as =>
    if exceeded cap n then .failed else
    if a.stopBefore then .cancelled else
    match a.attempt with
    | .contextOverflow => .failed
    | .cancelled => .cancelled
    | .incomplete => runStage cap rescope m (n + 1) as
    | .output o rep =>
      match adopt rescope o m with
      | .ok m' => .adopted m' false
      | .error p =>
        let repaired := if p == .format then
          (match rep with
           | some r => match adopt rescope r m with | .ok m' => some m' | .error _ => none
           | none => none)
          else none
        match repaired with
        | some m' => .adopted m' true
        | none => runStage cap rescope m (n + 1) as

/-- An output that `_adopt` refuses is never what the stage adopts: whatever is adopted passed
`_adopt` itself. -/
theorem adopted_passed_adopt (cap : Option Nat) (rescope : Bool) (m m' : Mem) (n : Nat)
    (as : List AttemptObs) (via : Bool) (h : runStage cap rescope m n as = .adopted m' via) :
    ∃ o, adopt rescope o m = .ok m' := by
  induction as generalizing n with
  | nil => simp only [runStage] at h; split at h <;> cases h
  | cons a as ih =>
    simp only [runStage] at h
    split at h; · cases h
    split at h; · cases h
    split at h
    · cases h
    · cases h
    · exact ih _ h
    ·
      split at h
      · rename_i m'' hm; cases h; exact ⟨_, hm⟩
      · split at h
        · rename_i m'' hr
          cases h
          split at hr
          · split at hr
            ·
              split at hr
              · rename_i m3 h3; cases hr; exact ⟨_, h3⟩
              · cases hr
            · cases hr
          · cases hr
        · exact ih _ h

/-- DR-005: a stage output whose ledger does not parse never becomes canonical state, and with a
configured retry cap a stage that only ever produces such output fails (a typed
`StageExecutionError`, `stage_failed`). -/
@[dr_claim "DR-005.c4"]
theorem invalid_ledger_never_canonical (rescope : Bool) (m : Mem) (o : Output)
    (ho : o.ledger = none) :
    adopt rescope o m = .error .format ∧
    ∀ c, runStage (some c) rescope m 1 (List.replicate c ⟨false, .output o none⟩) = .failed := by
  refine ⟨by simp [adopt, ho], ?_⟩
  intro c
  have key : ∀ k n, n + k = c + 1 →
      runStage (some c) rescope m n (List.replicate k ⟨false, .output o none⟩) = .failed := by
    intro k
    induction k with
    | zero => intro n hn; simp [runStage, exceeded]; omega
    | succ k ih =>
      intro n hn
      have hc : exceeded (some c) n = false := by simp [exceeded]; omega
      simp only [List.replicate_succ, runStage, hc, Bool.false_eq_true, ↓reduceIte, adopt, ho, beq_self_eq_true]
      exact ih (n + 1) (by omega)
  exact key c 1 (by omega)

/-- DR-030's accepted cost, for a malformed ledger: with the default `stage_attempts` (`none`)
a stage whose every reply has a ledger that does not parse, and whose format repair fails too,
never ends on its own. However many such attempts the world supplies, the stage has neither
adopted nor failed when they run out (`outOfOracle`): only a stop (`stopBefore`) or a valid
reply ends it. Nothing in the model, or the code, spaces the attempts out (#130). -/
@[dr_claim "DR-030.c18"]
theorem malformed_ledger_loops_until_stopped (rescope : Bool) (m : Mem) (o : Output)
    (ho : o.ledger = none) (k n : Nat) :
    runStage none rescope m n (List.replicate k ⟨false, .output o none⟩) = .outOfOracle := by
  induction k generalizing n with
  | zero => simp [runStage, exceeded]
  | succ k ih =>
    simp only [List.replicate_succ, runStage, exceeded, Bool.false_eq_true, ↓reduceIte, adopt, ho,
      beq_self_eq_true]
    exact ih (n + 1)

/-- DR-009: a context-budget failure in a stage is a typed stage failure, not a degraded output:
the stage ends `failed` and adopts nothing. -/
@[dr_claim "DR-009.c5"]
theorem context_overflow_fails_stage (cap : Option Nat) (rescope : Bool) (m : Mem) (n : Nat)
    (as : List AttemptObs) (hn : exceeded cap n = false) :
    runStage cap rescope m n (⟨false, .contextOverflow⟩ :: as) = .failed := by
  simp [runStage, hn]

end AutoSE.Pipeline.Runner
