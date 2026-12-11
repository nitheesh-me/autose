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
* Why `_adopt` refused an output is abstract too: `Output.why` stands for `_failure_reason` of the
  complaint, so two refusals with the same `Problem` and `why` were refused for the same reason
  (#130). `failureReason` below mirrors `_failure_reason` itself, on text.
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
  /-- `_failure_reason` of the complaint `_adopt` raised for it, as an abstract value. -/
  why : Nat := 0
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
  /-- `result.complete` is false; `why` stands for `_failure_reason` of its complaint, which
  names the `stop_reason`. -/
  | incomplete (why : Nat := 0)
  /-- `result.stop_reason == "round_cap"`: a configured `max_tool_rounds` cut the attempt off.
  Retried like an incomplete attempt, but not counted (#130). -/
  | roundCapped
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

/-- What `_run_stage` compares between failed attempts: the problem `_adopt` raised (`none` for
an incomplete attempt) and the folded complaint (`Output.why`, `Attempt.incomplete`'s `why`).
Python compares only `_failure_reason(complaint)`; the pair stands for it because the complaints
of different problems, and an incomplete attempt's, never fold to the same reason (each kind's
message starts differently). -/
abbrev Reason := Option Problem × Nat

/-- `SAME_FAILURE_LIMIT`. -/
def sameFailureLimit : Nat := 5

/-- What `_repair_format` (then `_adopt`) gives for a refused output: `none` unless the problem
is a `RequirementsFormatError` (an unparseable ledger or a changed ID set; an oversized artifact
is not repaired) and the repair's output is adopted. -/
def repairOf (rescope : Bool) (m : Mem) (p : Problem) (rep : Option Output) : Option Mem :=
  if p != .tooLarge then
    (match rep with
     | some r => match adopt rescope r m with | .ok m' => some m' | .error _ => none
     | none => none)
  else none

/-- `for attempt in counted(bounds.stage_attempts)`, as since #130: `n` is the 1-based attempt
number, `last` and `run` are `last_reason` and `same_in_a_row` (`give_up_if_stuck`). An
incomplete attempt and a refused one are both failures, each with its reason; with no cap
(`stage_attempts` is `None`), the `sameFailureLimit`-th failure in a row for the same reason
fails the stage. The pause before a retry is not modelled here (it is `retryPause`); a stop
during it is the next attempt's `stopBefore`. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._run_stage"
  "logic.workflows.staged.StagedWorkflow._repair_format"]
def runStageFrom (cap : Option Nat) (rescope : Bool) (m : Mem) :
    Option Reason → Nat → Nat → List AttemptObs → StageRes
  | _, _, n, [] => if exceeded cap n then .failed else .outOfOracle
  | last, run, n, a :: as =>
    if exceeded cap n then .failed else
    if a.stopBefore then .cancelled else
    match a.attempt with
    | .contextOverflow => .failed
    | .cancelled => .cancelled
    | .roundCapped => runStageFrom cap rescope m none 0 (n + 1) as
    | .incomplete w =>
      let run' := if last == some (none, w) then run + 1 else 1
      if cap.isNone && decide (run' ≥ sameFailureLimit) then .failed
      else runStageFrom cap rescope m (some (none, w)) run' (n + 1) as
    | .output o rep =>
      match adopt rescope o m with
      | .ok m' => .adopted m' false
      | .error p =>
        match repairOf rescope m p rep with
        | some m' => .adopted m' true
        | none =>
          let run' := if last == some (some p, o.why) then run + 1 else 1
          if cap.isNone && decide (run' ≥ sameFailureLimit) then .failed
          else runStageFrom cap rescope m (some (some p, o.why)) run' (n + 1) as

/-- A stage's attempts from the start: no refusal seen yet. -/
def runStage (cap : Option Nat) (rescope : Bool) (m : Mem) (n : Nat) (as : List AttemptObs) :
    StageRes :=
  runStageFrom cap rescope m none 0 n as

/-- `_run_stage` before #130: no count of refusals and no pause, so with no cap only a stop or
a valid reply ended it. Kept to state what changed. -/
def runStageBefore (cap : Option Nat) (rescope : Bool) (m : Mem) :
    Nat → List AttemptObs → StageRes
  | n, [] => if exceeded cap n then .failed else .outOfOracle
  | n, a :: as =>
    if exceeded cap n then .failed else
    if a.stopBefore then .cancelled else
    match a.attempt with
    | .contextOverflow => .failed
    | .cancelled => .cancelled
    | .roundCapped => runStageBefore cap rescope m (n + 1) as
    | .incomplete _ => runStageBefore cap rescope m (n + 1) as
    | .output o rep =>
      match adopt rescope o m with
      | .ok m' => .adopted m' false
      | .error p =>
        match repairOf rescope m p rep with
        | some m' => .adopted m' true
        | none => runStageBefore cap rescope m (n + 1) as

theorem repairOf_adopt {rescope : Bool} {m m' : Mem} {p : Problem} {rep : Option Output}
    (h : repairOf rescope m p rep = some m') : ∃ o, adopt rescope o m = .ok m' := by
  unfold repairOf at h
  split at h
  · split at h
    · split at h
      · rename_i h3; cases h; exact ⟨_, h3⟩
      · cases h
    · cases h
  · cases h

/-- An output that `_adopt` refuses is never what the stage adopts: whatever is adopted passed
`_adopt` itself. -/
theorem adopted_passed_adopt (cap : Option Nat) (rescope : Bool) (m m' : Mem) (n : Nat)
    (as : List AttemptObs) (via : Bool) (h : runStage cap rescope m n as = .adopted m' via) :
    ∃ o, adopt rescope o m = .ok m' := by
  unfold runStage at h
  generalize (none : Option Reason) = last at h
  generalize 0 = run at h
  induction as generalizing n last run with
  | nil => simp only [runStageFrom] at h; split at h <;> cases h
  | cons a as ih =>
    simp only [runStageFrom] at h
    split at h; · cases h
    split at h; · cases h
    split at h
    · cases h
    · cases h
    · exact ih _ _ _ h
    · split at h <;> split at h <;> first | cases h | exact ih _ _ _ h
    · split at h
      · rename_i m'' hm; cases h; exact ⟨_, hm⟩
      · split at h
        · rename_i m'' hr; cases h; exact repairOf_adopt hr
        · split at h <;> split at h <;> first | cases h | exact ih _ _ _ h

/-- With a cap, the runner is the one before #130: the same-reason stop only applies when no
`max_format_retries` is configured, so a configured cap ends a stage after the same attempts
as before. -/
theorem capped_from_eq_before (c : Nat) (rescope : Bool) (m : Mem) (as : List AttemptObs) :
    ∀ (last : Option Reason) (run n : Nat),
      runStageFrom (some c) rescope m last run n as = runStageBefore (some c) rescope m n as := by
  induction as with
  | nil => intro last run n; simp [runStageFrom, runStageBefore]
  | cons a as ih =>
    intro last run n
    simp only [runStageFrom, runStageBefore]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rfl
        · exact ih _ _ _
        · simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih _ _ _
        · split
          · rfl
          · split
            · rfl
            · simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ih _ _ _

/-- DR-030 as amended (#130): "A configured `max_format_retries` allows the same number of
attempts and gives the same message as before, and the same-reason stop does not apply to it."
Whatever the attempts, a capped stage ends as the runner before #130 ended it. The model has no
message; that the message is the same is tested
(`tests/test_limits.py::test_a_configured_retry_cap_applies_exactly_and_alone`). It has
no clock: with `time_budget_seconds` also set, the 1 s pauses spend the budget, so in Python
the budget can now end such a stage after fewer attempts than before. -/
@[dr_claim "DR-030.c25"]
theorem configured_cap_unchanged (c : Nat) (rescope : Bool) (m : Mem) (n : Nat)
    (as : List AttemptObs) :
    runStage (some c) rescope m n as = runStageBefore (some c) rescope m n as :=
  capped_from_eq_before c rescope m as none 0 n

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
  rw [configured_cap_unchanged]
  have key : ∀ k n, n + k = c + 1 →
      runStageBefore (some c) rescope m n (List.replicate k ⟨false, .output o none⟩) = .failed := by
    intro k
    induction k with
    | zero => intro n hn; simp [runStageBefore, exceeded]; omega
    | succ k ih =>
      intro n hn
      have hc : exceeded (some c) n = false := by simp [exceeded]; omega
      simp only [List.replicate_succ, runStageBefore, hc, Bool.false_eq_true, ↓reduceIte, adopt,
        ho, repairOf]
      exact ih (n + 1) (by omega)
  exact key c 1 (by omega)

/-- What DR-030 accepted before #130: with the default `stage_attempts` (`none`) a stage whose
every reply has a ledger that does not parse, and whose format repair fails too, never ended on
its own. However many such attempts the world supplied, the stage had neither adopted nor
failed when they ran out (`outOfOracle`): only a stop or a valid reply ended it, and nothing
spaced the attempts out. This was DR-030.c18, which the 2026-12-11 amendment retires. -/
theorem malformed_ledger_loops_until_stopped_before (rescope : Bool) (m : Mem) (o : Output)
    (ho : o.ledger = none) (k n : Nat) :
    runStageBefore none rescope m n (List.replicate k ⟨false, .output o none⟩) = .outOfOracle := by
  induction k generalizing n with
  | zero => simp [runStageBefore, exceeded]
  | succ k ih =>
    simp only [List.replicate_succ, runStageBefore, exceeded, Bool.false_eq_true, ↓reduceIte,
      adopt, ho, repairOf]
    exact ih (n + 1)

/-- The other half of DR-030.c18 before #130: an attempt that ends incomplete every time (an
empty turn, after the DR-019 nudges) was retried at once, forever. -/
theorem empty_turns_loop_until_stopped_before (rescope : Bool) (m : Mem) (w k n : Nat) :
    runStageBefore none rescope m n (List.replicate k ⟨false, .incomplete w⟩) = .outOfOracle := by
  induction k generalizing n with
  | zero => simp [runStageBefore, exceeded]
  | succ k ih =>
    simp only [List.replicate_succ, runStageBefore, exceeded, Bool.false_eq_true, ↓reduceIte]
    exact ih (n + 1)

/-- An attempt that fails for reason `r` and is retried, from memory `m`: it ends incomplete
(`r = (none, w)`), or `_adopt` refuses its reply with problem `p` (a ledger that does not
parse, a changed requirement-ID set, an artifact over the cap) and the repair, if any, does not
help (`r = (some p, why)`). The model's text may differ from one such attempt to the next; only
the reason is the same. -/
inductive FailsFor (rescope : Bool) (m : Mem) : Reason → AttemptObs → Prop
  | incomplete (w : Nat) : FailsFor rescope m (none, w) ⟨false, .incomplete w⟩
  | refused (o : Output) (rep : Option Output) (p : Problem) (h : adopt rescope o m = .error p)
      (hr : repairOf rescope m p rep = none) :
      FailsFor rescope m (some p, o.why) ⟨false, .output o rep⟩

/-- The case of #130: a ledger that does not parse, and a repair whose ledger does not either. -/
theorem FailsFor.unparsed (rescope : Bool) (m : Mem) (o : Output) (rep : Option Output)
    (h : o.ledger = none) (hr : ∀ r, rep = some r → r.ledger = none) :
    FailsFor rescope m (some .format, o.why) ⟨false, .output o rep⟩ := by
  refine .refused o rep .format (by simp [adopt, h]) ?_
  cases rep with
  | none => simp [repairOf]
  | some r => simp [repairOf, adopt, hr r rfl]

theorem step_fails (rescope : Bool) (m : Mem) (r : Reason) (a : AttemptObs)
    (h : FailsFor rescope m r a)
    (last : Option Reason) (run n : Nat) (as : List AttemptObs) :
    runStageFrom none rescope m last run n (a :: as) =
      (let run' := if last == some r then run + 1 else 1
       if decide (run' ≥ sameFailureLimit) then .failed
       else runStageFrom none rescope m (some r) run' (n + 1) as) := by
  cases h with
  | incomplete w => simp [runStageFrom, exceeded]
  | refused o rep p ho hr => simp [runStageFrom, exceeded, ho, hr]

theorem run_succ (r : Reason) (last : Option Reason) (run : Nat)
    (hlast : (last == some r) = decide (run ≠ 0)) :
    (if last == some r then run + 1 else 1) = run + 1 := by
  by_cases h0 : run = 0
  · subst h0; simp at hlast; simp [hlast]
  · simp [hlast, h0]

/-- Failures for one reason, with `run` of them already counted, end the stage once the count
reaches `sameFailureLimit`. -/
theorem same_failures_stop (rescope : Bool) (m : Mem) (r : Reason) (rest : List AttemptObs) :
    ∀ (xs : List AttemptObs) (last : Option Reason) (run n : Nat), (∀ a ∈ xs, FailsFor rescope m r a) →
      (last == some r) = decide (run ≠ 0) → run < sameFailureLimit →
      sameFailureLimit ≤ run + xs.length →
      runStageFrom none rescope m last run n (xs ++ rest) = .failed := by
  intro xs
  induction xs with
  | nil => intro _ run _ _ _ h1 h2; simp at h2; omega
  | cons a xs ih =>
    intro last run n hall hlast h1 h2
    rw [List.cons_append, step_fails rescope m r a (hall a (by simp)) last run n (xs ++ rest)]
    simp only [run_succ r last run hlast]
    by_cases h : run + 1 ≥ sameFailureLimit
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (some r) (run + 1) (n + 1) (fun x hx => hall x (by simp [hx])) (by simp)
        (by omega) (by simp at h2; omega)

/-- Fewer than `sameFailureLimit` of them in a row do not. -/
theorem few_failures_continue (rescope : Bool) (m : Mem) (r : Reason) :
    ∀ (xs : List AttemptObs) (last : Option Reason) (run n : Nat), (∀ a ∈ xs, FailsFor rescope m r a) →
      (last == some r) = decide (run ≠ 0) → run + xs.length < sameFailureLimit →
      runStageFrom none rescope m last run n xs = .outOfOracle := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _; simp [runStageFrom, exceeded]
  | cons a xs ih =>
    intro last run n hall hlast h
    rw [step_fails rescope m r a (hall a (by simp)) last run n xs]
    simp only [run_succ r last run hlast]
    have h' : ¬ (run + 1 ≥ sameFailureLimit) := by simp at h; omega
    simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (some r) (run + 1) (n + 1) (fun x hx => hall x (by simp [hx])) (by simp)
      (by simp at h; omega)

/-- DR-030 as amended (#130): "With `max_format_retries` unset, a stage whose attempt fails for
the same reason five times in a row fails as a typed stage failure (DR-009)". Five attempts
that each end incomplete for the same reason, or each have a reply `_adopt` refuses for the
same reason with no repair that helps (the replies themselves may differ), end the stage
`failed`, whatever would have come after them; four do not. With `FailsFor`, this is also
DR-030.c27: "An attempt fails when its reply is refused or when it ends incomplete, as an empty
turn does." Not modelled: `_keep_ledger` (DR-085), which adopts a refused Execute reply that has
changed files; there a refused attempt is not a failure, so this holds where it declines, which
it always does for Plan. -/
@[dr_claim "DR-030.c20" "DR-030.c27"]
theorem same_failure_stops_stage (rescope : Bool) (m : Mem) (r : Reason) (n : Nat)
    (xs rest : List AttemptObs) (hall : ∀ a ∈ xs, FailsFor rescope m r a) :
    (xs.length = sameFailureLimit → runStage none rescope m n (xs ++ rest) = .failed) ∧
      (xs.length = sameFailureLimit - 1 → runStage none rescope m n xs = .outOfOracle) := by
  constructor
  · intro hl
    exact same_failures_stop rescope m r rest xs none 0 n hall (by simp)
      (by simp [sameFailureLimit]) (by omega)
  · intro hl
    exact few_failures_continue rescope m r xs none 0 n hall (by simp)
      (by simp [sameFailureLimit] at hl ⊢; omega)

/-- DR-030.c20 and c27 wherever the five fall: whatever came before (failures for other
reasons, round-capped attempts, failures for this reason already counted), five attempts in a
row that fail for one reason end the stage `failed`, whatever would have come after them. -/
@[dr_claim "DR-030.c20" "DR-030.c27"]
theorem same_failure_stops_from_any_state (rescope : Bool) (m : Mem) (r : Reason)
    (last : Option Reason) (run n : Nat) (xs rest : List AttemptObs)
    (hall : ∀ a ∈ xs, FailsFor rescope m r a) (hl : xs.length = sameFailureLimit) :
    runStageFrom none rescope m last run n (xs ++ rest) = .failed := by
  cases xs with
  | nil => simp [sameFailureLimit] at hl
  | cons a xs =>
    rw [List.cons_append, step_fails rescope m r a (hall a (by simp)) last run n (xs ++ rest)]
    simp only
    generalize hk : (if last == some r then run + 1 else 1) = k
    have hk1 : 1 ≤ k := by split at hk <;> omega
    simp only [List.length_cons] at hl
    by_cases h : k ≥ sameFailureLimit
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact same_failures_stop rescope m r rest xs (some r) k (n + 1)
        (fun x hx => hall x (by simp [hx])) (by simp; omega) (by omega) (by omega)

/-- DR-030 as amended (#130): "An attempt cut off by a configured `max_tool_rounds` is not
counted, since it may still be making progress, and the count starts again after it." With no
`max_format_retries`, round-capped attempts, however many, never end the stage on their own,
and one between failures for the same reason starts the count again. -/
@[dr_claim "DR-030.c28"]
theorem round_capped_not_counted (rescope : Bool) (m : Mem) (k n : Nat)
    (last : Option Reason) (run : Nat) (as : List AttemptObs) :
    runStageFrom none rescope m last run n (List.replicate k ⟨false, .roundCapped⟩) = .outOfOracle ∧
    runStageFrom none rescope m last run n (⟨false, .roundCapped⟩ :: as) =
      runStageFrom none rescope m none 0 (n + 1) as := by
  refine ⟨?_, by simp [runStageFrom, exceeded]⟩
  induction k generalizing n last run with
  | zero => simp [runStageFrom, exceeded]
  | succ k ih =>
    simp only [List.replicate_succ, runStageFrom, exceeded]; simpa using ih (n + 1) none 0

/-- Each reason differs from the one before it. -/
def reasonsChange : List Reason → Bool
  | a :: b :: rest => a != b && reasonsChange (b :: rest)
  | _ => true

/-- Failures each for a different reason than the one before never reach the limit. -/
theorem changing_failures_from (rescope : Bool) (m : Mem) :
    ∀ (xs : List (Reason × AttemptObs)), (∀ x ∈ xs, FailsFor rescope m x.1 x.2) →
      reasonsChange (xs.map Prod.fst) = true →
      ∀ (last : Option Reason) (run n : Nat), (∀ r ∈ (xs.map Prod.fst).head?, last ≠ some r) →
      runStageFrom none rescope m last run n (xs.map Prod.snd) = .outOfOracle := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _; simp [runStageFrom, exceeded]
  | cons x xs ih =>
    intro hall hch last run n hhead
    obtain ⟨r, a⟩ := x
    have hne : last ≠ some r := hhead r (by simp)
    have hbeq : (last == some r) = false := by simpa using hne
    simp only [List.map_cons]
    rw [step_fails rescope m r a (hall (r, a) (by simp)) last run n _]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, sameFailureLimit,
      show ¬ (1 ≥ 5) by omega, decide_false]
    have htail : reasonsChange (xs.map Prod.fst) = true := by
      cases xs with
      | nil => rfl
      | cons b bs => simp only [List.map_cons, reasonsChange, Bool.and_eq_true] at hch; exact hch.2
    apply ih (fun y hy => hall y (by simp [hy])) htail
    intro r' hr' h
    cases xs with
    | nil => simp at hr'
    | cons b bs =>
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hr'
      subst hr'
      simp only [List.map_cons, reasonsChange, Bool.and_eq_true, bne_iff_ne, ne_eq] at hch
      simp only [Option.some.injEq] at h
      exact hch.1 h

/-- DR-030 as amended (#130): "A model whose failures change reason from one attempt to the
next is not stopped: it still loops until someone stops it." With no cap, attempts that all fail (each
ends incomplete, or `_adopt` refuses its reply and no repair helps), each for a different reason
than the one before, never end the stage on their own: however many there are, it has neither
adopted nor failed when they run out. This is what remains of the old DR-030.c18. -/
@[dr_claim "DR-030.c22"]
theorem changing_refusals_loop_until_stopped (rescope : Bool) (m : Mem)
    (xs : List (Reason × AttemptObs)) (hall : ∀ x ∈ xs, FailsFor rescope m x.1 x.2)
    (hch : reasonsChange (xs.map Prod.fst) = true) (n : Nat) :
    runStage none rescope m n (xs.map Prod.snd) = .outOfOracle :=
  changing_failures_from rescope m xs hall hch none 0 n (by intro r _; simp)

/-- DR-009: a context-budget failure in a stage is a typed stage failure, not a degraded output:
the stage ends `failed` and adopts nothing. -/
@[dr_claim "DR-009.c5"]
theorem context_overflow_fails_stage (cap : Option Nat) (rescope : Bool) (m : Mem) (n : Nat)
    (as : List AttemptObs) (hn : exceeded cap n = false) :
    runStage cap rescope m n (⟨false, .contextOverflow⟩ :: as) = .failed := by
  simp [runStage, runStageFrom, hn]

/-! ## The pause between retries, and what counts as the same reason (#130) -/

/-- `_retry_pause`, in whole seconds (`RETRY_PAUSE_SECONDS` is `1.0`): what `_run_stage` waits
before attempt `attempt + 1`, after attempt `attempt` failed. Every retry follows a failed
attempt, so the retry after attempt 1 is the first retry. -/
@[py_mirror "logic.workflows.staged._retry_pause"]
def retryPause (attempt : Nat) : Nat := if attempt ≥ 2 then 1 else 0

/-- The schedule behind DR-030.c23 ("Every retry after the first waits one second first"): the
retry after attempt 1 waits nothing; every later one waits one second. Untagged: the runner
model has no time, so that both retry paths of `_run_stage` take this pause is left to the
tests (see c23's reason in `spec/claims/DR-030.toml`). -/
theorem pause_after_first_retry :
    retryPause 1 = 0 ∧ ∀ attempt, attempt ≥ 2 → retryPause attempt = 1 := by
  refine ⟨by decide, fun a h => by simp [retryPause, h]⟩

abbrev Str := List Char

/-- Python's `str.split()` separators, in ASCII (the differential tests stay in ASCII). -/
def isPySpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0x0b || c.toNat == 0x0c ||
  (0x1c ≤ c.toNat && c.toNat ≤ 0x1f)

/-- `str.split()`: the runs of non-separators. -/
def pyWords : Str → Str → List Str
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | c :: cs, cur =>
    if isPySpace c then (if cur.isEmpty then pyWords cs [] else cur.reverse :: pyWords cs [])
    else pyWords cs (c :: cur)

/-- `" ".join(text.split()).casefold()`, with ASCII case folding. -/
def fold (s : Str) : Str := (List.intercalate [' '] (pyWords s [])).map Char.toLower

def isW (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `_MISSING_SECTION.match(text)`, the section's name: `\Amissing the '([^']+)' section\b`. -/
def missingSection (t : Str) : Option Str :=
  let pre := "missing the '".toList
  if pre.isPrefixOf t then
    let r := t.drop pre.length
    let sec := r.takeWhile (· != '\'')
    let rest := r.dropWhile (· != '\'')
    let post := "' section".toList
    if !sec.isEmpty && post.isPrefixOf rest &&
        !(match (rest.drop post.length).head? with | some c => isW c | none => false)
    then some sec else none
  else none

/-- `_FOLDED_KINDS`: complaints whose rest is the model's output, each one reason. -/
def foldedKinds : List (Str × Str) :=
  [("malformed ledger line:".toList, "malformed:".toList),
   ("duplicate requirement id:".toList, "duplicate:".toList),
   ("the requirement ids changed:".toList, "ids-changed:".toList)]

/-- The reason of the first kind in `foldedKinds` the folded complaint starts with. -/
def foldedKind (t : Str) : Option Str :=
  (foldedKinds.find? (fun p => p.1.isPrefixOf t)).map (·.2)

/-- `_TOO_LARGE.match(text)`, the artifact's name:
`\Athe '([^']+)' artifact is \d+ characters, over the `. -/
def tooLarge (t : Str) : Option Str :=
  let pre := "the '".toList
  if pre.isPrefixOf t then
    let r := t.drop pre.length
    let name := r.takeWhile (· != '\'')
    let rest := r.dropWhile (· != '\'')
    let mid := "' artifact is ".toList
    if !name.isEmpty && mid.isPrefixOf rest then
      let r2 := rest.drop mid.length
      if !(r2.takeWhile Char.isDigit).isEmpty &&
          " characters, over the ".toList.isPrefixOf (r2.dropWhile Char.isDigit)
      then some name else none
    else none
  else none

/-- What follows the last occurrence of `m` in a list (`.*m(.*)\Z`), if `m` occurs. -/
def afterLast (m : Str) : Str → Option Str
  | [] => if m.isEmpty then some [] else none
  | t@(_ :: rest) =>
    match afterLast m rest with
    | some r => some r
    | none => if m.isPrefixOf t then some (t.drop m.length) else none

/-- `_REFUSED_STATUS.match(text)`: the requirement and the allowed statuses of
`\Arequirement (\S+) has status .*; this stage may only use: (.*)\Z`, on folded text (where
the only whitespace left is a single space). -/
def refusedStatus (t : Str) : Option (Str × Str) :=
  let pre := "requirement ".toList
  if pre.isPrefixOf t then
    let r := t.drop pre.length
    let id := r.takeWhile (· != ' ')
    let rest := r.dropWhile (· != ' ')
    let mid := " has status ".toList
    if !id.isEmpty && mid.isPrefixOf rest then
      (afterLast "; this stage may only use: ".toList (rest.drop mid.length)).map (id, ·)
    else none
  else none

/-- `_failure_reason`: `missing:` and the section's name; `malformed:`, `duplicate:` or
`ids-changed:` for those kinds whatever they quote; `too-large:` and the artifact's name;
`status:` with the requirement and the allowed statuses; or `text:` and the folded complaint. -/
@[py_mirror "logic.workflows.staged._failure_reason"]
def failureReason (s : Str) : Str :=
  let t := fold s
  match missingSection t with
  | some sec => "missing:".toList ++ sec
  | none =>
    match foldedKind t with
    | some k => k
    | none =>
      match tooLarge t with
      | some n => "too-large:".toList ++ n
      | none =>
        match refusedStatus t with
        | some (i, a) => "status:".toList ++ i ++ ' ' :: a
        | none => "text:".toList ++ t

/-- `_failure_reason` before #161, untagged: the model's quoted text counted. -/
def failureReasonBefore (s : Str) : Str :=
  let t := fold s
  match missingSection t with
  | some sec => "missing:".toList ++ sec
  | none => "text:".toList ++ t

/-- DR-030 as amended (#130): "Two failures have the same reason when the complaint is the same once
case is ignored, runs of whitespace count as one space and whitespace at either end is dropped,
or when both name the same missing section." The reason depends only on the folded complaint,
and two complaints naming the same missing section have the same reason whatever else they say.
(The converse no longer holds since #161; see `quoted_text_does_not_count`.) -/
@[dr_claim "DR-030.c21"]
theorem same_reason_when (s t : Str)
    (h : fold s = fold t ∨ ∃ sec, missingSection (fold s) = some sec ∧
      missingSection (fold t) = some sec) :
    failureReason s = failureReason t := by
  rcases h with h | ⟨sec, hs, ht⟩
  · simp [failureReason, h]
  · simp [failureReason, hs, ht]

/-- Before #161, untagged: two complaints with the same reason were the same once folded, or
named the same missing section, so a malformed line that changed was a new reason each time. -/
theorem same_reason_only_when_before (s t : Str)
    (h : failureReasonBefore s = failureReasonBefore t) :
    fold s = fold t ∨ ∃ sec, missingSection (fold s) = some sec ∧
      missingSection (fold t) = some sec := by
  simp only [failureReasonBefore] at h
  cases hs : missingSection (fold s) <;> cases ht : missingSection (fold t) <;>
    rw [hs, ht] at h <;> simp_all

/-- DR-030 as amended (#161): "What varies with the model's output in a complaint does not count:
two complaints of the same kind have the same reason whatever they quote, when the kind is a
malformed ledger line, a duplicate requirement ID or changed requirement IDs; two that an
artifact is over the size limit have the same reason when they name the same artifact, whatever
its length; and two that refuse a requirement's status have the same reason when they name the
same requirement and the same allowed statuses, whatever status they quote." Stated for any two
complaints, and on the complaints AutoSE writes; the kinds stay different reasons. -/
@[dr_claim "DR-030.c29"]
theorem quoted_text_does_not_count :
    (∀ (s t : Str) (k : Str), missingSection (fold s) = none → missingSection (fold t) = none →
      foldedKind (fold s) = some k → foldedKind (fold t) = some k →
      failureReason s = failureReason t) ∧
    (∀ (s t : Str) (n : Str), missingSection (fold s) = none →
      missingSection (fold t) = none → foldedKind (fold s) = none → foldedKind (fold t) = none →
      tooLarge (fold s) = some n → tooLarge (fold t) = some n →
      failureReason s = failureReason t) ∧
    (∀ (s t : Str) (p : Str × Str), missingSection (fold s) = none →
      missingSection (fold t) = none → foldedKind (fold s) = none → foldedKind (fold t) = none →
      tooLarge (fold s) = none → tooLarge (fold t) = none →
      refusedStatus (fold s) = some p → refusedStatus (fold t) = some p →
      failureReason s = failureReason t) ∧
    (failureReason ("Duplicate requirement ID: R1".toList) =
      failureReason ("Duplicate requirement ID: R9".toList) ∧
     failureReason ("The requirement IDs changed: invented R7. Echo back".toList) =
      failureReason ("The requirement IDs changed: dropped R1; invented R8. Echo back".toList) ∧
     failureReason ("the 'plan' artifact is 61234 characters, over the 60000 limit".toList) =
      failureReason ("the 'plan' artifact is 70001 characters, over the 60000 limit".toList) ∧
     failureReason ("the 'plan' artifact is 61234 characters, over the 60000 limit".toList) ≠
      failureReason ("the 'execution_summary' artifact is 61234 characters, over the 60000 limit".toList) ∧
     failureReason ("Duplicate requirement ID: R1".toList) ≠
      failureReason ("The requirement IDs changed: invented R7".toList)) ∧
    (failureReason ("Malformed ledger line: '- R1 a'. Expected '- R1 [Status] — description'.".toList) =
      failureReason ("Malformed ledger line: '- R1 b'. Expected '- R1 [Status] — description'.".toList) ∧
     failureReason ("Requirement R1 has status 'Done'; this stage may only use: Not Started.".toList) =
      failureReason ("Requirement R1 has status 'x'; y'; this stage may only use: Not Started.".toList) ∧
     failureReason ("Requirement R1 has status 'Done'; this stage may only use: Not Started.".toList) ≠
      failureReason ("Requirement R2 has status 'Done'; this stage may only use: Not Started.".toList) ∧
     failureReason ("Malformed ledger line: '- R1 a'.".toList) ≠
      failureReason ("Missing the '## REQUIREMENTS STATUS' section.".toList) ∧
     failureReason ("Malformed ledger line: '- R1 a'.".toList) ≠
      failureReason ("Requirement R1 has status 'Done'; this stage may only use: Not Started.".toList)) := by
  refine ⟨fun s t k hs ht ks kt => ?_, fun s t n hs ht ks kt ls lt => ?_,
    fun s t p hs ht ks kt ls lt rs rt => ?_, by decide +kernel, by decide +kernel⟩
  · simp [failureReason, hs, ht, ks, kt]
  · simp [failureReason, hs, ht, ks, kt, ls, lt]
  · simp [failureReason, hs, ht, ks, kt, ls, lt, rs, rt]

/-- The complaints `parse_requirements` writes, folded: case and spacing do not change the
reason, the missing ledger is one reason whatever follows it, and a different malformed line
or a different missing section is a different reason. -/
example :
    let missing := "Missing the '## REQUIREMENTS STATUS' section. End the response with exactly one such section, one line per requirement.".toList
    failureReason missing = failureReason ("  MISSING THE '##  REQUIREMENTS STATUS'  SECTION. end the response\nwith exactly one such section, one line per requirement.".toList) ∧
    failureReason missing = failureReason ("Missing the '## REQUIREMENTS STATUS' section, again.".toList) ∧
    failureReason missing = "missing:## requirements status".toList ∧
    failureReason missing ≠ failureReason ("Missing the '## VERDICT' section.".toList) ∧
    failureReasonBefore ("Malformed ledger line: '- R1 a'.".toList) ≠
      failureReasonBefore ("Malformed ledger line: '- R1 b'.".toList) ∧
    failureReason ("Missing the '## X' sections".toList) = "text:missing the '## x' sections".toList := by
  decide +kernel

end AutoSE.Pipeline.Runner
