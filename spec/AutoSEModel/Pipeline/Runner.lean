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

/-- What `_run_stage` compares between refused attempts: the problem `_adopt` raised and the
folded complaint (`Output.why`). -/
abbrev Reason := Problem × Nat

/-- `SAME_FAILURE_LIMIT`. -/
def sameFailureLimit : Nat := 5

/-- What `_repair_format` (then `_adopt`) gives for a refused output: `none` unless the problem
is a format error and the repair's output is adopted. -/
def repairOf (rescope : Bool) (m : Mem) (p : Problem) (rep : Option Output) : Option Mem :=
  if p == .format then
    (match rep with
     | some r => match adopt rescope r m with | .ok m' => some m' | .error _ => none
     | none => none)
  else none

/-- `for attempt in counted(bounds.stage_attempts)`, as since #130: `n` is the 1-based attempt
number, `last` and `run` are `last_reason` and `same_in_a_row`. An incomplete attempt starts
the count again; with no cap (`stage_attempts` is `None`), the `sameFailureLimit`-th refusal in
a row for the same reason fails the stage. The pause before a retry is not modelled here (it is
`formatRetryPause`); a stop during it is the next attempt's `stopBefore`. -/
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
    | .incomplete => runStageFrom cap rescope m none 0 (n + 1) as
    | .output o rep =>
      match adopt rescope o m with
      | .ok m' => .adopted m' false
      | .error p =>
        match repairOf rescope m p rep with
        | some m' => .adopted m' true
        | none =>
          let run' := if last == some (p, o.why) then run + 1 else 1
          if cap.isNone && decide (run' ≥ sameFailureLimit) then .failed
          else runStageFrom cap rescope m (some (p, o.why)) run' (n + 1) as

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
    | .incomplete => runStageBefore cap rescope m (n + 1) as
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
    · split at h
      · rename_i m'' hm; cases h; exact ⟨_, hm⟩
      · split at h
        · rename_i m'' hr; cases h; exact repairOf_adopt hr
        · split at h <;> split at h <;> first | cases h | exact ih _ _ _ h

/-- With a cap, the runner is the one before #130: the same-reason stop only applies when no
`max_format_retries` is configured, so a configured cap is applied exactly as before. -/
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
        · split
          · rfl
          · split
            · rfl
            · simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ih _ _ _

/-- DR-030 as amended (#130): "A configured `max_format_retries` is applied exactly as before,
and the same-reason stop does not apply to it." Whatever the attempts, a capped stage ends as
the runner before #130 ended it. -/
@[dr_claim "DR-030.c24"]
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
        ho, repairOf, beq_self_eq_true]
      exact ih (n + 1) (by omega)
  exact key c 1 (by omega)

/-- What DR-030 accepted before #130, for a malformed ledger: with the default `stage_attempts`
(`none`) a stage whose every reply has a ledger that does not parse, and whose format repair
fails too, never ended on its own. However many such attempts the world supplied, the stage had
neither adopted nor failed when they ran out (`outOfOracle`): only a stop or a valid reply
ended it, and nothing spaced the attempts out. This was DR-030.c18, which the 2026-12-11
amendment retires. -/
theorem malformed_ledger_loops_until_stopped_before (rescope : Bool) (m : Mem) (o : Output)
    (ho : o.ledger = none) (k n : Nat) :
    runStageBefore none rescope m n (List.replicate k ⟨false, .output o none⟩) = .outOfOracle := by
  induction k generalizing n with
  | zero => simp [runStageBefore, exceeded]
  | succ k ih =>
    simp only [List.replicate_succ, runStageBefore, exceeded, Bool.false_eq_true, ↓reduceIte,
      adopt, ho, repairOf, beq_self_eq_true]
    exact ih (n + 1)

/-- The same input now: five replies refused for the same reason end the stage. -/
theorem same_refusals_from (rescope : Bool) (m : Mem) (o : Output) (ho : o.ledger = none)
    (rest : List AttemptObs) :
    ∀ k run n, run + k = sameFailureLimit → 0 < k →
      runStageFrom none rescope m (if run = 0 then none else some (.format, o.why)) run n
        (List.replicate k ⟨false, .output o none⟩ ++ rest) = .failed := by
  intro k
  induction k with
  | zero => intro run n _ hk; omega
  | succ k ih =>
    intro run n hrk _
    simp only [List.replicate_succ, List.cons_append, runStageFrom, exceeded, Bool.false_eq_true,
      ↓reduceIte, adopt, ho, repairOf, beq_self_eq_true, Option.isNone_none, Bool.true_and]
    have hrun : (if (if run = 0 then (none : Option Reason) else some (Problem.format, o.why)) ==
        some (Problem.format, o.why) then run + 1 else 1) = run + 1 := by
      by_cases h0 : run = 0 <;> simp [h0]
    rw [hrun]
    by_cases hk : k = 0
    · subst hk; simp [sameFailureLimit] at hrk ⊢; omega
    · have hlt : ¬ (run + 1 ≥ sameFailureLimit) := by omega
      simp only [hlt, decide_false]
      have := ih (run + 1) (n + 1) (by omega) (by omega)
      simpa using this

/-- DR-030 as amended (#130): "With `max_format_retries` unset, a stage whose reply is refused
for the same reason five times in a row fails as a typed stage failure (DR-009)". Five attempts
whose replies have the same unparseable ledger, and whose repairs fail, end the stage `failed`,
whatever would have come after them; four do not. -/
@[dr_claim "DR-030.c19"]
theorem same_refusal_stops_stage (rescope : Bool) (m : Mem) (o : Output) (ho : o.ledger = none)
    (n : Nat) (rest : List AttemptObs) :
    runStage none rescope m n
        (List.replicate sameFailureLimit ⟨false, .output o none⟩ ++ rest) = .failed ∧
      runStage none rescope m n (List.replicate (sameFailureLimit - 1) ⟨false, .output o none⟩)
        = .outOfOracle := by
  constructor
  · have := same_refusals_from rescope m o ho rest sameFailureLimit 0 n (by simp)
      (by simp [sameFailureLimit])
    simpa [runStage] using this
  · simp [runStage, sameFailureLimit, runStageFrom, exceeded, adopt, ho, repairOf]

/-- Each reply is refused for a different reason than the one before it. -/
def changes : List Output → Bool
  | a :: b :: rest => a.why != b.why && changes (b :: rest)
  | _ => true

/-- A refusal for a different reason than the last restarts the count. -/
theorem changing_from (rescope : Bool) (m : Mem) (os : List Output)
    (hall : ∀ o ∈ os, o.ledger = none) (hch : changes os = true) :
    ∀ (last : Option Reason) (run n : Nat),
      (∀ o ∈ os.head?, last ≠ some (.format, o.why)) →
      runStageFrom none rescope m last run n (os.map fun o => ⟨false, .output o none⟩)
        = .outOfOracle := by
  induction os with
  | nil => intro last run n _; simp [runStageFrom, exceeded]
  | cons o os ih =>
    intro last run n hhead
    have ho : o.ledger = none := hall o (by simp)
    have hne : last ≠ some (.format, o.why) := hhead o (by simp)
    have hbeq : (last == some (Problem.format, o.why)) = false := by simpa using hne
    simp only [List.map_cons, runStageFrom, exceeded, Bool.false_eq_true, ↓reduceIte, adopt, ho,
      repairOf, beq_self_eq_true, hbeq, Option.isNone_none, Bool.true_and, sameFailureLimit]
    simp only [show ¬ (1 ≥ 5) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    have htail : changes os = true := by
      cases os with
      | nil => rfl
      | cons b bs => simp only [changes, Bool.and_eq_true] at hch; exact hch.2
    apply ih (fun x hx => hall x (by simp [hx])) htail
    intro o' ho' h
    cases os with
    | nil => simp at ho'
    | cons b bs =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ho'
      subst ho'
      simp only [changes, Bool.and_eq_true, bne_iff_ne, ne_eq] at hch
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
      exact hch.1 h

/-- DR-030 as amended (#130): "A model whose complaint changes from one attempt to the next is
not stopped: it still loops until someone stops it." With no cap, replies that are all refused,
each for a different reason than the one before, never end the stage on their own: however
many there are, it has neither adopted nor failed when they run out. This is what remains of
the old DR-030.c18. -/
@[dr_claim "DR-030.c21"]
theorem changing_refusals_loop_until_stopped (rescope : Bool) (m : Mem) (os : List Output)
    (hall : ∀ o ∈ os, o.ledger = none) (hch : changes os = true) (n : Nat) :
    runStage none rescope m n (os.map fun o => ⟨false, .output o none⟩) = .outOfOracle :=
  changing_from rescope m os hall hch none 0 n (by intro o _; simp)

/-- DR-009: a context-budget failure in a stage is a typed stage failure, not a degraded output:
the stage ends `failed` and adopts nothing. -/
@[dr_claim "DR-009.c5"]
theorem context_overflow_fails_stage (cap : Option Nat) (rescope : Bool) (m : Mem) (n : Nat)
    (as : List AttemptObs) (hn : exceeded cap n = false) :
    runStage cap rescope m n (⟨false, .contextOverflow⟩ :: as) = .failed := by
  simp [runStage, runStageFrom, hn]

/-! ## The pause between format retries, and what counts as the same reason (#130) -/

/-- `_format_retry_pause`, in whole seconds (`FORMAT_RETRY_PAUSE_SECONDS` is `1.0`): what
`_run_stage` waits before attempt `attempt + 1` after a format refusal. -/
@[py_mirror "logic.workflows.staged._format_retry_pause"]
def formatRetryPause (attempt : Nat) : Nat := if attempt ≥ 2 then 1 else 0

/-- DR-030 as amended (#130): "Every format retry after the first waits one second first". The
retry after attempt 1 waits nothing; every later one waits one second. -/
@[dr_claim "DR-030.c22"]
theorem pause_after_first_retry :
    formatRetryPause 1 = 0 ∧ ∀ attempt, attempt ≥ 2 → formatRetryPause attempt = 1 := by
  refine ⟨by decide, fun a h => by simp [formatRetryPause, h]⟩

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

/-- `_failure_reason`: the folded complaint, or `missing:` and the section's name. -/
@[py_mirror "logic.workflows.staged._failure_reason"]
def failureReason (s : Str) : Str :=
  let t := fold s
  match missingSection t with
  | some sec => "missing:".toList ++ sec
  | none => t

/-- DR-030 as amended (#130): "Two refusals have the same reason when the parser's complaint is
the same once case and spacing are ignored, or when both name the same missing section." The
reason depends only on the folded complaint, and two complaints naming the same missing section
have the same reason whatever else they say. -/
@[dr_claim "DR-030.c20"]
theorem same_reason_when (s t : Str)
    (h : fold s = fold t ∨ ∃ sec, missingSection (fold s) = some sec ∧
      missingSection (fold t) = some sec) :
    failureReason s = failureReason t := by
  rcases h with h | ⟨sec, hs, ht⟩
  · simp [failureReason, h]
  · simp [failureReason, hs, ht]

/-- The complaints `parse_requirements` writes, folded: case and spacing do not change the
reason, the missing ledger is one reason whatever follows it, and a different malformed line
or a different missing section is a different reason. -/
example :
    let missing := "Missing the '## REQUIREMENTS STATUS' section. End the response with exactly one such section, one line per requirement.".toList
    failureReason missing = failureReason ("  MISSING THE '##  REQUIREMENTS STATUS'  SECTION. end the response\nwith exactly one such section, one line per requirement.".toList) ∧
    failureReason missing = failureReason ("Missing the '## REQUIREMENTS STATUS' section, again.".toList) ∧
    failureReason missing = "missing:## requirements status".toList ∧
    failureReason missing ≠ failureReason ("Missing the '## VERDICT' section.".toList) ∧
    failureReason ("Malformed ledger line: '- R1 a'.".toList) ≠
      failureReason ("Malformed ledger line: '- R1 b'.".toList) ∧
    failureReason ("Missing the '## X' sections".toList) = "missing the '## x' sections".toList := by
  decide +kernel

end AutoSE.Pipeline.Runner
