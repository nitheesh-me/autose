/-
The plan review (`StagedWorkflow._review_plan`, DR-045) and the main loop with it
(`StagedWorkflow.stream`), on top of `Runner`'s attempt model; plus DR-068 and DR-003's
loopback bound on `AutoSE.Staged.run`.
-/
import AutoSEModel.Pipeline.Runner

namespace AutoSE.Pipeline.Runner

open AutoSE AutoSE.Staged

/-! ## `_review_plan` -/

inductive Decision where
  | approve
  | revise (feedback : String)
  | edit (o : Output)
  | stop (reason : String)
  deriving Repr

/-- `PlanDecision`, as an adapter returns it: the action and its text (what to change or why to
stop in `feedback`, the replacement in `plan`). `Decision` is the same answer as the runner reads
it.
py_state logic.workflows.review.PlanDecision: action=action, feedback=feedback, plan=plan -/
structure PlanDecision where
  action : String
  feedback : String := ""
  plan : String := ""
  deriving DecidableEq, Repr

@[py_mirror "logic.workflows.review.PlanDecision.approve"]
def PlanDecision.approve : PlanDecision := ⟨"approve", "", ""⟩

@[py_mirror "logic.workflows.review.PlanDecision.revise"]
def PlanDecision.revise (feedback : String) : PlanDecision := ⟨"revise", feedback, ""⟩

@[py_mirror "logic.workflows.review.PlanDecision.edit"]
def PlanDecision.edit (plan : String) : PlanDecision := ⟨"edit", "", plan⟩

/-- `PlanDecision.stop`: the reason, if any, goes in `feedback`. -/
@[py_mirror "logic.workflows.review.PlanDecision.stop"]
def PlanDecision.stop (reason : String := "") : PlanDecision := ⟨"stop", reason, ""⟩

inductive ReviewOut where
  | approved (m : Mem)
  | revised (feedback : String)
  | stopped
  | outOfOracle
  deriving DecidableEq, Repr

/-- What one `PlanReview` shows: the canonical plan and ledger, and why the last edit was
refused, if it was. -/
abbrev Shown := Mem × Option Problem

/-- `decision.feedback.strip() or "revise the plan"`. -/
def reviseText (fb : String) : String :=
  if fb.trimAscii.isEmpty then "revise the plan" else fb.trimAscii.toString

@[py_mirror "logic.workflows.staged.StagedWorkflow._review_plan"]
def reviewPlan (m : Mem) (problem : Option Problem) : List Decision → ReviewOut × List Shown
  | [] => (.outOfOracle, [])
  | d :: ds =>
    let shown : Shown := (m, problem)
    match d with
    | .approve => (.approved m, [shown])
    | .revise fb => (.revised (reviseText fb), [shown])
    | .stop _ => (.stopped, [shown])
    | .edit o =>
      match adopt true o m with
      | .ok m' => (.approved m', [shown])
      | .error p =>
        let r := reviewPlan m (some p) ds
        (r.1, shown :: r.2)

/-- DR-045: an edited plan goes through `_adopt`, the same checks as the model's own plan; one
that fails them is not adopted, and the reviewer is asked again. -/
@[dr_claim "DR-045.c3"]
theorem edit_checked (m : Mem) (pb : Option Problem) (o : Output) (ds : List Decision) :
    (∀ m', adopt true o m = .ok m' → (reviewPlan m pb (.edit o :: ds)).1 = .approved m') ∧
    (∀ p, adopt true o m = .error p →
      reviewPlan m pb (.edit o :: ds) =
        ((reviewPlan m (some p) ds).1, (m, pb) :: (reviewPlan m (some p) ds).2)) := by
  constructor
  · intro m' h; simp [reviewPlan, h]
  · intro p h; simp [reviewPlan, h]

/-- DR-045: a refused edit comes back with the reason, and the plan shown next is the one from
before the edit. -/
@[dr_claim "DR-045.c9"]
theorem refused_edit_unchanged (m : Mem) (pb : Option Problem) (o : Output) (d : Decision)
    (ds : List Decision) (p : Problem) (h : adopt true o m = .error p) :
    (reviewPlan m pb (.edit o :: d :: ds)).2.take 2 = [(m, pb), (m, some p)] := by
  cases d with
  | edit o' => simp only [reviewPlan, h]; split <;> simp
  | _ => simp [reviewPlan, h]

/-- A reviewer's edit is adopted with `rescope`: it may change the requirement IDs. -/
theorem edit_may_rescope (m : Mem) (o : Output) : adopt true o m ≠ .error .idsChanged := by
  unfold adopt
  split
  · simp
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

/-- The model's own re-plan, with a ledger already canonical, must keep its IDs. -/
theorem model_replan_keeps_ids (m : Mem) (o : Output) (ids : List String)
    (hm : m.reqs ≠ []) (ho : o.ledger = some ids) (hd : sameIdSet m.reqs ids = false) :
    adopt false o m = .error .idsChanged := by
  have : m.reqs.isEmpty = false := by cases h : m.reqs <;> simp_all
  simp [adopt, ho, this, hd]

/-! ## The main loop with the review step -/

inductive Ev where
  | stage (s : Stage) (feedback : String)
  | review
  | loopback (target : Stage)
  deriving DecidableEq, Repr

inductive ROutcome where
  | completed | cancelled | attemptsExhausted | timeBudgetExhausted | stageFailed | outOfOracle
  deriving DecidableEq, Repr

structure RS where
  index : Nat := 0
  loopbacks : Nat := 0
  rechecked : Bool := false
  elapsed : Nat := 0
  cancel : Bool := false
  mem : Mem := {}
  feedback : String := ""
  filesChanged : Bool := false
  /-- Execute has run in this run (`executed` in `stream`): files may have changed through a
  shell command, which `filesChanged` does not see (#37). -/
  executed : Bool := false
  /-- The run ended by `stop` at plan review. -/
  stoppedAtReview : Bool := false
  /-- What that stop's message says about the files. `true`: "Stopped at plan review, before
  anything was changed."; `false`: `_cancellation_message`, which says what was kept and names
  the files already changed (#37). -/
  saysNothingChanged : Bool := false
  log : List Ev := []
  deriving Repr

/-- One stage pass as the world produced it. For Plan, the attempts its `_run_stage` saw; for
Execute, whether an accepted write happened. -/
structure ObsR where
  obs : Obs := {}
  planAttempts : List AttemptObs := [⟨false, .output ⟨0, some ["R1"], true, 0⟩ none⟩]
  writes : Bool := false
  deriving Repr

/-- `StagedWorkflow.stream` with `_review_plan` and the Plan stage's adoption. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow.stream"]
def runR (stages : List Stage) (b : Bounds) (gate : Bool) :
    List ObsR → List ReviewOut → RS → ROutcome × RS
  | [], _, s => (.outOfOracle, s)
  | o :: os, revs, s =>
    if s.index ≥ stages.length then (.completed, s) else
    if overBudget b s.elapsed then (.timeBudgetExhausted, s) else
    if s.cancel then (.cancelled, s) else
    let stage := stages[s.index]!
    let s := { s with elapsed := s.elapsed + o.obs.duration,
                      cancel := s.cancel || o.obs.stopRequested,
                      log := s.log ++ [.stage stage s.feedback],
                      feedback := "",
                      filesChanged := s.filesChanged || (stage == .execute && o.writes),
                      executed := s.executed || stage == .execute }
    if o.obs.stopRequested && o.obs.agentNoticedStop then (.cancelled, s) else
    if stage == .plan then
      match runStage none false s.mem 1 o.planAttempts with
      | .failed => (.stageFailed, s)
      | .cancelled => (.cancelled, s)
      | .outOfOracle => (.outOfOracle, s)
      | .adopted m _ =>
        let s := { s with mem := m }
        -- `_check_time` as soon as the stage returns, before the review (#4).
        if !b.lateOnly && overBudget b s.elapsed then (.timeBudgetExhausted, s) else
        if gate then
          match revs with
          | [] => (.outOfOracle, s)
          | r :: rs =>
            let s := { s with log := s.log ++ [.review] }
            match r with
            | .approved m' => runR stages b gate os rs { s with mem := m', index := s.index + 1 }
            | .revised fb =>
              -- `memory.requirements = ()`, then Plan again with the reviewer's words.
              runR stages b gate os rs { s with mem := { s.mem with reqs := [] }, feedback := fb }
            | .stopped =>
              -- `_cancellation_message` once Execute has run or a file has been changed, the fixed
              -- text before.
              (.cancelled, { s with stoppedAtReview := true, saysNothingChanged := !(s.filesChanged || s.executed) })
            | .outOfOracle => (.outOfOracle, s)
        else runR stages b gate os revs { s with index := s.index + 1 }
    -- `_check_time` as soon as the stage returns (#4).
    else if !b.lateOnly && overBudget b s.elapsed then (.timeBudgetExhausted, s)
    else if stage == .validate then
      if o.obs.judged.passed then (.completed, s) else
      let lb := s.loopbacks + 1
      let s := { s with loopbacks := lb }
      if capReached b lb then (.attemptsExhausted, s) else
      let tr : Stage × Bool :=
        if o.obs.judged.uncheckedOnly && !s.rechecked then (Stage.validate, true)
        else (o.obs.judged.target, false)
      let s2 : RS := { s with index := indexOf stages tr.fst, rechecked := tr.snd }
      let s3 : RS := { s2 with feedback := "validator", log := s2.log ++ [Ev.loopback tr.fst] }
      runR stages b gate os revs s3
    else
      runR stages b gate os revs { s with index := s.index + 1 }

/-- DR-045: once the Plan stage has succeeded, the runner asks the gate: the two events logged
by that step are the Plan pass and then the review. -/
@[dr_claim "DR-045.c1"]
theorem review_after_plan (st : List Stage) (b : Bounds) (o : ObsR) (os : List ObsR)
    (r : ReviewOut) (rs : List ReviewOut) (s : RS) (m : Mem) (via : Bool)
    (hi : s.index < st.length) (hp : st[s.index]! = .plan) (hb : overBudget b s.elapsed = false)
    (hc : s.cancel = false) (hs : o.obs.stopRequested = false)
    (hb' : overBudget b (s.elapsed + o.obs.duration) = false)
    (ha : runStage none false s.mem 1 o.planAttempts = .adopted m via) :
    ∃ s', (runR st b true (o :: os) (r :: rs) s = runR st b true os rs s' ∨
           (runR st b true (o :: os) (r :: rs) s).2 = s') ∧
      s'.log = s.log ++ [.stage .plan s.feedback, .review] := by
  have hi' : ¬ st.length ≤ s.index := Nat.not_le.mpr hi
  cases r with
  | approved m' => exact ⟨_, Or.inl (by simp [runR, hi', hb, hb', hc, hs, hp, ha]; rfl), by simp⟩
  | revised fb => exact ⟨_, Or.inl (by simp [runR, hi', hb, hb', hc, hs, hp, ha]; rfl), by simp⟩
  | stopped => exact ⟨_, Or.inr (by simp [runR, hi', hb, hb', hc, hs, hp, ha]; rfl), by simp⟩
  | outOfOracle => exact ⟨_, Or.inr (by simp [runR, hi', hb, hb', hc, hs, hp, ha]; rfl), by simp⟩

/-- DR-045: "revise" runs Plan again (the index stays on Plan) with the reviewer's words as the
next stage's feedback, and the old ledger dropped. -/
@[dr_claim "DR-045.c2"]
theorem revise_replans (st : List Stage) (b : Bounds) (o : ObsR) (os : List ObsR)
    (fb : String) (rs : List ReviewOut) (s : RS) (m : Mem) (via : Bool)
    (hi : s.index < st.length) (hp : st[s.index]! = .plan) (hb : overBudget b s.elapsed = false)
    (hc : s.cancel = false) (hs : o.obs.stopRequested = false)
    (hb' : overBudget b (s.elapsed + o.obs.duration) = false)
    (ha : runStage none false s.mem 1 o.planAttempts = .adopted m via) :
    ∃ s', runR st b true (o :: os) (.revised fb :: rs) s = runR st b true os rs s' ∧
      s'.index = s.index ∧ s'.feedback = fb ∧ s'.mem.reqs = [] := by
  have hi' : ¬ st.length ≤ s.index := Nat.not_le.mpr hi
  refine ⟨⟨s.index, s.loopbacks, s.rechecked, s.elapsed + o.obs.duration, false,
    { m with reqs := [] }, fb, s.filesChanged || (Stage.plan == Stage.execute && o.writes),
    s.executed || Stage.plan == Stage.execute, s.stoppedAtReview, s.saysNothingChanged, s.log ++ [.stage .plan s.feedback, .review]⟩, ?_, rfl, rfl, rfl⟩
  simp [runR, hi', hb, hb', hc, hs, hp, ha]

/-- DR-045: with no gate, the review oracle is never consulted: nothing waits, and the run is
the same whatever a reviewer would have said. -/
@[dr_claim "DR-045.c5"]
theorem no_gate_no_wait (st : List Stage) (b : Bounds) (os : List ObsR)
    (revs revs' : List ReviewOut) (s : RS) :
    runR st b false os revs s = runR st b false os revs' s := by
  induction os generalizing s with
  | nil => simp [runR]
  | cons o os ih =>
    simp only [runR, Bool.false_eq_true, ↓reduceIte, ih]

/-- DR-045: a model's re-plan that the validator asked for still has to keep the IDs; one the
person asked for (the ledger was dropped) or edited (`rescope`) may change them. -/
@[dr_claim "DR-045.c6"]
theorem scope_rules :
    (∀ m o, adopt true o m ≠ .error .idsChanged) ∧
    (∀ (m : Mem) (o : Output), m.reqs = [] → adopt false o m ≠ .error .idsChanged) ∧
    (∀ m o ids, m.reqs ≠ [] → o.ledger = some ids → sameIdSet m.reqs ids = false →
      adopt false o m = .error .idsChanged) := by
  refine ⟨edit_may_rescope, ?_, model_replan_keeps_ids⟩
  intro m o h
  unfold adopt
  split
  · simp
  · simp only [h, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

/-- DR-045.c14 (#37): a re-plan Validate asked for is reviewed too. A re-plan is a Plan pass
after a loopback (`loopbacks > 0`, and Execute has run); `review_after_plan` holds for every
state, so that pass is followed by the review like the first. -/
@[dr_claim "DR-045.c14"]
theorem replan_reviewed (st : List Stage) (b : Bounds) (o : ObsR) (os : List ObsR)
    (r : ReviewOut) (rs : List ReviewOut) (s : RS) (m : Mem) (via : Bool)
    (_hre : s.loopbacks > 0)
    (hi : s.index < st.length) (hp : st[s.index]! = .plan) (hb : overBudget b s.elapsed = false)
    (hc : s.cancel = false) (hs : o.obs.stopRequested = false)
    (hb' : overBudget b (s.elapsed + o.obs.duration) = false)
    (ha : runStage none false s.mem 1 o.planAttempts = .adopted m via) :
    ∃ s', (runR st b true (o :: os) (r :: rs) s = runR st b true os rs s' ∨
           (runR st b true (o :: os) (r :: rs) s).2 = s') ∧
      s'.log = s.log ++ [.stage .plan s.feedback, .review] :=
  review_after_plan st b o os r rs s m via hi hp hb hc hs hb' ha

def craftR : List Stage := [.plan, .execute, .validate]
def okPlan : ObsR := {}

/-- DR-045, as amended for #37: "stop" ends the run as a stop does, `cancelled`, and changes
nothing: the files changed afterwards are the files changed before the review. Before Execute
has run that is "nothing" (in any state where only Execute has changed files, which
`files_changed_only_after_execute` shows holds in every run from `{}`), and the message says
so; once it has run (a re-plan Validate asked for), the message is DR-030's (DR-045.c10, c12). -/
@[dr_claim "DR-045.c4"]
theorem stop_at_review_tells_what_changed (st : List Stage) (b : Bounds) (o : ObsR)
    (os : List ObsR) (rs : List ReviewOut) (s : RS) (m : Mem) (via : Bool)
    (hi : s.index < st.length) (hp : st[s.index]! = .plan) (hb : overBudget b s.elapsed = false)
    (hc : s.cancel = false) (hs : o.obs.stopRequested = false)
    (hb' : overBudget b (s.elapsed + o.obs.duration) = false)
    (ha : runStage none false s.mem 1 o.planAttempts = .adopted m via) :
    let r := runR st b true (o :: os) (.stopped :: rs) s
    r.1 = .cancelled ∧ r.2.stoppedAtReview = true ∧ r.2.filesChanged = s.filesChanged ∧
      r.2.saysNothingChanged = (!s.filesChanged && !s.executed) ∧
      ((s.filesChanged = true → s.executed = true) → s.executed = false →
        r.2.filesChanged = false ∧ r.2.saysNothingChanged = true) := by
  have hi' : ¬ st.length ≤ s.index := Nat.not_le.mpr hi
  have hpe : (Stage.plan == Stage.execute) = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [runR, hi', hb, hb', hc, hs, hp, ha, hpe]
  intro hinv hex
  cases hf : s.filesChanged
  · exact ⟨rfl, hex⟩
  · simp [hinv hf] at hex

/-- DR-045.c10 (#37): a stop at plan review says "before anything was changed" exactly when
Execute has not run and no file has been changed; otherwise its message is the one any other
stop gives (`_cancellation_message`). Stated over every run, whatever came before the review.
What that message says (the files, how to review or revert them) is DR-030's text and is not
modelled (DR-045.c15). -/
@[dr_claim "DR-045.c10"]
theorem stop_message_names_changes (st : List Stage) (b : Bounds) (gate : Bool)
    (os : List ObsR) (revs : List ReviewOut) (s : RS) (hs : s.stoppedAtReview = false) :
    let r := runR st b gate os revs s
    r.2.stoppedAtReview = true →
      r.2.saysNothingChanged = (!r.2.filesChanged && !r.2.executed) := by
  induction os generalizing revs s with
  | nil => simp [runR, hs]
  | cons o os ih =>
    intro r
    simp only [r]
    by_cases h1 : s.index ≥ st.length
    · simp [runR, h1, hs]
    by_cases h2 : overBudget b s.elapsed = true
    · simp [runR, h1, h2, hs]
    by_cases h3 : s.cancel = true
    · simp [runR, h1, h2, h3, hs]
    by_cases h4 : (o.obs.stopRequested && o.obs.agentNoticedStop) = true
    · simp [runR, h1, h2, h3, h4, hs]
    simp only [Bool.not_eq_true] at h2 h3 h4
    by_cases h5 : b.lateOnly = false ∧ overBudget b (s.elapsed + o.obs.duration) = true
    · cases hst : st[s.index]! with
      | plan =>
        cases hrun : runStage none false s.mem 1 o.planAttempts <;>
          simp [runR, h1, h2, h3, h4, hst, hrun, h5, hs]
      | _ => simp [runR, h1, h2, h3, h4, hst, h5, hs]
    cases hst : st[s.index]! with
    | plan =>
      cases hrun : runStage none false s.mem 1 o.planAttempts with
      | failed => simp [runR, h1, h2, h3, h4, h5, hst, hrun, hs]
      | cancelled => simp [runR, h1, h2, h3, h4, h5, hst, hrun, hs]
      | outOfOracle => simp [runR, h1, h2, h3, h4, h5, hst, hrun, hs]
      | adopted m via =>
        cases gate with
        | false =>
          simp [runR, h1, h2, h3, h4, h5, hst, hrun]
          exact ih _ _ (by simp [hs])
        | true =>
          cases revs with
          | nil => simp [runR, h1, h2, h3, h4, h5, hst, hrun, hs]
          | cons rv rs =>
            cases rv with
            | approved m' =>
              simp [runR, h1, h2, h3, h4, h5, hst, hrun]
              exact ih _ _ (by simp [hs])
            | revised fb =>
              simp [runR, h1, h2, h3, h4, h5, hst, hrun]
              exact ih _ _ (by simp [hs])
            | stopped => simp [runR, h1, h2, h3, h4, h5, hst, hrun]
            | outOfOracle => simp [runR, h1, h2, h3, h4, h5, hst, hrun, hs]
    | validate =>
      by_cases hj : o.obs.judged.passed = true
      · simp [runR, h1, h2, h3, h4, h5, hst, hj, hs]
      by_cases hcap : capReached b (s.loopbacks + 1) = true
      · simp [runR, h1, h2, h3, h4, h5, hst, hj, hcap, hs]
      simp at hj hcap
      simp [runR, h1, h2, h3, h4, h5, hst, hj, hcap]
      exact ih _ _ (by simp [hs])
    | execute =>
      simp [runR, h1, h2, h3, h4, h5, hst]
      exact ih _ _ (by simp [hs])
    | design =>
      simp [runR, h1, h2, h3, h4, h5, hst]
      exact ih _ _ (by simp [hs])

/-- Only Execute changes files (`write_file` and `edit_file` are Execute's tools): in any run
from a state where that holds, a changed file means Execute has run. The fresh state `{}` holds
it, so before Execute has run nothing has been changed (DR-045.c4 as amended). -/
theorem files_changed_only_after_execute (st : List Stage) (b : Bounds) (gate : Bool)
    (os : List ObsR) (revs : List ReviewOut) (s : RS)
    (hinv : s.filesChanged = true → s.executed = true) :
    let r := runR st b gate os revs s
    r.2.filesChanged = true → r.2.executed = true := by
  induction os generalizing revs s with
  | nil => simpa [runR] using hinv
  | cons o os ih =>
    intro r
    simp only [r]
    by_cases h1 : s.index ≥ st.length
    · simpa [runR, h1] using hinv
    by_cases h2 : overBudget b s.elapsed = true
    · simpa [runR, h1, h2] using hinv
    by_cases h3 : s.cancel = true
    · simpa [runR, h1, h2, h3] using hinv
    by_cases h4 : (o.obs.stopRequested && o.obs.agentNoticedStop) = true
    · simp [runR, h1, h2, h3, h4]
      rintro (h | ⟨h, -⟩)
      · exact Or.inl (hinv h)
      · exact Or.inr h
    simp only [Bool.not_eq_true] at h2 h3 h4
    by_cases h5 : b.lateOnly = false ∧ overBudget b (s.elapsed + o.obs.duration) = true
    · cases hst : st[s.index]! with
      | plan =>
        cases hrun : runStage none false s.mem 1 o.planAttempts <;>
          (simp [runR, h1, h2, h3, h4, hst, hrun, h5] <;> simp_all)
      | _ => (simp [runR, h1, h2, h3, h4, hst, h5] <;> simp_all)
    have hpe : (Stage.plan == Stage.execute) = false := by decide
    cases hst : st[s.index]! with
    | plan =>
      cases hrun : runStage none false s.mem 1 o.planAttempts with
      | failed => simpa [runR, h1, h2, h3, h4, h5, hst, hrun, hpe] using hinv
      | cancelled => simpa [runR, h1, h2, h3, h4, h5, hst, hrun, hpe] using hinv
      | outOfOracle => simpa [runR, h1, h2, h3, h4, h5, hst, hrun, hpe] using hinv
      | adopted m via =>
        cases gate with
        | false =>
          simp [runR, h1, h2, h3, h4, h5, hst, hrun, hpe]
          exact ih _ _ (by simpa using hinv)
        | true =>
          cases revs with
          | nil => simpa [runR, h1, h2, h3, h4, h5, hst, hrun, hpe] using hinv
          | cons rv rs =>
            cases rv with
            | approved m' =>
              simp [runR, h1, h2, h3, h4, h5, hst, hrun, hpe]
              exact ih _ _ (by simpa using hinv)
            | revised fb =>
              simp [runR, h1, h2, h3, h4, h5, hst, hrun, hpe]
              exact ih _ _ (by simpa using hinv)
            | stopped => simpa [runR, h1, h2, h3, h4, h5, hst, hrun, hpe] using hinv
            | outOfOracle => simpa [runR, h1, h2, h3, h4, h5, hst, hrun, hpe] using hinv
    | validate =>
      by_cases hj : o.obs.judged.passed = true
      · simpa [runR, h1, h2, h3, h4, h5, hst, hj] using hinv
      by_cases hcap : capReached b (s.loopbacks + 1) = true
      · simpa [runR, h1, h2, h3, h4, h5, hst, hj, hcap] using hinv
      simp at hj hcap
      simp [runR, h1, h2, h3, h4, h5, hst, hj, hcap]
      exact ih _ _ (by simpa using hinv)
    | execute =>
      simp [runR, h1, h2, h3, h4, h5, hst]
      exact ih _ _ (by simp)
    | design =>
      simp [runR, h1, h2, h3, h4, h5, hst]
      exact ih _ _ (by simpa using hinv)

/-- DR-045.c12 (#37): once Execute has run, a stop at plan review never says nothing changed,
even when no file it wrote is tracked (a shell command's changes are not). The card, notification,
inbox and menu (c13) are rendered in the browser and not modelled. -/
@[dr_claim "DR-045.c12"]
theorem after_execute_never_nothing_changed (st : List Stage) (b : Bounds) (gate : Bool)
    (os : List ObsR) (revs : List ReviewOut) (s : RS) (hs : s.stoppedAtReview = false) :
    let r := runR st b gate os revs s
    r.2.stoppedAtReview = true → r.2.executed = true → r.2.saysNothingChanged = false := by
  intro r h he
  have := stop_message_names_changes st b gate os revs s hs h
  simp [r, this, he]

/-- Execute ran a command that changed a file, but wrote nothing through `write_file`: a stop
at the re-plan review still does not say nothing changed. -/
theorem now_stop_after_untracked_change :
    let r := runR craftR {} true
      [okPlan, {}, { obs := { judged := ⟨false, .plan, false⟩ } }, okPlan]
      [.approved { plan := some 0, reqs := ["R1"] }, .stopped] {}
    r.1 = .cancelled ∧ r.2.filesChanged = false ∧ r.2.executed = true ∧
      r.2.saysNothingChanged = false := by
  decide +kernel

/-- Before #37 this run, a stop at the re-plan review after Execute wrote, was told "before
anything was changed". Now: it still ends `cancelled` with the change on disk, and the message
names it. -/
theorem now_stop_after_loopback_names_changes :
    let r := runR craftR {} true
      [okPlan, { writes := true }, { obs := { judged := ⟨false, .plan, false⟩ } }, okPlan]
      [.approved { plan := some 0, reqs := ["R1"] }, .stopped] {}
    r.1 = .cancelled ∧ r.2.stoppedAtReview = true ∧ r.2.filesChanged = true ∧
      r.2.saysNothingChanged = false := by
  decide +kernel

/-- The first review, before Execute: a stop there says nothing changed, and nothing has. -/
theorem first_stop_says_nothing_changed :
    let r := runR craftR {} true [okPlan] [.stopped] {}
    r.1 = .cancelled ∧ r.2.filesChanged = false ∧ r.2.saysNothingChanged = true := by
  decide +kernel

/-! ## DR-068: one approving pass ends the run -/

/-- DR-068: a Validate pass that approves ends the run as `completed`; nothing runs after it.
(A stop asked for during that pass makes it `cancelled` instead, DR-030, #5; a pass that ends
past the time budget makes it `time_budget_exhausted`, DR-009, #4.) -/
@[dr_claim "DR-068.c1"]
theorem approving_pass_ends_run (st : List Stage) (b : Bounds) (o : Obs) (os : List Obs) (s : St)
    (hi : s.index < st.length) (hv : st[s.index]! = .validate)
    (hb : overBudget b s.elapsed = false) (hc : s.cancel = false)
    (hb' : overBudget b (s.elapsed + o.duration) = false)
    (hs : o.stopRequested = false) (hp : o.judged.passed = true) :
    (run st b (o :: os) s).1 = .completed := by
  have hi' : ¬ st.length ≤ s.index := Nat.not_le.mpr hi
  simp [run, hi', hb, hb', hc, hv, hp, hs]

/-- DR-068: Validate may mark work `Verified` without any check having run: the verdict does
not look at evidence, so a bare `Verified` and `PASS` passes. -/
@[dr_claim "DR-068.c3"]
theorem verified_without_running :
    (deriveVerdict (some (true, [])) [⟨"R1", "anything", .verified⟩]).passed = true := by
  decide +kernel

/-! ## DR-003: loopbacks under the default bounds -/

def failRound : List Obs := [{}, { judged := ⟨false, .execute, false⟩ }]

/-- One more rejected Execute/Validate round, from Execute. -/
def round (s : St) : St :=
  { (s.enter .execute {}).enter .validate { judged := ⟨false, .execute, false⟩ } with
    index := 1, loopbacks := s.loopbacks + 1, rechecked := false, feedback := some .rejected }

/-- The state after `k` more rejected Execute/Validate rounds. -/
def after : St → Nat → St
  | s, 0 => s
  | s, k + 1 => after (round s) k

theorem after_loopbacks : ∀ (s : St) (k : Nat), (after s k).loopbacks = s.loopbacks + k
  | s, 0 => rfl
  | s, k + 1 => by rw [after, after_loopbacks]; simp [round]; omega

theorem rounds_continue (k : Nat) (os : List Obs) (s : St) (hi : s.index = 1)
    (hc : s.cancel = false) (hr : s.rechecked = false) :
    run craft {} ((List.replicate k failRound).flatten ++ os) s = run craft {} os (after s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have step : ∀ os', run craft {} (failRound ++ os') s = run craft {} os' (round s) := by
      intro os'
      have hx : (List.findIdx? (fun x => x == Stage.execute)
          [Stage.plan, Stage.execute, Stage.validate]).getD 0 = 1 := by decide
      simp [run, failRound, craft, overBudget, capReached, indexOf, hx, hi, hc, hr, round, St.enter]
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, step,
      ih _ rfl (by simp [round, St.enter, hc]) rfl]
    rfl

/-- Before #60: DR-003 said Validate's loopbacks are "bounded by an attempt cap and time budget".
Under the default tuning (DR-030) there is neither: for every `k`, `k` rejected rounds are all
run, and the run is still going after them. Kept as the record of the finding; it is also half of
the amended claim below. -/
theorem default_loopbacks_unbounded_before (k : Nat) :
    let r := run craft {} (({} : Obs) :: (List.replicate k failRound).flatten) {}
    r.1 = .outOfOracle ∧ r.2.loopbacks = k := by
  have first : run craft {} (({} : Obs) :: (List.replicate k failRound).flatten) {} =
      run craft {} ((List.replicate k failRound).flatten ++ [])
        { (({} : St).enter .plan {}) with index := 1 } := by
    simp [run, craft, overBudget]
  rw [first, rounds_continue k [] _ rfl rfl rfl]
  simp [run, after_loopbacks]

/-- DR-003 (amended, #60): loopbacks are bounded by an attempt cap and a time budget when they are
set, and both are off by default (DR-030). With the defaults, any number of rejected rounds runs;
a cap of 1 ends the run `attempts_exhausted`, and a time budget ends it
`time_budget_exhausted`. -/
@[dr_claim "DR-003.c7"]
theorem loopbacks_bounded_when_set :
    (∀ k, (run craft {} (({} : Obs) :: (List.replicate k failRound).flatten) {}).1 = .outOfOracle) ∧
    (run craft { cap := some 1 } (({} : Obs) :: (List.replicate 3 failRound).flatten) {}).1 =
      .attemptsExhausted ∧
    (run craft { budget := some 1 } (({} : Obs) :: (List.replicate 3 failRound).flatten) {}).1 =
      .timeBudgetExhausted :=
  ⟨fun k => (default_loopbacks_unbounded_before k).1, by decide +kernel, by decide +kernel⟩

end AutoSE.Pipeline.Runner
