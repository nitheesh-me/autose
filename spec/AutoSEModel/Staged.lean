/-
The staged pipeline (craft / forge): `StagedWorkflow.stream` in
`src/logic/workflows/staged.py`, at the level of its control flow.

The model is a transition system driven by an *oracle* list: each element is what the world
did while one stage ran (how long it took, whether a stop was requested during it, whether the
agent noticed that stop, and, for Validate, the verdict the runner derived).

What the code checks, and where, is modelled exactly:
* the time budget and the cancel flag are checked at the top of each stage (`_check_time`,
  `_check_cancelled`), the time budget again as soon as a stage returns (#4), and the cancel flag
  once more before the run is reported `completed` (after the last stage, or a passing Validate;
  #5). Inside a stage the budget is not checked: a stage runs to its end (`stageChecks`);
* inside a stage, a stop is honoured at once only if the agent loop notices it (`stop_reason ==
  "cancelled"`); the forced answer and the format repair are model calls that do not look at the
  cancel token (only a stop asked for before them is seen, and the call skipped), so the oracle
  may say "requested but not noticed", and the runner sees it at the next check;
* a failed verdict increments `loopbacks`, raises `attempts_exhausted` when `loopbacks ≥ cap`,
  re-routes an all-`Unverified` failure to Validate once (`rechecked`), else jumps to the target.
  What the re-routed pass is told (`_recheck`, #7) is `recheck` on `Verdict`, and `run` hands it
  to the next stage (DR-068.c6);
* each stage run is logged (`St.handed`) with the feedback it was given and, for Validate, the
  check scripts earlier passes kept and `_restore_checks` put back, and the ones it wrote, which
  `_keep_checks` keeps (DR-068.c4). Which scratch files are eligible (no link, a file, not an
  `earlier_` copy, under the size cap, readable) is the oracle's: `DR_051.keepChecks` is the full
  mirror, and `DR_051.keepChecks_eq_keepNames` relates the two. The feedback a verdict carries
  is the oracle's too, except after a pass that checked nothing, where `run` builds it; a plan
  reviewer's revision request (`Pipeline/Review.lean`) is not modelled here.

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
  /-- The code before #4, which checked the budget only at the top of a stage. Kept only for the
  "before" witness; `false` is the code as written. -/
  lateOnly : Bool := false
  /-- The code before #8, which stopped when the send-backs reached the cap (`>=`), so a cap of
  `n` counted Validate rounds. Kept only for the "before" witness; `false` is the code as
  written. -/
  roundsCap : Bool := false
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
  /-- The check scripts a Validate pass left that `_keep_checks` may keep, in name order. -/
  wrote : List String := []
  /-- The rest of the verdict: `Verdict.unmet`, `Verdict.reason`, and `Verdict.feedback` as the
  runner sends it back when the pass is not a first one that checked nothing. That last one is
  an oracle: for a re-check that also checked nothing it is `_with_unconfirmed`'s (#159), which
  the model does not decide. `recheck_told_its_reason` ties the first two to `deriveVerdict`. -/
  unmet : List String := []
  reason : List Word := []
  feedback : Feedback := .rejected
  deriving Repr

/-- One stage run as the runner set it up: the stage, the earlier checks restored for it
(Validate only), the feedback it was given, and the checks it wrote (Validate only). -/
structure Handed where
  stage : Stage
  checks : List String
  feedback : Option Feedback
  wrote : List String
  deriving DecidableEq, Repr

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
  /-- `earlier_checks`: the check scripts kept from earlier Validate passes, in the order kept. -/
  kept : List String := []
  /-- `feedback`: what the next stage is told; `none` is `""`. -/
  feedback : Option Feedback := none
  /-- Every stage run so far, as `Handed`. -/
  handed : List Handed := []
  deriving Repr

/-- `_MAX_KEPT_CHECKS`. -/
def maxKeptChecks : Nat := 40

/-- `_keep_checks` on eligible names: a new name is kept while fewer than `_MAX_KEPT_CHECKS` are;
a name already kept stays where it is (its text is replaced). -/
def keepNames (kept : List String) (wrote : List String) : List String :=
  wrote.foldl (fun acc n => if acc.contains n then acc
    else if acc.length ≥ maxKeptChecks then acc else acc ++ [n]) kept

/-- `_restore_checks`: the checks put back before a Validate pass, and whether any were. -/
@[py_mirror "logic.workflows.staged._restore_checks"]
def restoreChecks (kept : List String) : List String × Bool := (kept, !kept.isEmpty)

/-- `_Clock.exhausted`: `elapsed >= budget`. -/
def overBudget (b : Bounds) (elapsed : Nat) : Bool :=
  match b.budget with
  | some t => decide (elapsed ≥ t)
  | none => false

/-- `cap is not None and loopbacks > cap`: the rejection that would be send-back `cap + 1`
stops the run (#8). -/
def capReached (b : Bounds) (lb : Nat) : Bool :=
  match b.cap with
  | some c => if b.roundsCap then decide (lb ≥ c) else decide (lb > c)
  | none => false

def indexOf (stages : List Stage) (s : Stage) : Nat :=
  (stages.findIdx? (· == s)).getD 0

/-- The state once `stage` has run as `o` says: its time spent, a stop asked for during it, the
stage logged with the checks put back for it and the feedback it was given, the checks it wrote
kept, and the feedback used up. -/
def St.enter (s : St) (stage : Stage) (o : Obs) : St :=
  { s with elapsed := s.elapsed + o.duration,
           cancel := s.cancel || o.stopRequested,
           route := s.route ++ [stage],
           handed := s.handed ++ [⟨stage,
             if stage == .validate then (restoreChecks s.kept).1 else [], s.feedback,
             if stage == .validate then o.wrote else []⟩],
           kept := if stage == .validate then keepNames s.kept o.wrote else s.kept,
           feedback := none }

@[simp] theorem St.enter_index (s : St) (st : Stage) (o : Obs) : (s.enter st o).index = s.index := rfl
@[simp] theorem St.enter_loopbacks (s : St) (st : Stage) (o : Obs) :
    (s.enter st o).loopbacks = s.loopbacks := rfl
@[simp] theorem St.enter_rechecked (s : St) (st : Stage) (o : Obs) :
    (s.enter st o).rechecked = s.rechecked := rfl
@[simp] theorem St.enter_elapsed (s : St) (st : Stage) (o : Obs) :
    (s.enter st o).elapsed = s.elapsed + o.duration := rfl
@[simp] theorem St.enter_cancel (s : St) (st : Stage) (o : Obs) :
    (s.enter st o).cancel = (s.cancel || o.stopRequested) := rfl
@[simp] theorem St.enter_route (s : St) (st : Stage) (o : Obs) :
    (s.enter st o).route = s.route ++ [st] := rfl

/-- `StagedWorkflow.stream`'s main loop. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow.stream"
  "logic.workflows.staged.StagedWorkflow._run_stage"]
def run (stages : List Stage) (b : Bounds) : List Obs → St → Outcome × St
  | [], s => (.outOfOracle, s)
  | o :: os, s =>
    -- After the last stage: `_check_cancelled` before the run is reported completed.
    if s.index ≥ stages.length then (if s.cancel then .cancelled else .completed, s) else
    -- `_check_time`, `_check_cancelled`: between stages only.
    if overBudget b s.elapsed then (.timeBudgetExhausted, s) else
    if s.cancel then (.cancelled, s) else
    let stage := stages[s.index]!
    let s := s.enter stage o
    if o.stopRequested && o.agentNoticedStop then (.cancelled, s) else
    -- `_check_time` as soon as the stage returns (#4).
    if !b.lateOnly && overBudget b s.elapsed then (.timeBudgetExhausted, s) else
    if stage == .validate then
      -- DR-068: one pass ends the run, through the same check as after the last stage.
      if o.judged.passed then (if s.cancel then .cancelled else .completed, s) else
      let lb := s.loopbacks + 1
      let s := { s with loopbacks := lb }
      if capReached b lb then (.attemptsExhausted, s) else
      let (target, rc) :=
        if o.judged.uncheckedOnly && !s.rechecked then (Stage.validate, true)
        else (o.judged.target, false)
      -- `_recheck` for a first pass that checked nothing, else the verdict's own feedback.
      let fb := if o.judged.uncheckedOnly && !s.rechecked then Feedback.recheck o.unmet o.reason
        else o.feedback
      run stages b os { s with index := indexOf stages target, rechecked := rc, feedback := some fb }
    else
      run stages b os { s with index := s.index + 1 }

def craft : List Stage := [.plan, .execute, .validate]

/-! ### Proved claims -/

/-- A stop seen at a stage boundary always ends the run as `cancelled` (DR-030). -/
@[dr_claim "DR-030.c9"]
theorem cancel_at_boundary (st : List Stage) (b : Bounds) (o : Obs) (os : List Obs) (s : St)
    (hi : s.index < st.length) (ht : overBudget b s.elapsed = false) (hc : s.cancel = true) :
    (run st b (o :: os) s).1 = .cancelled := by
  simp [run, Nat.not_le.mpr hi, ht, hc]

/-- With a cap, the loopback counter never passes it by more than the rejection that stops the
run (DR-009). -/
theorem loopbacks_le_cap (st : List Stage) (b : Bounds) (c : Nat) (hb : b.cap = some c)
    (hr : b.roundsCap = false) (os : List Obs) (s : St) (hs : s.loopbacks ≤ c) :
    (run st b os s).2.loopbacks ≤ c + 1 := by
  induction os generalizing s with
  | nil => simp [run]; omega
  | cons o os ih =>
    simp only [run]
    split; · simp; omega
    split; · simp; omega
    split; · simp; omega
    split; · simp; omega
    split; · simp; omega
    split
    · split; · simp; omega
      split
      · simp; omega
      · rename_i h; apply ih; simp [capReached, hb, hr] at h ⊢; omega
    · apply ih; simpa using hs

/-! ### Refuted claims -/

/-- DR-009: "the runner does not present a task as completed/successful when either bound is
hit". Both bounds: from any state within the time budget and under the loopback cap, a run that
ends `completed` ends within the budget and under the cap, whatever the stages took and however
many times the work was sent back. The time half is what nitheesh-me/autose#4 (part 1) fixed:
the budget is checked as soon as a stage returns; the cap half held before (`capReached` ends a
failing pass that reaches it as `attempts_exhausted`). -/
@[dr_claim "DR-009.c4"]
theorem completed_within_bounds (st : List Stage) (b : Bounds) (hl : b.lateOnly = false) :
    ∀ (os : List Obs) (s : St), overBudget b s.elapsed = false → capReached b s.loopbacks = false →
      (run st b os s).1 = .completed →
        overBudget b (run st b os s).2.elapsed = false ∧
          capReached b (run st b os s).2.loopbacks = false := by
  intro os
  induction os with
  | nil => intro s _ _ h; simp [run] at h
  | cons o os ih =>
    intro s hs hc
    simp only [run]
    split
    · intro _; exact ⟨hs, hc⟩
    split; · simp
    split; · simp
    split; · simp
    split; · simp
    next h4 =>
    have hn : overBudget b (s.elapsed + o.duration) = false := by simpa [hl] using h4
    split
    · split
      · intro _; exact ⟨hn, hc⟩
      split; · simp
      next hcap => intro h; exact ih _ hn (by simpa using hcap) h
    · intro h; exact ih _ hn hc h

/-- The #4 witness, now: a 600 s budget whose Validate runs 3600 s and passes ends
`time_budget_exhausted` when Validate returns, not `completed`. -/
theorem over_budget_last_stage_exhausted :
    let r := run craft { budget := some 600 }
      [{ duration := 10 }, { duration := 10 },
       { duration := 3600, judged := ⟨true, .execute, false⟩ }] {}
    r.1 = .timeBudgetExhausted ∧ r.2.elapsed = 3620 := by decide +kernel

/-- Before the fix, this witness refuted DR-009.c4 (#4), on the code as it was (`lateOnly`): the
budget was checked only at stage boundaries, so the same run was reported `completed`. -/
theorem over_budget_completes :
    let r := run craft { budget := some 600, lateOnly := true }
      [{ duration := 10 }, { duration := 10 },
       { duration := 3600, judged := ⟨true, .execute, false⟩ }] {}
    r.1 = .completed ∧ r.2.elapsed = 3620 := by decide +kernel

/-- A stop the agent did not notice, during a last stage that also returns past the budget: the
budget is checked first when the stage returns, as it already was at the top of a stage, so the run
ends `time_budget_exhausted`. Before #4 the last stage had no budget check after it, and the stop
was seen by the check before `completed` instead (`cancelled`). -/
example :
    (run [.plan, .execute] { budget := some 5 }
      [{}, { duration := 10, stopRequested := true, agentNoticedStop := false }, {}] {}).1 =
      .timeBudgetExhausted := by decide +kernel

example :
    (run [.plan, .execute] { budget := some 5, lateOnly := true }
      [{}, { duration := 10, stopRequested := true, agentNoticedStop := false }, {}] {}).1 =
      .cancelled := by decide +kernel

/-- Before #4 part 2, this witness refuted DR-009.c3 and CODE.time-budget-in-stage: the budget was
not checked inside a stage, so a stage that overran ran to its end. In this oracle a stage's
`duration` is what it took; since part 2 that is bounded by `stage_end_bounded` below, and an
Execute of 3600 s against 600 s is an input the code produces only when one wait it cannot
interrupt takes that long. -/
theorem overrun_stopped_late :
    let r := run craft { budget := some 600 } [{ duration := 10 }, { duration := 3600 }, {}] {}
    r.1 = .timeBudgetExhausted ∧ r.2.elapsed = 3610 ∧ r.2.route = [.plan, .execute] := by
  decide +kernel

/-! ### DR-009 inside a stage (#4 part 2, Discussion #179)

A stage's agent loop, at the level of its stop points. The loop looks at the stage's stop
(`_StageStop`) before each round, between tool calls, and each time a streamed reply's next piece
arrives (`_stream_round`). Between two looks there is one wait it cannot interrupt: a request sent
without streaming, the wait for a streamed reply's next piece (a local runtime can think for
minutes before its first token), or a tool call or command (`run_command` and `process_output`
are bounded by their own timeouts, DR-030). A stage is the list of those waits, with how long
each takes; the stop reads as requested once the stage's budget is spent. -/

structure Step where
  dur : Nat
  deriving DecidableEq, Repr

/-- When a stage ends, starting with `t` seconds spent, given `left`, the seconds it may spend:
at the first look with the budget spent. -/
def stageGo (left : Nat) : Nat → List Step → Nat
  | t, [] => t
  | t, s :: rest => if t ≥ left then t else stageGo left (t + s.dur) rest

def stageEnd (left : Nat) (steps : List Step) : Nat := stageGo left 0 steps

theorem stageGo_bounded (left M : Nat) :
    ∀ (steps : List Step) (t : Nat), (∀ s ∈ steps, s.dur ≤ M) →
      t ≤ left + M → stageGo left t steps ≤ left + M := by
  intro steps
  induction steps with
  | nil => intro t _ ht; simpa [stageGo] using ht
  | cons s rest ih =>
    intro t hM ht
    simp only [stageGo]
    split
    · exact ht
    next hlt =>
    apply ih _ (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have := hM s List.mem_cons_self
    omega

/-- DR-009 as amended for #4: "so a stage overruns the budget by at most one such wait" (c7),
and "an iteration cap alone cannot stop a single stage from running for an hour" (CODE):
however many rounds a stage would run, it ends within its budget plus its longest single wait. -/
@[dr_claim "DR-009.c7" "CODE.time-budget-in-stage"]
theorem stage_end_bounded (left M : Nat) (steps : List Step)
    (hM : ∀ s ∈ steps, s.dur ≤ M) : stageEnd left steps ≤ left + M :=
  stageGo_bounded left M steps 0 hM (Nat.zero_le _)

/-- The hour-long stage: 3600 one-second rounds, or a reply streaming one piece a second for an
hour, against 600 s left: the stage ends at 600 s. -/
example : stageEnd 600 (List.replicate 3600 ⟨1⟩) = 600 := by decide +kernel

/-- One wait the loop cannot interrupt (a 900 s command, or a runtime thinking 900 s before its
first token) runs to its end. -/
example : stageEnd 600 [⟨900⟩] = 900 := by decide +kernel

/-- The stages of a request, run one after another against one budget `B` (`StagedWorkflow.stream`
over any route, loopbacks included): each starts only while the budget is left, at the top of the
stage (`_check_time`), and is given what is left. Waits outside a stage's agent loop (the plan
review, the pause between attempts) are not modelled. -/
def requestGo (B : Nat) : Nat → List (List Step) → Nat
  | t, [] => t
  | t, st :: rest => if t ≥ B then t else requestGo B (t + stageEnd (B - t) st) rest

/-- DR-009.c3: "An overall wall-clock time budget for the request", bounded in absolute terms (as
amended for #4): whatever stages run and however many rounds each would take, the request ends
within the budget plus one wait the loop cannot interrupt. -/
@[dr_claim "DR-009.c3"]
theorem request_bounded (B M : Nat) :
    ∀ (stages : List (List Step)) (t : Nat), (∀ st ∈ stages, ∀ s ∈ st, s.dur ≤ M) →
      t ≤ B + M → requestGo B t stages ≤ B + M := by
  intro stages
  induction stages with
  | nil => intro t _ ht; simpa [requestGo] using ht
  | cons st rest ih =>
    intro t hM ht
    simp only [requestGo]
    split
    · exact ht
    next hlt =>
    apply ih _ (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have := stage_end_bounded (B - t) M st (hM st List.mem_cons_self)
    omega

/-- Before part 2: every wait of every stage ran, so three hour-long stages against a 600 s
budget took 10800 s, while the request now ends at 600 s. -/
example : requestGo 600 0 (List.replicate 3 (List.replicate 3600 ⟨1⟩)) = 600 := by decide +kernel

inductive StopCause where
  | person
  | budget
  deriving DecidableEq, Repr

/-- `_StageStop`, the first time it reads as requested: whose stop it is, if any. It keeps that
answer afterwards (`_fired`). -/
@[py_mirror "logic.workflows.staged._StageStop.requested" "logic.workflows.staged._StageStop.cause"]
def stageStop (person expired : Bool) : Option StopCause :=
  if person then some .person else if expired then some .budget else none

/-- DR-009 as amended for #4: "If both have happened when the stage first sees its stop, the
person's stop wins." -/
@[dr_claim "DR-009.c9"]
theorem person_stop_wins (expired : Bool) :
    stageStop true expired = some .person ∧ stageStop false true = some .budget ∧
      stageStop false false = none := by
  simp [stageStop]

/-- DR-030: a run the person stopped is `cancelled`, never `completed`. Whatever the stages did
and whenever the stop was asked for, including during a call that does not look at the cancel
token, a run that ends `completed` had no stop requested. (Before #5 a stop during Validate's
forced answer or a format repair could end `completed`: the runner reported it without looking.) -/
@[dr_claim "DR-030.c10" "DR-030.c11" "DR-030.c16"]
theorem stopped_run_never_completes (st : List Stage) (b : Bounds) (os : List Obs) (s : St) :
    (run st b os s).1 = .completed → (run st b os s).2.cancel = false := by
  induction os generalizing s with
  | nil => simp [run]
  | cons o os ih =>
    simp only [run]
    split
    · split <;> simp_all
    split; · simp
    split; · simp
    split; · simp
    split; · simp
    split
    · split
      · split <;> simp_all
      split; · simp
      exact ih _
    · exact ih _

/-- The #5 scenario: a stop the agent did not notice during the last stage ends the run
`cancelled`. -/
example :
    (run craft {}
      [{}, {}, { stopRequested := true, agentNoticedStop := false,
                 judged := ⟨true, .execute, false⟩ }] {}).1 = .cancelled := by decide +kernel

/-- The same, with craft's stages since DR-083 (Execute last). -/
example :
    (run [.plan, .execute] {}
      [{}, { stopRequested := true, agentNoticedStop := false }, {}] {}).1 = .cancelled := by
  decide +kernel

/-- `SparkWorkflow._outcome`'s stop reason: `cancelled` whenever a stop was asked for (#5),
whatever the agent's own reason; otherwise `completed` for an agent result that is complete
(`answered`), else the agent's own reason. -/
@[py_mirror "logic.workflows.spark.SparkWorkflow._outcome"]
def sparkStopReason (agentReason : String) (cancel : Bool) : String :=
  if cancel then "cancelled" else if agentReason == "answered" then "completed" else agentReason

/-- DR-030 for `spark`: a run the person stopped is never reported as completed. -/
@[dr_claim "DR-030.c16"]
theorem spark_stopped_never_completes (agentReason : String) :
    sparkStopReason agentReason true ≠ "completed" := by
  simp [sparkStopReason]

/-- DR-030.c10 for `spark`: a stop asked for during the run makes it `cancelled`, whatever the
agent's own reason (a stall, an empty answer, a round cap). -/
@[dr_claim "DR-030.c10"]
theorem spark_stopped_is_cancelled (agentReason : String) :
    sparkStopReason agentReason true = "cancelled" := by
  simp [sparkStopReason]

/-- The #8 witness before the fix, untagged: the runner stopped when the send-backs reached the
cap, so with `max_validation_iterations: 1` work was sent back zero times. -/
theorem cap_one_allowed_no_loopback_before :
    let r := run craft { cap := some 1, roundsCap := true } [{}, {}, {}] {}
    r.1 = .attemptsExhausted ∧ r.2.route = [.plan, .execute, .validate] := by decide +kernel

/-- DR-009: the cap is "how many times the verifying stage may send work back before the runner
stops the workflow itself, independent of what the verifying stage's own verdict says". The
`n`-th rejection is sent back exactly when `n` is within the cap, whatever the cap; and on craft
with a Validate that rejects every round, caps of 1, 2 and 3 send work back that many times and
then end the run `attempts_exhausted`. -/
@[dr_claim "DR-009.c2"]
theorem cap_counts_send_backs :
    (∀ c n, capReached { cap := some c } n = false ↔ n ≤ c) ∧
    (∀ n ∈ [1, 2, 3],
      let r := run craft { cap := some n } (List.replicate 12 {}) {}
      r.1 = .attemptsExhausted ∧ (r.2.route.filter (· == .validate)).length = n + 1) := by
  refine ⟨fun c n => by simp [capReached], by decide +kernel⟩

/-! ### DR-068: a pass that checked nothing is run again once, and told what it said (#7) -/

/-- `_recheck`: the verdict of a pass that left its unmet requirements unchecked, sent to
Validate again. The new pass is told the IDs to check and, after an explicit `FAIL`, the reason
that pass gave (#7). -/
@[py_mirror "logic.workflows.staged._recheck"]
def recheck (v : Verdict) : Verdict :=
  { v with target := .validate, feedback := .recheck v.unmet v.reason }

/-- DR-068.c2: under the cap and the time budget (before and after the pass, #4), with no stop
asked for, a failing pass sends
work back (the run goes on), and a pass that
checked nothing is run again once: it goes to Validate unless the pass before it was already such
a re-run, and then to the stage its verdict names. -/
@[dr_claim "DR-068.c2"]
theorem failing_pass_sent_back (st : List Stage) (b : Bounds) (o : Obs) (os : List Obs) (s : St)
    (hi : s.index < st.length) (hv : st[s.index]! = .validate)
    (hb : overBudget b s.elapsed = false) (hc : s.cancel = false)
    (hb' : overBudget b (s.elapsed + o.duration) = false)
    (hs : o.stopRequested = false) (hp : o.judged.passed = false)
    (hcap : capReached b (s.loopbacks + 1) = false) :
    run st b (o :: os) s =
      run st b os
        { s.enter .validate o with
                 loopbacks := s.loopbacks + 1,
                 index := indexOf st
                   (if o.judged.uncheckedOnly && !s.rechecked then .validate else o.judged.target),
                 rechecked := o.judged.uncheckedOnly && !s.rechecked,
                 feedback := some (if o.judged.uncheckedOnly && !s.rechecked
                   then .recheck o.unmet o.reason else o.feedback) } := by
  have hi' : ¬ st.length ≤ s.index := Nat.not_le.mpr hi
  simp only [run, hi', hb, hb', hc, hs, hv, hp, hcap, ↓reduceIte, Bool.false_or, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, beq_self_eq_true]
  cases hu : o.judged.uncheckedOnly <;> cases hr : s.rechecked <;> simp [hb', hcap, hu, hr] <;> rfl

/-- DR-068.c5: whether a pass checked nothing depends on the ledger alone: at least one
requirement is unmet, and every unmet requirement is `Unverified`. The verdict line, `FAIL` with a reason included,
does not change it. -/
@[dr_claim "DR-068.c5"]
theorem checked_nothing_from_ledger (line : Option (Bool × List Word)) (rs : List Req)
    (av : List Stage) :
    (deriveVerdict line rs av).uncheckedOnly =
      (!(unverifiedIds rs).isEmpty &&
        (rs.filter (·.status != .verified)).all (·.status == .unverified)) := by
  simp only [deriveVerdict]
  cases hu : unverifiedIds rs with
  | cons _ _ => simp
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    rcases (readVerdictLine line) with ⟨c, t, w⟩
    rcases c with _ | _ | _ <;> simp

/-- Part of DR-068.c6, so untagged (`recheck_told_its_reason` carries the tag): for a
`VERDICT: FAIL` line and a ledger with something unmet, `_recheck` sends the verdict to Validate
with feedback naming the unmet IDs and the reason (the words after the stage slot);
`recheck_told_its_reason` shows `run` hands that feedback to the pass run next. -/
theorem recheck_told_reason (ws : List Word) (rs : List Req) (av : List Stage)
    (h : unverifiedIds rs ≠ []) :
    (recheck (deriveVerdict (some (false, ws)) rs av)).target = .validate ∧
    (recheck (deriveVerdict (some (false, ws)) rs av)).feedback =
      .recheck (unverifiedIds rs) (readVerdictLine (some (false, ws))).2.2 := by
  simp only [recheck, deriveVerdict]
  cases hu : unverifiedIds rs with
  | nil => exact absurd hu h
  | cons _ _ =>
    rcases hr : readVerdictLine (some (false, ws)) with ⟨c, t, w⟩
    have hc : c = some false := by
      cases ws with
      | nil => simp [readVerdictLine] at hr; exact hr.1.symm
      | cons w' ws' =>
        simp only [readVerdictLine] at hr
        split at hr <;> (simp at hr; exact hr.1.symm)
    subst hc
    simp

/-- The issue's scenario: `R1 [Verified]`, `R2 [Unverified]`, and
`VERDICT: FAIL execute — returns None on empty input`. The re-run pass is told to check R2 and
what the first pass said. -/
theorem issue_7_reason_kept :
    let v := deriveVerdict (some (false, ["execute", "returns", "None", "on", "empty", "input"]))
      [⟨"R1", "parses", .verified⟩, ⟨"R2", "handles empty input", .unverified⟩]
      [.plan, .execute]
    v.uncheckedOnly = true ∧
    recheck v = { v with target := .validate,
                         feedback := .recheck ["R2"] ["returns", "None", "on", "empty", "input"] } := by
  decide +kernel

/-- Before the fix, this witness refuted DR-068.c2 (#7): an explicit `FAIL execute` naming a
defect, with the remaining items `Unverified`, is run through Validate again instead of going to
Execute, and the extra round counts against the cap. The route is unchanged: DR-068 now says
that such a pass checked nothing (c5), since the line cannot tell a defect it found from a note
that it did not check. What changed is what the new pass is told: before, only the IDs, so the
defect was lost; now the reason as well (`recheck_told_reason`). -/
theorem explicit_fail_rerouted_to_validate :
    let r := run craft {}
      [{}, {}, { judged := ⟨false, .execute, true⟩ }, { judged := ⟨true, .execute, false⟩ }] {}
    r.1 = .completed ∧ r.2.route = [.plan, .execute, .validate, .validate] := by decide +kernel

/-- "Once": a second pass in a row that checked nothing goes to the stage its verdict names. -/
theorem recheck_only_once :
    (run craft {}
      [{}, {}, { judged := ⟨false, .execute, true⟩ }, { judged := ⟨false, .execute, true⟩ },
       {}, { judged := ⟨true, .execute, false⟩ }] {}).2.route =
      [.plan, .execute, .validate, .validate, .execute, .validate] := by decide +kernel

/-! ### DR-068: earlier checks are run again, and the re-run pass is told the reason -/

/-- Read a log of stage runs from `k` kept checks: each Validate run must have been handed what
the passes before it kept, and keeps what it wrote. The checks kept at the end, or `none` when
a Validate run was handed anything else. -/
def walkKept : List Handed → List String → Option (List String)
  | [], k => some k
  | h :: hs, k =>
    if h.stage == .validate then
      if h.checks == k then walkKept hs (keepNames k h.wrote) else none
    else walkKept hs k

theorem walkKept_append : ∀ (l : List Handed) (h : Handed) (k k' : List String),
    walkKept l k = some k' →
    walkKept (l ++ [h]) k =
      if h.stage == .validate then (if h.checks == k' then some (keepNames k' h.wrote) else none)
      else some k'
  | [], h, k, k', hw => by
    simp only [walkKept, Option.some.injEq] at hw; subst hw
    simp only [List.nil_append, walkKept]
  | x :: xs, h, k, k', hw => by
    simp only [List.cons_append, walkKept] at hw ⊢
    split at hw
    · split at hw
      · rename_i h1 h2; simp only [h1, h2, ↓reduceIte]; exact walkKept_append xs h _ _ hw
      · cases hw
    · rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact walkKept_append xs h _ _ hw

/-- Entering a stage keeps the log readable: the Validate run is handed the checks kept so far. -/
theorem walkKept_enter (s : St) (stage : Stage) (o : Obs)
    (h : walkKept s.handed [] = some s.kept) :
    walkKept (s.enter stage o).handed [] = some (s.enter stage o).kept := by
  simp only [St.enter]
  rw [walkKept_append _ _ _ _ h]
  cases stage <;> simp [restoreChecks]

/-- Every state `run` reaches has a readable log, if the one it starts from has. -/
theorem run_walkKept (st : List Stage) (b : Bounds) :
    ∀ (os : List Obs) (s : St), walkKept s.handed [] = some s.kept →
      walkKept (run st b os s).2.handed [] = some (run st b os s).2.kept
  | [], s, h => by simpa [run] using h
  | o :: os, s, h => by
    have he := walkKept_enter s (st[s.index]!) o h
    simp only [run]
    split; · exact h
    split; · exact h
    split; · exact h
    split; · exact he
    split; · exact he
    split
    · split; · exact he
      split; · exact he
      exact run_walkKept st b os _ he
    · exact run_walkKept st b os _ he

/-- DR-068.c4: from the start of a run, every Validate pass is handed (`_restore_checks`) exactly
the check scripts the passes before it kept (`_keep_checks`), so a pass after a loopback runs
again what the earlier ones wrote; and keeping never drops a check already kept, and keeps every
new one while fewer than `_MAX_KEPT_CHECKS` are. -/
@[dr_claim "DR-068.c4"]
theorem earlier_checks_handed_on (st : List Stage) (b : Bounds) (os : List Obs) :
    (walkKept (run st b os {}).2.handed []).isSome ∧
      ∀ (k w : List String) (n : String),
        (n ∈ k → n ∈ keepNames k w) ∧
        (n ∈ w → (k ++ w).length ≤ maxKeptChecks → n ∈ keepNames k w) := by
  refine ⟨by rw [run_walkKept st b os {} rfl]; rfl, fun k w n => ⟨?_, ?_⟩⟩
  · intro hn
    unfold keepNames
    induction w generalizing k with
    | nil => simpa using hn
    | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      split; · exact hn
      split; · exact hn
      exact List.mem_append_left _ hn
  · intro hn hl
    unfold keepNames
    induction w generalizing k with
    | nil => cases hn
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have keep_mem : ∀ (k' : List String) (ys : List String) (m : String), m ∈ k' →
          m ∈ ys.foldl (fun acc n => if acc.contains n then acc
            else if acc.length ≥ maxKeptChecks then acc else acc ++ [n]) k' := by
        intro k' ys m hm
        induction ys generalizing k' with
        | nil => simpa using hm
        | cons y ys ihy =>
          simp only [List.foldl_cons]; apply ihy
          split; · exact hm
          split; · exact hm
          exact List.mem_append_left _ hm
      rcases List.mem_cons.mp hn with rfl | hn'
      · apply keep_mem
        split
        · rename_i hc; simpa using hc
        split
        · rename_i hge; simp at hl; omega
        · simp
      · apply ih
        · exact hn'
        · split
          · simp at hl ⊢; omega
          split
          · simp at hl ⊢; omega
          · simp at hl ⊢; omega

/-- Every state `run` reaches logged the stages of the state it started from first. -/
theorem run_handed_prefix (st : List Stage) (b : Bounds) :
    ∀ (os : List Obs) (s : St), ∃ r, (run st b os s).2.handed = s.handed ++ r
  | [], s => ⟨[], by simp [run]⟩
  | o :: os, s => by
    have he : ∃ r, (s.enter (st[s.index]!) o).handed = s.handed ++ r := ⟨_, rfl⟩
    have hrec : ∀ s', s'.handed = (s.enter (st[s.index]!) o).handed →
        ∃ r, (run st b os s').2.handed = s.handed ++ r := by
      intro s' hs'
      obtain ⟨r, hr⟩ := run_handed_prefix st b os s'
      obtain ⟨r', hr'⟩ := he
      exact ⟨r' ++ r, by rw [hr, hs', hr', List.append_assoc]⟩
    simp only [run]
    split; · exact ⟨[], by simp⟩
    split; · exact ⟨[], by simp⟩
    split; · exact ⟨[], by simp⟩
    split; · exact he
    split; · exact he
    split
    · split; · exact he
      split; · exact he
      exact hrec _ rfl
    · exact hrec _ rfl

/-- A stage that is entered (in range, within the budget, no stop seen) is logged first. -/
theorem run_step_handed (st : List Stage) (b : Bounds) (o : Obs) (os : List Obs) (s : St)
    (hi : s.index < st.length) (hb : overBudget b s.elapsed = false) (hc : s.cancel = false) :
    ∃ r, (run st b (o :: os) s).2.handed = (s.enter (st[s.index]!) o).handed ++ r := by
  have hi' : ¬ st.length ≤ s.index := Nat.not_le.mpr hi
  have hrec : ∀ s', s'.handed = (s.enter (st[s.index]!) o).handed →
      ∃ r, (run st b os s').2.handed = (s.enter (st[s.index]!) o).handed ++ r := by
    intro s' hs'
    obtain ⟨r, hr⟩ := run_handed_prefix st b os s'
    exact ⟨r, by rw [hr, hs']⟩
  simp only [run, hi', hb, hc, ↓reduceIte, Bool.false_eq_true]
  split; · exact ⟨[], by simp⟩
  split; · exact ⟨[], by simp⟩
  split
  · split; · exact ⟨[], by simp⟩
    split; · exact ⟨[], by simp⟩
    exact hrec _ rfl
  · exact hrec _ rfl

/-- DR-068.c6: after a first pass that checked nothing (under the cap and the time budget, no
stop asked for), the pass run next is Validate, handed `_recheck`'s feedback: the requirements
it has to check and the reason the pass gave. With `recheck_told_reason`, for a `VERDICT: FAIL`
line those are the unmet IDs and the words after the stage. -/
theorem recheck_handed_reason (st : List Stage) (b : Bounds) (o o' : Obs) (os : List Obs)
    (s : St) (hi : s.index < st.length) (hv : st[s.index]! = .validate)
    (hb : overBudget b s.elapsed = false) (hc : s.cancel = false)
    (hb' : overBudget b (s.elapsed + o.duration) = false)
    (hs : o.stopRequested = false) (hp : o.judged.passed = false)
    (hcap : capReached b (s.loopbacks + 1) = false)
    (hu : o.judged.uncheckedOnly = true) (hr : s.rechecked = false)
    (hvi : indexOf st .validate < st.length) (hvv : st[indexOf st .validate]! = .validate) :
    ∃ rest, (run st b (o :: o' :: os) s).2.handed =
      s.handed ++ [⟨.validate, s.kept, s.feedback, o.wrote⟩,
        ⟨.validate, keepNames s.kept o.wrote, some (.recheck o.unmet o.reason), o'.wrote⟩] ++
        rest := by
  rw [failing_pass_sent_back st b o (o' :: os) s hi hv hb hc hb' hs hp hcap]
  simp only [hu, hr, Bool.not_false, Bool.and_self, ↓reduceIte]
  obtain ⟨r, hr'⟩ := run_step_handed st b o' os
    { index := indexOf st .validate, loopbacks := s.loopbacks + 1, rechecked := true,
      elapsed := (s.enter .validate o).elapsed, cancel := (s.enter .validate o).cancel,
      route := (s.enter .validate o).route, kept := (s.enter .validate o).kept,
      feedback := some (.recheck o.unmet o.reason), handed := (s.enter .validate o).handed }
    hvi (by simpa using hb') (by simp [hc, hs])
  exact ⟨r, by rw [hr']; simp [St.enter, hvv, restoreChecks]⟩

/-- **DR-068.c6.** A first pass that wrote `VERDICT: FAIL` with something unmet, all of it
`Unverified`, checked nothing; when the pass's verdict is `deriveVerdict` of its line and ledger
(`o` carries its unmet IDs and reason), the pass run next is Validate, handed `_recheck`'s
feedback: the requirements left unmet and the words the pass gave after the stage. -/
@[dr_claim "DR-068.c6"]
theorem recheck_told_its_reason (st : List Stage) (b : Bounds) (o o' : Obs) (os : List Obs)
    (s : St) (ws : List Word) (rs : List Req) (av : List Stage)
    (hi : s.index < st.length) (hv : st[s.index]! = .validate)
    (hb : overBudget b s.elapsed = false) (hc : s.cancel = false)
    (hb' : overBudget b (s.elapsed + o.duration) = false)
    (hs : o.stopRequested = false) (hp : o.judged.passed = false)
    (hcap : capReached b (s.loopbacks + 1) = false)
    (hu : o.judged.uncheckedOnly = true) (hr : s.rechecked = false)
    (hvi : indexOf st .validate < st.length) (hvv : st[indexOf st .validate]! = .validate)
    (hne : unverifiedIds rs ≠ [])
    (hunmet : o.unmet = (deriveVerdict (some (false, ws)) rs av).unmet)
    (hreason : o.reason = (deriveVerdict (some (false, ws)) rs av).reason) :
    ∃ rest, (run st b (o :: o' :: os) s).2.handed =
      s.handed ++ [⟨.validate, s.kept, s.feedback, o.wrote⟩,
        ⟨.validate, keepNames s.kept o.wrote,
          some (.recheck (unverifiedIds rs) (readVerdictLine (some (false, ws))).2.2), o'.wrote⟩] ++
        rest := by
  obtain ⟨rest, h⟩ := recheck_handed_reason st b o o' os s hi hv hb hc hb' hs hp hcap hu hr hvi hvv
  have ht := (recheck_told_reason ws rs av hne).2
  simp only [recheck] at ht
  refine ⟨rest, ?_⟩
  rw [h, hunmet, hreason, ht]

end AutoSE.Staged
