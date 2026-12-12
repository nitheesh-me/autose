/-
The dashboard's approval claims (DR-044, DR-048, DR-050, DR-053, DR-057) on the bridge model.
Safety properties are proved for every state; the "answers what is waiting" properties are
proved for every state where the statement is a map over the desk (`set_yolo`), and on
concrete desks otherwise.
-/
import AutoSEModel.Approval.Bridge
import AutoSEModel.Approval.GateClaims
import AutoSEModel.Approval.Rules

namespace AutoSE.Approval.Bridge

open AutoSE.Approval
open AutoSE.Approval.Gate (Decision denialResult)

theorem mem_answerIf (p : Pending → Bool) (d : Decision) (ps : List Pending) (q : Pending)
    (hq : q ∈ ps) (hp : p q = true) : { q with decision := some d } ∈ answerIf p d ps := by
  simp only [answerIf, List.mem_map]
  exact ⟨q, hq, by simp [hp]⟩

/-! ## DR-053: YOLO mode -/

/-- **DR-053.c1.** On, every call and plan review in an attended session that is not stopping
is answered yes at once, and what is already waiting is answered when it turns on. -/
@[dr_claim "DR-053.c1"]
theorem yolo_answers_everything (url : Url) (b : Bridge) :
    (∀ live r, b.yolo = true → live.unattended = false → live.stopped = false →
      askDecide url b live r = some (Decision.allow yoloReason)) ∧
    (∀ live, b.yolo = true → live.unattended = false → reviewDecide b live = some true) ∧
    (∀ l ∈ b.lives, l.unattended = false → ∀ q ∈ l.pending, q.decision = none →
      ∃ l' ∈ (setYolo b true).lives, l'.id = l.id ∧
        { q with decision := some (Decision.allow yoloReason) } ∈ l'.pending) ∧
    (∀ l ∈ b.lives, l.unattended = false → ∀ p, l.plan = some p → p.decision = none →
      ∃ l' ∈ (setYolo b true).lives, l'.id = l.id ∧ l'.plan = some ⟨some true⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro live r hy hu hs; simp [askDecide, hy, hu, hs]
  · intro live hy hu; simp [reviewDecide, hy, hu]
  · intro l hl hu q hq hd
    refine ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, by simp [hu], ?_⟩
    simp only [hu, Bool.false_eq_true, if_false]
    exact mem_answerIf _ _ _ q hq (by simp [hd])
  · intro l hl hu p hp hd
    refine ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, by simp [hu], ?_⟩
    simp [hu, hp, hd]

/-- **DR-053.c2.** Off, everything asks again: a call no rule covers is parked for the
person. Standing allowances, the session's and the workspace's, are untouched either way. -/
@[dr_claim "DR-053.c2"]
theorem yolo_leaves_allowances (url : Url) (b : Bridge) (e : Bool) :
    (setYolo b e).ws = b.ws ∧
    (setYolo b e).lives.map (·.allowances) = b.lives.map (·.allowances) ∧
    (∀ live r, live.stopped = false → live.unattended = false →
      standingFor url r (rulesFor b live) = none → askDecide url (setYolo b false) live r = none) := by
  refine ⟨?_, ?_, ?_⟩
  · cases e <;> simp [setYolo]
  · cases e <;> simp [setYolo, List.map_map]
    intro l _; by_cases h : l.unattended <;> simp [h]
  · intro live r hs hu hn
    have hr : rulesFor (setYolo b false) live = rulesFor b live := by simp [rulesFor, setYolo]
    unfold askDecide
    rw [hr, hn]
    simp [hs, hu, setYolo]

/-- **DR-053.c4.** Never saved: every dashboard starts with it off, whatever it is given. -/
@[dr_claim "DR-053.c4"]
theorem yolo_starts_off (lives : List Live) (ws : List Allow) : (init lives ws).yolo = false := rfl

/-- **DR-053.c5.** Scheduled and watched runs are not covered: their calls are decided as if
the switch did not exist, and turning it on leaves their waiting calls and plans alone. -/
@[dr_claim "DR-053.c5"]
theorem yolo_skips_unattended (url : Url) (b : Bridge) (live : Live) (r : Req)
    (hu : live.unattended = true) :
    askDecide url { b with yolo := true } live r = askDecide url { b with yolo := false } live r ∧
    reviewDecide { b with yolo := true } live = none ∧
    (∀ e, ∀ l ∈ b.lives, l.unattended = true → l ∈ (setYolo b e).lives) := by
  refine ⟨by simp [askDecide, hu, rulesFor], by simp [reviewDecide, hu], ?_⟩
  intro e l hl hlu
  cases e
  · simpa [setYolo] using hl
  · simp only [setYolo, Bool.not_true, Bool.false_eq_true, if_false, List.mem_map]
    exact ⟨l, hl, by simp [hlu]⟩

/-- **DR-053.c6.** A YOLO yes is still a gate answer: the executor records the request and
the answer, with the YOLO reason, before the handler runs. -/
@[dr_claim "DR-053.c6"]
theorem yolo_recorded (url : Url) (b : Bridge) (live : Live) (r : Req)
    (tools : List String) (policy : Gate.Policy) (call : Gate.Call)
    (hy : b.yolo = true) (hu : live.unattended = false) (hs : live.stopped = false)
    (hg : policy.requires call.name = true) (ht : call.name ∈ tools)
    (hp : call.parseError = false)
    -- the gate is this bridge's `_ask` for that call
    (gate : Gate.Gate) (hgate : ∀ rq, gate rq = .decides ((askDecide url b live r).getD default)) :
    askDecide url b live r = some (Decision.allow yoloReason) ∧
    ∃ rest, (Gate.execute tools policy (some gate) call).2 =
      .approvalRequested call.name (Gate.filtered call.args) ::
      .approvalResolved call.name true yoloReason :: rest := by
  have ha : askDecide url b live r = some (Decision.allow yoloReason) := by
    simp [askDecide, hy, hu, hs]
  refine ⟨ha, ?_⟩
  obtain ⟨rest, h⟩ := Gate.request_and_answer_recorded tools policy (some gate) call hg ht hp
  refine ⟨rest, ?_⟩
  rw [h]
  simp [Gate.decisionOf, hgate, ha, Decision.allow]

/-! ## DR-044: a refusal's reason, and a stop -/

/-- **DR-044.c1.** A refusal answered with a reason carries it, stripped, as the decision's
reason, and `denial_result` hands it to the model. -/
@[dr_claim "DR-044.c1"]
theorem refusal_reason_reaches_model (url : Url) (b : Bridge) (pid : Nat) (reason scope : String)
    (holder : Live) (hh : holderOf b pid = some holder) (hs : scope = "once" ∨ scope = "session")
    (hr : stripS reason ≠ "")
    (hp : ((holder.pending.find? (·.id == pid)).bind (·.decision)).isSome = false) :
    resolveApproval url b pid false reason scope =
      .ok (updLive b holder.id (fun l => { l with
        pending := answerIf (·.id == pid) (Decision.deny (stripS reason)) l.pending })) ∧
    ∀ tool shown, strip (stripS reason).toList ≠ [] →
      (strip (stripS reason).toList).IsInfix (denialResult tool shown (Decision.deny (stripS reason))) := by
  refine ⟨?_, fun tool shown h =>
    Gate.denial_carries_reason tool shown (Decision.deny (stripS reason)) (by simpa [Decision.deny] using h)⟩
  have hsc : (scope != "once" && scope != "session") = false := by
    rcases hs with rfl | rfl <;> decide
  unfold resolveApproval
  rw [hsc]
  simp only [Bool.false_eq_true, if_false, hh, Bool.false_and, hp]
  simp only [hr, if_false]

/-- `_ask` on a run the person asked to stop refuses at once. -/
theorem stopped_refuses (url : Url) (b : Bridge) (live : Live) (r : Req)
    (h : live.stopped = true) : askDecide url b live r = some (Decision.deny stopReason) := by
  simp [askDecide, h]

/-- The stop race, before GHSA-v5qj-6p4g-8jr9. A call is parked (the waiter thread has not yet
woken), the person stops the run, which refuses the call; an "Allow" for the same card that
arrived before the waiter popped it overwrote that refusal, and the stopped run executed it. -/
def stopRaceBefore : Bool :=
  let req : Req := ⟨"run_command", some "rm -rf build", none, none⟩
  let b0 : Bridge := { lives := [{ id := 1 }] }
  let b1 := park b0 1 7 req
  match interrupt b1 1 with
  | .error _ => false
  | .ok b2 =>
    (wakeBefore b2 1 7).1.approved == false &&
    match resolveApprovalBefore noUrl b2 7 true "" "once" with
    | .error _ => false
    | .ok b3 =>
      ((findLive b3 1).map (·.stopped) == some true) && (wakeBefore b3 1 7).1.approved

/-- What the advisory found: `resolve_approval` wrote `pending.decision` without checking that a
stop already answered it. -/
theorem stop_then_allow_runs_before : stopRaceBefore = true := by decide +kernel

/-- **DR-044.c9.** In the dashboard, a call waiting in a run the person stopped is refused: the
waiter never reads a yes in a stopped run, whatever was written on the card, and a late Allow
is itself refused. -/
@[dr_claim "DR-044.c9" "DR-044.c6"]
theorem stop_refuses_late_allow (url : Url) (b : Bridge) (lid pid : Nat) (reason scope : String)
    (h : (findLive b lid).map (·.stopped) = some true) :
    (wake b lid pid).1.approved = false ∧
    (∀ holder, holderOf b pid = some holder → holder.stopped = true →
      ∃ e, resolveApproval url b pid true reason scope = .error e) := by
  refine ⟨?_, ?_⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, hs⟩ := h
    simp only [wake, hl, hs, Option.map_some, Option.getD_some]
    split <;> simp_all [Decision.deny]
  · intro holder hh hs
    unfold resolveApproval
    split
    · exact ⟨_, rfl⟩
    · simp only [hh]
      split
      · exact ⟨_, rfl⟩
      · simp [hs]

/-- The advisory's race, now: the stop refuses the call, the late Allow is refused, and the
waiter reads no. -/
example :
    let req : Req := ⟨"run_command", some "rm -rf build", none, none⟩
    let b1 := park { lives := [{ id := 1 }] } 1 7 req
    (match interrupt b1 1 with
     | .error _ => false
     | .ok b2 => (wake b2 1 7).1.approved == false &&
        (match resolveApproval noUrl b2 7 true "" "once" with
         | .error _ => true | .ok _ => false)) = true := by decide +kernel

/-! ## DR-048 / DR-050: answering what is waiting, and revoking -/

def req (c : String) : Req := ⟨"run_command", some c, none, none⟩

/-- A desk with one session and three waiting calls: two are the same command (they differ only
in spaces), the third is that command with its output shaped. -/
def desk : Bridge :=
  { lives := [{ id := 1, pending := [⟨7, req "pytest -q", none⟩, ⟨8, req "pytest   -q", none⟩,
      ⟨9, req "pytest -q 2>&1 | tail -3", none⟩] }] }

def decisionOf (b : Bridge) (lid pid : Nat) : Option Bool :=
  ((findLive b lid).bind (fun l => l.pending.find? (·.id == pid))).bind (·.decision.map (·.approved))

/-- **DR-048.c8.** Allowing for the session answers the other waiting calls the new
allowance covers, and only those. -/
@[dr_claim "DR-048.c8"]
theorem allowing_answers_waiting :
    (match resolveApproval noUrl desk 7 true "" "session" with
     | .ok b => decisionOf b 1 7 == some true && decisionOf b 1 8 == some true &&
        decisionOf b 1 9 == none &&
        (findLive b 1).map (·.allowances) == some [⟨"run_command", "pytest -q"⟩]
     | .error _ => false) = true := by decide +kernel

/-- **DR-050.c5.** Adding a rule by hand answers every waiting call it covers. -/
@[dr_claim "DR-050.c5"]
theorem adding_rule_answers_waiting :
    (match addAllowance noUrl desk 1 "run_command" "pytest -q" "session" with
     | .ok b => decisionOf b 1 7 == some true && decisionOf b 1 8 == some true &&
        decisionOf b 1 9 == none
     | .error _ => false) = true := by decide +kernel

/-- Adding a session rule by hand answers every call waiting in that session that the rules
then cover, whatever the desk: each such call is in the session's list again, allowed. -/
theorem adding_answers_waiting_general (url : Url) (b b' : Bridge) (lid : Nat) (pattern : String)
    (h : addAllowance url b lid "run_command" pattern "session" = .ok b') :
    ∃ rule, allowanceForRule url "run_command" pattern = .ok rule ∧
      let b1 := keep (updLive b lid (fun l => { l with allowances := putA l.allowances rule })) lid
      ∀ l1, findLive b1 lid = some l1 → ∀ q ∈ l1.pending, q.decision = none →
        (standingFor url q.req (rulesFor b1 l1)).isSome = true →
        ∃ l' ∈ b'.lives, l'.id = lid ∧
          { q with decision := some (Decision.allow "standing") } ∈ l'.pending := by
  unfold addAllowance at h
  have hs : requireScope "session" = true := by decide
  simp only [hs, Bool.not_true, Bool.false_eq_true, if_false] at h
  cases hr : allowanceForRule url "run_command" pattern with
  | error e => rw [hr] at h; cases h
  | ok rule =>
    rw [hr] at h
    refine ⟨rule, rfl, ?_⟩
    intro b1 l1 hl1 q hq hd hc
    simp only [b1] at hl1 hc
    simp only [show ("session" == "workspace") = false from rfl, Bool.false_eq_true, if_false] at h
    split at h
    · cases h
    · next l0 hfl0 =>
      split at h
      · cases h
      · simp only [hl1, Except.ok.injEq] at h
        subst h
        have hmem : l1 ∈ (keep (updLive b lid (fun l => { l with allowances := putA l.allowances rule })) lid).lives := by
          unfold findLive at hl1; exact List.mem_of_find?_eq_some hl1
        have hid : l1.id = lid := by
          unfold findLive at hl1
          have := List.find?_some hl1; simpa using this
        refine ⟨_, List.mem_map.mpr ⟨l1, hmem, rfl⟩, by simp [hid], ?_⟩
        simp only [hid, beq_self_eq_true, if_true]
        exact mem_answerIf _ _ _ q hq (by simp [hd, hc])

/-- **DR-048.c10.** Every allowed call is still an approval event (any gate answer is recorded),
and revoking a session allowance takes it back: the key is gone and the call asks again. -/
@[dr_claim "DR-048.c10"]
theorem allowed_recorded_and_revocable (b : Bridge) (lid : Nat) (key : String) (b' : Bridge)
    (h : revokeAllowance b lid key "session" = .ok b') :
    (∀ l ∈ b'.lives, l.id = lid → l.allowances.any (·.key == key) = false) ∧
    (∀ tools policy gate (call : Gate.Call), policy.requires call.name = true →
      call.name ∈ tools → call.parseError = false →
      ∃ rest, (Gate.execute tools policy gate call).2 =
        .approvalRequested call.name (Gate.filtered call.args) ::
        .approvalResolved call.name (Gate.decisionOf gate ⟨call.name, Gate.filtered call.args⟩).approved
          (Gate.decisionOf gate ⟨call.name, Gate.filtered call.args⟩).reason :: rest) := by
  refine ⟨?_, fun tools policy gate call hg ht hp =>
    Gate.request_and_answer_recorded tools policy gate call hg ht hp⟩
  simp only [revokeAllowance, requireScope] at h
  simp at h
  split at h
  · cases h
  · next l hl =>
    split at h
    · cases h
    · cases h
      intro l' hl' hid
      have hk : ∀ bb : Bridge, (keep bb lid).lives = bb.lives := by
        intro bb; unfold keep; split <;> rfl
      rw [hk] at hl'
      simp only [updLive, List.mem_map] at hl'
      obtain ⟨l0, _, rfl⟩ := hl'
      by_cases he : l0.id = lid
      · simp [he, popA]
      · simp [he] at hid

/-! ## DR-057: rules from the session and the workspace -/

/-- **DR-057.c6.** A call runs unasked when `standing_for(request, session rules + workspace
rules)` covers it: here `pytest` by the workspace's rule, `pip install x` by the session's own.
A chain of the two is a third command, which neither covers (DR-048's amendment). -/
@[dr_claim "DR-057.c6"]
theorem session_plus_workspace (url : Url) (b : Bridge) (live : Live) (r : Req) (a : Allow)
    (hs : live.stopped = false) (hy : b.yolo = false) (hu : live.unattended = false)
    (hc : standingFor url r (live.allowances ++ b.ws) = some a) :
    askDecide url b live r = some (Decision.allow "standing") ∧
    let both : Bridge := { ws := [⟨"run_command", "pytest"⟩] }
    let own : Live := { id := 1, allowances := [⟨"run_command", "pip install x"⟩] }
    askDecide noUrl both own (req "pytest") = some (Decision.allow "standing") ∧
    askDecide noUrl both own (req "pip install x") = some (Decision.allow "standing") ∧
    askDecide noUrl both own (req "pip install x && pytest") = none := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [askDecide, hs, hy, hu, rulesFor, hc]

/-- **DR-057.c7.** Scheduled and watched runs do not use workspace rules: their decision does
not depend on them, and with no rule of their own their gated calls are refused. -/
@[dr_claim "DR-057.c7"]
theorem unattended_ignore_workspace (url : Url) (b : Bridge) (live : Live) (r : Req)
    (hu : live.unattended = true) (ws1 ws2 : List Allow) :
    askDecide url { b with ws := ws1 } live r = askDecide url { b with ws := ws2 } live r ∧
    (live.allowances = [] → askDecide url b live r = some (Decision.deny stopReason) ∨
      askDecide url b live r = some (Decision.deny unattendedReason)) := by
  refine ⟨by simp [askDecide, rulesFor, hu], ?_⟩
  intro ha
  have hn : standingFor url r [] = none := by
    unfold standingFor; split
    · next first rest _ => simp
    · rfl
  by_cases hs : live.stopped = true
  · left; simp [askDecide, hs]
  · right; simp at hs; simp [askDecide, hs, hu, rulesFor, ha, hn]

/-- **DR-057.c8.** `scope` is `session` or `workspace`, nothing else; adding a session's own
rule for the workspace moves it there, and a workspace rule can be revoked. -/
@[dr_claim "DR-057.c8"]
theorem workspace_scope_moves_rule :
    (∀ s, requireScope s = true ↔ s = "session" ∨ s = "workspace") ∧
    (let b : Bridge := { lives := [{ id := 1, allowances := [⟨"run_command", "pytest"⟩] }] }
     match addAllowance noUrl b 1 "run_command" "pytest" "workspace" with
     | .ok b' => (findLive b' 1).map (·.allowances) == some [] &&
        b'.ws == [⟨"run_command", "pytest"⟩] &&
        (match revokeAllowance b' 1 "run_command:pytest" "workspace" with
         | .ok b'' => b''.ws == []
         | .error _ => false)
     | .error _ => false) = true := by
  refine ⟨fun s => by simp [requireScope], by decide +kernel⟩

end AutoSE.Approval.Bridge
