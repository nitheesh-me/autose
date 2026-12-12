/-
One open session's turn scheduling in the dashboard (`src/gui/bridge.py`, DR-029, DR-042, DR-047,
DR-064): `SessionBridge.submit`, the queue decision in `_work`'s `finally` (reusing
`Outcome.endedCleanly`), `_start_queued`, `queue_action`, and the approval decision `_ask`.

A session is plain state: whether a turn runs, its queue, and the two flags. Validation that does
not depend on that state (an unknown tier) is folded into an empty prompt, which is refused alike.
The approval decision takes the world as inputs: whether a stop was asked for, YOLO mode, whether
the session's own or the workspace's rules cover the call, and what the person answered before
the timeout (`none`: nobody did).
-/
import AutoSEModel.Trace
import AutoSEModel.Outcome

namespace AutoSE.Dashboard.Queue

open AutoSE.Outcome (TurnEnd endedCleanly)

structure Item where
  id : Nat
  prompt : String
  /-- `""` is "auto": queued without a tier. -/
  tier : String
  deriving DecidableEq, Repr, Inhabited

structure S where
  running : Bool := false
  queue : List Item := []
  held : Bool := false
  reopened : Bool := false
  unattended : Bool := false
  deriving DecidableEq, Repr

inductive Submitted where
  | queued
  /-- Started a turn with this requested tier (`""`: the session's own / classification). -/
  | started (tier : String) (unattended : Bool)
  | conflict
  | bad
  deriving DecidableEq, Repr

/-- `submit(prompt, tier=, queue=, unattended=)`, for the session it targets. -/
@[py_mirror "gui.bridge.SessionBridge.submit" "gui.bridge.SessionBridge._require_idle"]
def submit (s : S) (prompt tier : String) (queue unattended : Bool) (fresh : Nat) :
    Submitted × S :=
  if prompt = "" then (.bad, s)
  else if s.running && queue then (.queued, { s with queue := s.queue ++ [⟨fresh, prompt, tier⟩] })
  else if s.running then (.conflict, s)
  else (.started tier unattended, { s with running := true, unattended := unattended })

/-- `_work`'s `finally`: the turn is over; the next prompt is popped only after a clean end of an
unheld queue, otherwise the queue is held. -/
def workEnd (s : S) (e : TurnEnd) : S × Option Item :=
  let s := { s with running := false }
  match s.queue with
  | [] => (s, none)
  | i :: rest =>
    if endedCleanly e && !s.held then ({ s with queue := rest }, some i)
    else ({ s with held := true, reopened := if endedCleanly e then s.reopened else false }, none)

/-- `_start_queued`: submit it, unqueued and attended; any refusal puts it back in front, held. -/
@[py_mirror "gui.bridge.SessionBridge._start_queued"]
def startQueued (s : S) (i : Item) : Submitted × S :=
  match submit s i.prompt i.tier false false 0 with
  | (.started t u, s') => (.started t u, s')
  | (r, s') => (r, { s' with queue := i :: s'.queue, held := true, reopened := false })

/-- A whole turn ending, as the bridge carries it out. -/
def afterTurn (s : S) (e : TurnEnd) : S × Option Submitted :=
  match workEnd s e with
  | (s', none) => (s', none)
  | (s', some i) => let (r, s'') := startQueued s' i; (s'', some r)

inductive Action where
  | remove (id : Nat)
  | move (id : Nat) (to : Int)
  | clear
  | resume
  deriving DecidableEq, Repr

def indexOf (id : Nat) : List Item → Option Nat
  | [] => none
  | x :: xs => if x.id = id then some 0 else (indexOf id xs).map (· + 1)

/-- `queue_action`: the new state and the prompt to start (`_start_queued`), or an HTTP status. -/
@[py_mirror "gui.bridge.SessionBridge.queue_action"]
def action (s : S) : Action → Except Nat (S × Option Item)
  | a =>
    let step : Except Nat (S × Option Item) := match a with
      | .remove id =>
        let q := s.queue.filter (·.id != id)
        if q.length = s.queue.length then .error 404 else .ok ({ s with queue := q }, none)
      | .move id to =>
        match indexOf id s.queue with
        | none => .error 404
        | some k =>
          let item := s.queue[k]!
          let rest := s.queue.eraseIdx k
          let at_ := (max 0 (min to rest.length)).toNat
          .ok ({ s with queue := rest.insertIdx at_ item }, none)
      | .clear => .ok ({ s with queue := [] }, none)
      | .resume =>
        let s := { s with held := false }
        match s.queue, s.running with
        | i :: rest, false => .ok ({ s with queue := rest }, some i)
        | _, _ => .ok (s, none)
    step.map fun (s, f) =>
      let s := if s.queue.isEmpty then { s with held := false } else s
      let s := if !s.held then { s with reopened := false } else s
      (s, f)

theorem cons_eraseIdx_perm {α : Type} : ∀ (l : List α) (k : Nat) (h : k < l.length),
    (l[k] :: l.eraseIdx k).Perm l
  | _ :: _, 0, _ => by simp
  | x :: xs, k + 1, h => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.swap x (xs[k]'(by simp at h; omega)) _).trans ((cons_eraseIdx_perm xs k (by simp at h; omega)).cons x)

/-! ### DR-042 / DR-029: queueing and refusing -/

/-- DR-042: with `queue: true` a prompt into a working session is appended, not refused; without
the flag it is still a conflict (409), and nothing changes. -/
@[dr_claim "DR-042.c1"]
theorem queue_flag_appends (s : S) (p t : String) (n : Nat) (hr : s.running = true) (hp : p ≠ "") :
    submit s p t true false n = (.queued, { s with queue := s.queue ++ [⟨n, p, t⟩] }) ∧
    submit s p t false false n = (.conflict, s) := by
  simp [submit, hr, hp]

/-- DR-029: "a second prompt during a running turn is refused with a conflict rather than raced". -/
@[dr_claim "DR-029.c3"]
theorem second_prompt_conflicts (s : S) (p t : String) (u : Bool) (n : Nat)
    (hr : s.running = true) (hp : p ≠ "") : (submit s p t false u n).1 = .conflict := by
  simp [submit, hr, hp]

/-- DR-042: one `Session` still runs one turn at a time — nothing starts a turn in a session that
is running, however it is asked (queued or not, attended or not). -/
@[dr_claim "DR-042.c4"]
theorem never_starts_while_running (s : S) (p t : String) (q u : Bool) (n : Nat)
    (hr : s.running = true) (t' : String) (u' : Bool) :
    (submit s p t q u n).1 ≠ .started t' u' := by
  unfold submit; split <;> (try split) <;> (try split) <;> simp_all

/-- DR-042: when a turn ends cleanly with the queue not held, the bridge itself starts the next
queued prompt — the same `_work` thread, so no browser is needed. -/
@[dr_claim "DR-042.c2"]
theorem clean_end_starts_next (s : S) (e : TurnEnd) (i : Item) (rest : List Item)
    (hq : s.queue = i :: rest) (hc : endedCleanly e = true) (hh : s.held = false)
    (hp : i.prompt ≠ "") :
    afterTurn s e = ({ s with running := true, queue := rest, unattended := false },
      some (.started i.tier false)) := by
  simp [afterTurn, workEnd, hq, hc, hh, startQueued, submit, hp]

/-- DR-042: a queued prompt runs with the tier it was queued with. -/
@[dr_claim "DR-042.c7"]
theorem queued_tier_kept (s : S) (p t : String) (n : Nat) (e : TurnEnd)
    (hr : s.running = true) (hp : p ≠ "") (hq : s.queue = []) (hc : endedCleanly e = true)
    (hh : s.held = false) :
    (afterTurn (submit s p t true false n).2 e).2 = some (.started t false) := by
  simp [submit, hr, hp, afterTurn, workEnd, hq, hc, hh, startQueued]

/-- DR-042: "If the next prompt is refused when it is due to start, it goes back to the front and
the queue is held." The refusal is a turn already running — another request got in first. -/
@[dr_claim "DR-042.c6"]
theorem refused_next_goes_back (s : S) (i : Item) (hr : s.running = true) :
    (startQueued s i).2.queue = i :: s.queue ∧ (startQueued s i).2.held = true := by
  unfold startQueued submit
  by_cases hp : i.prompt = "" <;> simp [hp, hr]

/-- DR-042: `POST /api/queue` removes or moves an item, clears the queue, or resumes it. -/
@[dr_claim "DR-042.c3"]
theorem queue_actions (s : S) :
    (∀ id s' f, action s (.remove id) = .ok (s', f) → s'.queue = s.queue.filter (·.id != id)) ∧
    (∀ s' f, action s .clear = .ok (s', f) → s'.queue = [] ∧ s'.held = false) ∧
    (∀ s' f, action s .resume = .ok (s', f) →
      s'.held = false ∧ (s.running = false → f = s.queue.head?)) ∧
    (∀ id to s' f, action s (.move id to) = .ok (s', f) → s'.queue.Perm s.queue) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id s' f h
    simp only [action] at h
    split at h
    · simp [Except.map] at h
    · simp [Except.map] at h; obtain ⟨rfl, -⟩ := h; split <;> (try split) <;> simp_all
  · intro s' f h
    simp [action, Except.map] at h; obtain ⟨rfl, -⟩ := h; simp
  · intro s' f h
    simp only [action] at h
    cases hq : s.queue with
    | nil => simp [hq, Except.map] at h; obtain ⟨rfl, rfl⟩ := h; simp
    | cons i rest =>
      cases hr : s.running <;> simp [hq, hr, Except.map] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
        (constructor <;> (try split) <;> (try split) <;> simp_all)
  · intro id to s' f h
    simp only [action] at h
    split at h
    · simp [Except.map] at h
    · rename_i k hk
      simp [Except.map] at h; obtain ⟨rfl, -⟩ := h
      have hlt : k < s.queue.length := by
        revert hk; generalize s.queue = q; intro hk
        induction q generalizing k with
        | nil => simp [indexOf] at hk
        | cons x xs ih =>
          simp only [indexOf] at hk; split at hk
          · simp at hk; subst hk; simp
          · cases h' : indexOf id xs with
            | none => simp [h'] at hk
            | some j => simp [h'] at hk; subst hk; have := ih j h'; simp; omega
      have key : ((s.queue.eraseIdx k).insertIdx ((max 0 (min to ↑(s.queue.eraseIdx k).length)).toNat)
          s.queue[k]!).Perm s.queue := by
        have hle : (max 0 (min to ↑(s.queue.eraseIdx k).length)).toNat ≤ (s.queue.eraseIdx k).length := by
          omega
        refine (List.perm_insertIdx _ _ hle).trans ?_
        rw [getElem!_pos s.queue k hlt]
        exact cons_eraseIdx_perm _ _ hlt
      split <;> (try split) <;> simpa using key

/-! ### Approvals: `_ask` -/

structure AskWorld where
  stopRequested : Bool := false
  yolo : Bool := false
  /-- `standing_for(request, live.allowances)` is not None. -/
  ownCovered : Bool := false
  /-- The workspace's rules (DR-057) cover it. -/
  workspaceCovered : Bool := false
  /-- What the person answered before the timeout; `none` when nobody did. -/
  answer : Option Bool := none
  deriving Repr

inductive Answer where
  | allow | denyStopped | denyUnattended | denyPerson | denyTimeout
  deriving DecidableEq, Repr

@[simp] def Answer.approved : Answer → Bool
  | .allow => true | _ => false

/-- `_ask(live, request)`; `unattended` is the session's flag. -/
@[py_mirror "gui.bridge.SessionBridge._ask" "gui.bridge._Pending" "gui.bridge.SessionBridge._rules_for"]
def ask (unattended : Bool) (w : AskWorld) : Answer :=
  if w.stopRequested then .denyStopped
  else if w.yolo && !unattended then .allow
  else if unattended then .denyUnattended
  else if w.ownCovered || w.workspaceCovered then .allow
  else match w.answer with
    | some true => .allow
    | some false => .denyPerson
    | none => .denyTimeout

/-- DR-029: a gated call parks until someone answers and is denied on timeout; an absent browser
cannot let one through. Every yes comes from a person: an answer, a rule they added, or YOLO. -/
@[dr_claim "DR-029.c4"]
theorem absent_browser_denies (u : Bool) (w : AskWorld) (h : (ask u w).approved = true) :
    w.answer = some true ∨ w.ownCovered = true ∨ w.workspaceCovered = true ∨ w.yolo = true := by
  revert h; unfold ask
  cases w.stopRequested <;> cases w.yolo <;> cases w.ownCovered <;> cases w.workspaceCovered <;>
    cases u <;> cases h : w.answer <;> simp_all <;>
    (try (rename_i b; cases b <;> simp_all [Answer.approved]))

/-- DR-031: DR-012 still decides each session's outcome: unanswered is denied. -/
@[dr_claim "DR-031.c12"]
theorem unanswered_denied_per_session (u : Bool) (w : AskWorld) (h : w.answer = none)
    (hy : w.yolo = false) (ho : w.ownCovered = false) (hw : w.workspaceCovered = false) :
    (ask u w).approved = false := by
  unfold ask; simp only [h, hy, ho, hw]; cases w.stopRequested <;> cases u <;> rfl

/-- `_ask` before GHSA-v5qj-6p4g-8jr9: the session's own rules were consulted before the
unattended rule. -/
def askBefore (unattended : Bool) (w : AskWorld) : Answer :=
  if w.stopRequested then .denyStopped
  else if w.yolo && !unattended then .allow
  else if w.ownCovered || (!unattended && w.workspaceCovered) then .allow
  else if unattended then .denyUnattended
  else match w.answer with
    | some true => .allow
    | some false => .denyPerson
    | none => .denyTimeout

/-- What the advisory found: a rule added to an unattended session let its call go ahead
without `--yes` and without anyone answering. -/
theorem unattended_own_rule_allows_before :
    askBefore true { ownCovered := true } = .allow := by decide

/-- **DR-047.c13.** An approval-required call in an unattended session is denied at once (or
refused because the run was stopped): no rule, YOLO switch or answer lets it through; only
`--yes`, which never consults this gate, does. -/
@[dr_claim "DR-047.c13"]
theorem unattended_never_asks (w : AskWorld) :
    ask true w = (if w.stopRequested then .denyStopped else .denyUnattended) := by
  unfold ask; cases w.stopRequested <;> simp

/-- DR-047: a prompt a person sends into such a session is attended: its calls reach the person
and their answer decides. -/
@[dr_claim "DR-047.c14"]
theorem person_prompt_is_attended (s : S) (p t : String) (n : Nat) (hp : p ≠ "")
    (hr : s.running = false) (b : Bool) :
    (submit s p t false false n).2.unattended = false ∧
    ask (submit s p t false false n).2.unattended { answer := some b } =
      (if b then .allow else .denyPerson) := by
  simp [submit, hp, hr, ask]; cases b <;> rfl

/-- DR-064: what a Terminals-panel request runs is asked about like any other call: the run it
starts (`ask_for_process` → `submit(..., queue=True)`) is attended, so the decision is the
person's, and an unanswered call is refused. -/
@[dr_claim "DR-064.c6"]
theorem described_command_still_asked (s : S) (p : String) (n : Nat) (hp : p ≠ "")
    (hr : s.running = false) :
    (submit s p "spark" true false n).2.unattended = false ∧
    ask (submit s p "spark" true false n).2.unattended {} = .denyTimeout := by
  simp [submit, hp, hr, ask]

end AutoSE.Dashboard.Queue
