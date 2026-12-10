/-
The desk of open sessions (`SessionBridge` in `src/gui/bridge.py`, DR-029, DR-031, DR-047): which
operations are refused, by what, and what each leaves on the desk.

A session on the desk is its id and the flags the bridge's guards read. Opening a session can
fail (`Session.from_setup` raising); that is the oracle `openOk`. A refusal is an HTTP status.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Desk

structure Live where
  id : Nat
  running : Bool := false
  unattended : Bool := false
  pending : Nat := 0
  queued : Nat := 0
  deriving DecidableEq, Repr

structure Desk where
  open_ : List Live
  focus : Option Nat
  ready : Bool
  deriving DecidableEq, Repr

/-- `MAX_OPEN_SESSIONS`. -/
@[py_mirror "gui.bridge.MAX_OPEN_SESSIONS"]
def maxOpen : Nat := 6

def ids (d : Desk) : List Nat := d.open_.map (·.id)

def find (d : Desk) (id : Nat) : Option Live := d.open_.find? (·.id == id)

/-- `_open_session(None, focus=...)`. -/
def openFresh (d : Desk) (fresh : Nat) (focus : Bool) : Desk :=
  { d with open_ := d.open_ ++ [{ id := fresh }],
           focus := if focus || d.focus.isNone then some fresh else d.focus }

@[py_mirror "gui.bridge.SessionBridge.new_session" "gui.bridge.SessionBridge._require_desk_room"]
def newSession (d : Desk) (fresh : Nat) (openOk : Bool) : Except Nat Desk :=
  if !d.ready then .error 400
  else if d.open_.length ≥ maxOpen then .error 409
  else if !openOk then .error 400
  else .ok (openFresh d fresh true)

/-- `resume(reference)`; `stored` is what the store resolves it to. -/
@[py_mirror "gui.bridge.SessionBridge.resume"]
def resume (d : Desk) (ref : Nat) (stored : Option Nat) (openOk : Bool) : Except Nat Desk :=
  if (ids d).contains ref then .ok { d with focus := some ref }
  else match stored with
    | none => .error 404
    | some id =>
      if (ids d).contains id then .ok { d with focus := some id }
      else if !d.ready then .error 400
      else if d.open_.length ≥ maxOpen then .error 409
      else if !openOk then .error 400
      else .ok (openFresh d id true)

@[py_mirror "gui.bridge.SessionBridge.focus"]
def focus (d : Desk) (id : Nat) : Except Nat Desk :=
  if (ids d).contains id then .ok { d with focus := some id } else .error 404

/-- What `close_session` leaves once it may close: the session gone, the focus moved to the newest
remaining one, and a fresh session when none remains. -/
def closeAfter (d : Desk) (id : Nat) (fresh : Nat) (openOk : Bool) : Desk :=
  let rest := d.open_.filter (·.id != id)
  let f := if d.focus = some id then (rest.map (·.id)).getLast? else d.focus
  let d' := { d with open_ := rest, focus := f }
  if rest.isEmpty && d.ready && openOk then openFresh d' fresh true else d'

theorem closeAfter_open (d : Desk) (id fresh : Nat) (o : Bool) :
    (closeAfter d id fresh o).open_ =
      if ((d.open_.filter (·.id != id)).isEmpty && d.ready && o) = true
      then d.open_.filter (·.id != id) ++ [{ id := fresh }] else d.open_.filter (·.id != id) := by
  unfold closeAfter openFresh
  by_cases hc : ((d.open_.filter (·.id != id)).isEmpty && d.ready && o) = true <;>
    simp only [hc] <;> split <;> simp_all

@[py_mirror "gui.bridge.SessionBridge.close_session"]
def close (d : Desk) (id : Nat) (fresh : Nat) (openOk : Bool) : Except Nat Desk :=
  match find d id with
  | none => .error 404
  | some l => if l.running then .error 409 else .ok (closeAfter d id fresh openOk)

@[py_mirror "gui.bridge.SessionBridge.delete_session"]
def delete (d : Desk) (id : Nat) (stored : Bool) : Except Nat Desk :=
  if (ids d).contains id then .error 409 else if !stored then .error 404 else .ok d

/-- `_require_nothing_running(ignoring=)`: any session running, other than the one ignored
(compared by identity in Python, by value here). -/
def anyRunning (d : Desk) (ignoring : Option Live := none) : Bool :=
  d.open_.any fun l => l.running && some l != ignoring

/-- `reload()`: refused while anything runs; otherwise every session closed, then `_resolve()`. -/
@[py_mirror "gui.bridge.SessionBridge.reload" "gui.bridge.SessionBridge._require_nothing_running"]
def reload (d : Desk) (ready openOk : Bool) (fresh : Nat) : Except Nat Desk :=
  if anyRunning d then .error 409
  else
    let empty : Desk := { open_ := [], focus := none, ready := ready }
    .ok (if ready && openOk then openFresh empty fresh true else empty)

def target (d : Desk) (id : Option Nat) : Except Nat Live :=
  match id with
  | some i => match find d i with | some l => .ok l | none => .error 404
  | none => match d.focus.bind (find d) with | some l => .ok l | none => .error 503

@[py_mirror "gui.bridge.SessionBridge.undo"]
def undo (d : Desk) (id : Option Nat) : Except Nat Unit := do
  let l ← target d id
  if l.running then throw 409
  if anyRunning d (some l) then throw 409

/-- `request_tier`: `_require_idle` first, so a working session's tier (Auto included) is
refused like its model and history (#31). -/
@[py_mirror "gui.bridge.SessionBridge.request_tier"]
def requestTier (d : Desk) (id : Option Nat) : Except Nat Unit := do
  let l ← target d id
  if l.running then throw 409

/-- `request_tier` before #31: no `_require_idle`. Kept for the witness below; not a mirror. -/
def requestTierBeforeFix (d : Desk) (id : Option Nat) : Except Nat Unit := do
  let _ ← target d id

/-- The `SessionBridge` methods that call `_require_idle`, recomputed from the source by
`tests/model/test_differential_dashboard.py`. -/
def idleGuarded : List String :=
  ["clear_history", "request_tier", "save_context_default", "select_model", "set_context_window",
   "undo", "undo_file"]

@[py_mirror "gui.bridge.SessionBridge.select_model" "gui.bridge.SessionBridge.clear_history"]
def selectModelOrClear (d : Desk) (id : Option Nat) : Except Nat Unit := do
  let l ← target d id
  if l.running then throw 409

@[py_mirror "gui.bridge.SessionBridge.interrupt"]
def interrupt (d : Desk) (id : Option Nat) : Except Nat Unit := do
  let l ← target d id
  if !l.running then throw 409

/-- `resolve_approval`: found by id across every open session; no running check. -/
@[py_mirror "gui.bridge.SessionBridge.resolve_approval"]
def resolveApproval (found : Bool) : Except Nat Unit := if found then .ok () else .error 409

/-- `changes(session)` / `doctor()`: only the target must exist. -/
@[py_mirror "gui.bridge.SessionBridge.changes"]
def readChanges (d : Desk) (id : Option Nat) : Except Nat Unit := do
  let _ ← target d id

/-- What starting a turn publishes besides the session's own frames. -/
inductive Frame where
  | busy (session : Nat)
  | concurrent (sessions : List Nat)
  deriving DecidableEq, Repr

/-- `submit` into session `id` (not queued): the desk-level effect. -/
def submitDesk (d : Desk) (id : Nat) : Except Nat (Desk × List Frame) :=
  match find d id with
  | none => .error 404
  | some l =>
    if l.running then .error 409
    else
      let d' := { d with open_ := d.open_.map fun x => if x.id = id then { x with running := true } else x }
      let beside := (d.open_.filter fun x => x.running && x.id != id).map (·.id)
      .ok (d', [.busy id] ++ (if beside.isEmpty then [] else [.concurrent (id :: beside)]))

/-- `_make_room_for_unattended`: idle, unattended, nothing waiting, not focused; oldest first. -/
@[py_mirror "gui.bridge.SessionBridge._make_room_for_unattended"]
def makeRoom (d : Desk) : Desk :=
  let idle := d.open_.filter fun l =>
    l.unattended && !l.running && l.pending == 0 && l.queued == 0 && some l.id != d.focus
  let excess := d.open_.length + 1 - maxOpen
  let closing := idle.take excess
  { d with open_ := d.open_.filter fun l => !closing.contains l }

inductive Unattended where
  | started (d : Desk)
  | skipped (reason : String)
  deriving Repr

/-- `start_unattended`, up to the session being open (the prompt is then `submit`ted). -/
@[py_mirror "gui.bridge.SessionBridge.start_unattended"]
def startUnattended (d : Desk) (fresh : Nat) (openOk : Bool) : Unattended :=
  if !d.ready then .skipped "no model"
  else
    let d := makeRoom d
    if d.open_.length ≥ maxOpen then .skipped "desk full"
    else if !openOk then .skipped "could not open"
    else
      let d' := openFresh d fresh false
      .started { d' with open_ := d'.open_.map fun l => if l.id = fresh then { l with unattended := true } else l }

/-! ### DR-031 -/

/-- DR-031: one turn per session, and a busy session does not stop another from starting: a prompt
into an idle session starts whatever runs elsewhere. -/
@[dr_claim "DR-031.c1"]
theorem sessions_run_independently (d : Desk) (id : Nat) (l : Live) (h : find d id = some l)
    (hi : l.running = false) : ∃ d' fs, submitDesk d id = .ok (d', fs) ∧ Frame.busy id ∈ fs := by
  simp [submitDesk, h, hi]
  exact ⟨_, _, ⟨rfl, rfl⟩, by simp⟩

theorem openFresh_len (d : Desk) (f : Nat) (b : Bool) :
    (openFresh d f b).open_.length = d.open_.length + 1 := by simp [openFresh]

/-- DR-031: `MAX_OPEN_SESSIONS` is 6, and no way of opening a session goes past it. -/
@[dr_claim "DR-031.c2"]
theorem desk_never_exceeds_six (d : Desk) (hd : d.open_.length ≤ maxOpen) :
    maxOpen = 6 ∧
    (∀ f o d', newSession d f o = .ok d' → d'.open_.length ≤ maxOpen) ∧
    (∀ r st o d', resume d r st o = .ok d' → d'.open_.length ≤ maxOpen) ∧
    (∀ d', startUnattended d 0 true = .started d' → d'.open_.length ≤ maxOpen) ∧
    (∀ i f o d', close d i f o = .ok d' → d'.open_.length ≤ maxOpen) ∧
    (∀ r o f d', reload d r o f = .ok d' → d'.open_.length ≤ maxOpen) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro f o d' h; unfold newSession at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h; rw [openFresh_len]; omega
  · intro r st o d' h; unfold resume at h
    split at h; · cases h; exact hd
    split at h; · cases h
    split at h; · cases h; exact hd
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h; rw [openFresh_len]; omega
  · intro d' h; unfold startUnattended at h
    split at h; · cases h
    simp only at h
    split at h; · cases h
    split at h; · cases h
    cases h; simp [openFresh]; omega
  · intro i f o d' h; unfold close at h
    split at h; · cases h
    split at h; · cases h
    cases h
    have hf : (d.open_.filter fun x => x.id != i).length ≤ d.open_.length := List.length_filter_le _ _
    rw [closeAfter_open]; split
    · rename_i hh; simp only [Bool.and_eq_true, List.isEmpty_iff] at hh
      simp [hh.1.1, maxOpen]
    · omega
  · intro r o f d' h; unfold reload at h
    split at h; · cases h
    cases h; split <;> simp [openFresh, maxOpen]

/-- DR-031: opening, resuming, focusing and reading a session, reading changes, and answering an
approval are never refused because something is running: each is refused only for a reason that
does not mention any session's `running`. -/
@[dr_claim "DR-031.c4"]
theorem never_refused_for_running (d : Desk) :
    (∀ f o, (newSession d f o).toBool = (d.ready && decide (d.open_.length < maxOpen) && o)) ∧
    (∀ i, (focus d i).toBool = (ids d).contains i) ∧
    (∀ i, (readChanges d (some i)).toBool = (find d i).isSome) ∧
    (∀ found, (resolveApproval found).toBool = found) ∧
    (∀ r id o, (resume d r (some id) o).toBool =
      ((ids d).contains r || (ids d).contains id ||
        (d.ready && decide (d.open_.length < maxOpen) && o))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f o; unfold newSession
    by_cases h : d.open_.length < maxOpen
    · have h' : ¬ d.open_.length ≥ maxOpen := by omega
      cases d.ready <;> cases o <;> simp [h, h', Except.toBool]
    · have h' : d.open_.length ≥ maxOpen := by omega
      cases d.ready <;> cases o <;> simp [h, h', Except.toBool]
  · intro i; unfold focus; split <;> simp_all [Except.toBool]
  · intro i; simp only [readChanges, target]; split <;> simp_all [Except.toBool, bind, Except.bind, pure, Except.pure]
  · intro found; cases found <;> rfl
  · intro r id o; unfold resume
    by_cases h1 : r ∈ ids d
    · simp [h1, Except.toBool]
    · by_cases h2 : id ∈ ids d
      · simp [h1, h2, Except.toBool]
      · simp only [List.contains_iff_mem, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or]
        by_cases h : d.open_.length < maxOpen
        · have h' : ¬ d.open_.length ≥ maxOpen := by omega
          cases d.ready <;> cases o <;> simp [h, h', h1, h2, Except.toBool]
        · have h' : d.open_.length ≥ maxOpen := by omega
          cases d.ready <;> cases o <;> simp [h, h', h1, h2, Except.toBool]

/-- One session, working. -/
def busyDesk : Desk := { open_ := [{ id := 1, running := true }], focus := some 1, ready := true }

/-- The #31 witness, before the fix: `request_tier` had no idle check, so `POST /api/tier`
changed the tier of a session whose turn was running while its model and history were refused. -/
theorem tier_changed_while_running_before_fix :
    requestTierBeforeFix busyDesk (some 1) = .ok () ∧
      selectModelOrClear busyDesk (some 1) = .error 409 :=
  ⟨rfl, rfl⟩

/-- DR-031: "Refused for that session only: a second prompt into it (409 …), and changing its
tier, model, or history while it works." Whether a tier, model or history change goes through
depends on this session's `running` and on nothing else on the desk; a working session refuses
all three and a second prompt with 409; and the three Python methods the claim names all call
`_require_idle` (#31 added `request_tier`). -/
@[dr_claim "DR-031.c5"]
theorem busy_session_refuses_changes (d : Desk) (id : Nat) (l : Live) (h : find d id = some l) :
    (requestTier d (some id)).toBool = !l.running ∧
    (selectModelOrClear d (some id)).toBool = !l.running ∧
    (l.running = true →
      requestTier d (some id) = .error 409 ∧ selectModelOrClear d (some id) = .error 409 ∧
      submitDesk d id = .error 409) ∧
    ["request_tier", "select_model", "clear_history"].all idleGuarded.contains := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · cases hr : l.running <;>
      simp [requestTier, target, h, hr, Except.toBool, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure]
  · cases hr : l.running <;>
      simp [selectModelOrClear, target, h, hr, Except.toBool, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure]
  · intro hr
    simp [requestTier, selectModelOrClear, submitDesk, target, h, hr, Except.toBool, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- DR-031: refused while *any* session is running: undo and a config reload. -/
@[dr_claim "DR-031.c6"]
theorem undo_reload_need_quiet_desk (d : Desk) (h : anyRunning d = true) (id : Option Nat)
    (r o : Bool) (f : Nat) : (undo d id).toBool = false ∧ reload d r o f = .error 409 := by
  constructor
  · simp only [undo]
    cases ht : target d id with
    | error e => simp [bind, Except.bind, Except.toBool]
    | ok l =>
      simp only [bind, Except.bind]
      by_cases hl : l.running = true
      · simp [hl, Except.toBool, throw, throwThe, MonadExceptOf.throw]
      · have : anyRunning d (some l) = true := by
          simp only [anyRunning, List.any_eq_true] at h ⊢
          obtain ⟨x, hx, hr⟩ := h
          refine ⟨x, hx, ?_⟩
          simp at hr ⊢; refine ⟨hr, ?_⟩
          intro he; subst he; exact hl hr
        simp [hl, this, Except.toBool, throw, throwThe, MonadExceptOf.throw]
  · simp [reload, h]

/-- DR-031: a reload closes every open session and opens one fresh one. -/
@[dr_claim "DR-031.c7"]
theorem reload_rebuilds_desk (d : Desk) (f : Nat) (h : anyRunning d = false) :
    reload d true true f = .ok { open_ := [{ id := f }], focus := some f, ready := true } := by
  simp [reload, h, openFresh]

/-- DR-031: a second run starting beside one already going publishes a `concurrent` frame naming
both; a run starting alone does not. -/
@[dr_claim "DR-031.c8"]
theorem concurrent_frame (d : Desk) (id : Nat) (l : Live) (h : find d id = some l)
    (hi : l.running = false) (d' : Desk) (fs : List Frame) (hs : submitDesk d id = .ok (d', fs)) :
    (∃ ss, Frame.concurrent ss ∈ fs) ↔ (d.open_.any fun x => x.running && x.id != id) = true := by
  simp only [submitDesk, h, hi, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at hs
  obtain ⟨-, rfl⟩ := hs
  by_cases hb : ((d.open_.filter fun x => x.running && x.id != id).map (·.id)).isEmpty = true
  · simp only [hb, ite_true, List.append_nil, List.mem_singleton, reduceCtorEq, exists_false,
      false_iff, Bool.not_eq_true]
    simp only [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hb
    simp only [List.any_eq_false]
    intro x hx; simpa using hb x hx
  · simp only [hb, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton,
      reduceCtorEq, false_or, Frame.concurrent.injEq, exists_eq', true_iff]
    simp only [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hb
    constructor
    · intro _
      apply Classical.byContradiction
      intro hn
      apply hb
      intro a ha hc
      exact hn (List.any_eq_true.mpr ⟨a, ha, hc⟩)
    · intro _; exact ⟨_, rfl⟩

/-- DR-031: closing a running session is refused (409). -/
@[dr_claim "DR-031.c9"]
theorem close_running_refused (d : Desk) (id f : Nat) (o : Bool) (l : Live)
    (h : find d id = some l) (hr : l.running = true) : close d id f o = .error 409 := by
  simp [close, h, hr]

/-- DR-031: closing the last session opens a fresh one, so the desk is never empty. -/
@[dr_claim "DR-031.c10"]
theorem close_last_opens_fresh (d : Desk) (id f : Nat) (d' : Desk) (hr : d.ready = true)
    (h : close d id f true = .ok d') : d'.open_ ≠ [] := by
  unfold close at h
  split at h; · cases h
  split at h; · cases h
  cases h
  rw [closeAfter_open]; split
  · simp
  · rename_i hne; simp [hr] at hne; simpa using hne

/-- DR-031: deleting a stored session that is open is refused before the file goes. -/
@[dr_claim "DR-031.c11"]
theorem delete_open_refused (d : Desk) (id : Nat) (st : Bool) (h : (ids d).contains id = true) :
    delete d id st = .error 409 := by
  have h' : id ∈ ids d := by simpa using h
  simp [delete, h']

/-- DR-029: the dashboard's Stop (`POST /api/interrupt`) reaches a running session, and says 409
when nothing runs. -/
@[dr_claim "DR-029.c7"]
theorem stop_button (d : Desk) (id : Nat) (l : Live) (h : find d id = some l) :
    interrupt d (some id) = (if l.running then .ok () else .error 409) := by
  cases hr : l.running <;> simp [interrupt, target, h, hr, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, pure, Except.pure]

/-! ### DR-047: room for unattended runs -/

/-- DR-047: only finished, unfocused unattended sessions are closed to make room — a session the
person opened stays — and with still no room the run is skipped as `desk full`. -/
@[dr_claim "DR-047.c16"]
theorem make_room_spares_person (d : Desk) (l : Live) (hl : l ∈ d.open_)
    (h : l.unattended = false ∨ l.running = true ∨ some l.id = d.focus) :
    l ∈ (makeRoom d).open_ ∧
    ((makeRoom d).open_.length ≥ maxOpen → d.ready = true →
      ∀ f o, ∃ r, startUnattended d f o = .skipped r ∧ r = "desk full") := by
  constructor
  · simp only [makeRoom, List.mem_filter]
    refine ⟨hl, ?_⟩
    have h1 : l ∉ (d.open_.filter fun l =>
        l.unattended && !l.running && l.pending == 0 && l.queued == 0 && some l.id != d.focus) := by
      intro hm; simp only [List.mem_filter] at hm
      rcases h with h | h | h <;> simp_all
    have h2 : l ∉ (d.open_.filter fun l =>
        l.unattended && !l.running && l.pending == 0 && l.queued == 0 && some l.id != d.focus).take
          (d.open_.length + 1 - maxOpen) := fun hm => h1 (List.mem_of_mem_take hm)
    simpa using h2
  · intro hf hr f o; exact ⟨_, by simp [startUnattended, hr, hf], rfl⟩

end AutoSE.Dashboard.Desk
