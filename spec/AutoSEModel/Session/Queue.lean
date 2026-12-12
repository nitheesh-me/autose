/-
A session's queue, saved with it (DR-056):

* `Session.keep_queue` / `persist` / `snapshot` / `restore` (`src/logic/session.py`);
* `SessionRecord.from_dict`'s `queue` and `QueuedRequest.from_dict`, `FileSessionStore.delete`
  (`src/logic/persistence.py`);
* the dashboard's `_keep_queue`, `_restore_queue`, `queue_action`, `_start_queued`,
  `_open_session`, `close_session`, `delete_session` (`src/gui/bridge.py`).

Abstractions. A queued request is its id and prompt. Saves succeed (a failed save is DR-026's
`session_save_failed`). Thread interleavings are not modelled; the locking claim is a fact
table over the source.
-/
import AutoSEModel.Trace
import AutoSEModel.Session.Store

namespace AutoSE.Session.Queue

structure Q where
  id : String
  prompt : String
  deriving DecidableEq, Repr

/-- The session's queue and what its file holds. -/
structure S where
  queued : List Q := []
  disk : List Q := []
  deriving DecidableEq, Repr

/-- `persist`: the file gets `snapshot()`, whose `queue` is `self._queued`. -/
@[py_mirror "logic.session.Session.persist" "logic.session.Session.snapshot"]
def persist (s : S) : S := { s with disk := s.queued }

/-- `keep_queue`: an unchanged queue writes nothing; a changed one is held and saved. -/
@[py_mirror "logic.session.Session.keep_queue"]
def keepQueue (s : S) (q : List Q) : S :=
  if q = s.queued then s else persist { s with queued := q }

/-- What happens to a session. -/
inductive Op where
  /-- The dashboard hands over its queue after any change (`_keep_queue`). -/
  | keep (q : List Q)
  /-- A turn ends (`_record` saves) or the session is renamed (`rename` saves). -/
  | turnOrRename
  deriving DecidableEq, Repr

def apply (s : S) : Op → S
  | .keep q => keepQueue s q
  | .turnOrRename => persist s

/-- DR-056.c1: once the file matches the screen, every change handed over keeps it so. -/
@[dr_claim "DR-056.c1"]
theorem disk_never_behind (s : S) (h : s.disk = s.queued) (ops : List Op) :
    (ops.foldl apply s).disk = (ops.foldl apply s).queued := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    cases op with
    | keep q =>
      simp only [apply, keepQueue]; split
      · exact h
      · rfl
    | turnOrRename => rfl

/-- The functions of `gui/bridge.py` that change a session's `live.queue`, and whether each
then calls `_keep_queue` (checked against the source by `tests/model`). -/
@[py_mirror "gui.bridge._keep_queue"]
def queueMutators : List (String × Bool) :=
  [("submit", true), ("_work", true), ("_start_queued", true), ("queue_action", true),
   ("_restore_queue", false)]

/-- DR-056.c1 (the dashboard half): every function that changes the queue saves it, except
`_restore_queue`, which puts back what was just read from the file. -/
theorem every_change_saved :
    ∀ row ∈ queueMutators, row.2 = true ∨ row.1 = "_restore_queue" := by decide +kernel

/-- A `queue` field as `from_dict` finds it. -/
inductive QField where
  | missing
  | notAList
  /-- Items: `some` a mapping with its prompt, `none` anything else. -/
  | list (items : List (Option Q))
  deriving DecidableEq, Repr

/-- `SessionRecord.from_dict`'s queue: only a list, only mappings with a non-blank prompt. -/
@[py_mirror "logic.persistence.SessionRecord.from_dict" "logic.persistence.QueuedRequest.from_dict"]
def queueFrom : QField → List Q
  | .missing | .notAList => []
  | .list items => items.filterMap (fun i => i.bind (fun q => if q.prompt.trim = "" then none else some q))

/-- `SESSION_FORMAT_VERSION`. -/
def formatVersion : Nat := 1

/-- DR-056.c2: a record without the field loads with an empty queue, and the format version is
still 1. -/
@[dr_claim "DR-056.c2"]
theorem missing_queue_is_empty : queueFrom .missing = [] ∧ formatVersion = 1 := ⟨rfl, rfl⟩

/-- `restore`: the queue is adopted as it was saved; the file is untouched. -/
@[py_mirror "logic.session.Session.restore"]
def restore (saved : List Q) : S := { queued := saved, disk := saved }

/-- DR-056.c3: `keep_queue` saves at once, and every later save (after a turn, on a rename)
keeps the queue; a session resumed from the file (the terminal never calls `keep_queue`) keeps
the queue untouched. -/
@[dr_claim "DR-056.c3"]
theorem later_saves_keep_queue (s : S) (h : s.disk = s.queued) (q : List Q) (n : Nat)
    (saved : List Q) :
    (keepQueue s q).disk = q ∧
    ((List.replicate n Op.turnOrRename).foldl apply (keepQueue s q)).disk = q ∧
    ((List.replicate n Op.turnOrRename).foldl apply (restore saved)).disk = saved := by
  have keepAll : ∀ (m : Nat) (t : S), t.disk = t.queued →
      ((List.replicate m Op.turnOrRename).foldl apply t).disk = t.queued := by
    intro m
    induction m with
    | zero => intro t h; exact h
    | succ m ih =>
      intro t h
      simp only [List.replicate_succ, List.foldl_cons]
      have := ih (apply t .turnOrRename) rfl
      simpa [apply, persist] using this
  have hk : (keepQueue s q).disk = q ∧ (keepQueue s q).queued = q := by
    unfold keepQueue; split
    · rename_i hq; subst hq; exact ⟨h, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨hk.1, ?_, keepAll n _ rfl⟩
  rw [keepAll n _ (hk.1.trans hk.2.symm), hk.2]

/-! ### Locking (DR-056.c4): a fact table checked against the source -/

/-- Whether `Session.persist` writes under `self._save_lock`. -/
def persistTakesLock : Bool := true

/-- Each function of `gui/bridge.py` that calls `_keep_queue`, and whether every such call
sits inside `with self._lock`. -/
def keepQueueCallSites : List (String × Bool) :=
  [("submit", true), ("_work", true), ("_start_queued", true), ("queue_action", true)]

/-- DR-056.c4: saves of one session happen one after the other, and the dashboard hands each
queue change over with its own lock held, so they reach the file in the order made. -/
@[dr_claim "DR-056.c4"]
theorem saves_serialised : persistTakesLock = true ∧ ∀ row ∈ keepQueueCallSites, row.2 = true := by
  decide +kernel

/-! ### Reopening, resuming, closing, deleting (DR-056.c5 to c8) -/

/-- The dashboard's view of one session's queue. -/
structure Live where
  queue : List Q := []
  held : Bool := false
  running : Bool := false
  started : List Q := []
  deriving DecidableEq, Repr

/-- `_restore_queue` (from `_open_session`, which starts nothing): the saved queue, held. -/
@[py_mirror "gui.bridge._restore_queue" "gui.bridge.SessionBridge._open_session"]
def reopen (saved : List Q) : Live :=
  if saved.isEmpty then {} else { queue := saved, held := true }

/-- DR-056.c5: a reopened session's queue comes back held, and nothing has started. -/
@[dr_claim "DR-056.c5"]
theorem reopened_queue_held (saved : List Q) (h : saved ≠ []) :
    (reopen saved).held = true ∧ (reopen saved).queue = saved ∧ (reopen saved).started = [] := by
  simp [reopen, h]

/-- `queue_action("resume")`: un-hold, and start the first request when idle. -/
@[py_mirror "gui.bridge.SessionBridge.queue_action" "gui.bridge.SessionBridge._start_queued"]
def resume (l : Live) : Live :=
  match l.queue, l.running with
  | q :: rest, false => { l with held := false, queue := rest, running := true, started := l.started ++ [q] }
  | _, _ => { l with held := false }

/-- `_work`'s `finally` after a run that ended cleanly: the next request starts unless held. -/
@[py_mirror "gui.bridge.SessionBridge._work"]
def endedCleanly (l : Live) : Live :=
  match l.queue, l.held with
  | q :: rest, false => { l with queue := rest, running := true, started := l.started ++ [q] }
  | _, _ => { l with running := false }

theorem repeat_succ' (f : Live → Live) : ∀ (m : Nat) (l : Live),
    Nat.repeat f (m + 1) l = Nat.repeat f m (f l)
  | 0, _ => rfl
  | m + 1, l => by
    show f (Nat.repeat f (m + 1) l) = f (Nat.repeat f m (f l))
    rw [repeat_succ' f m l]

theorem drain (xs done : List Q) :
    let r := Nat.repeat endedCleanly xs.length
      { queue := xs, held := false, running := true, started := done }
    r.started = done ++ xs ∧ r.queue = [] ∧ r.held = false := by
  induction xs generalizing done with
  | nil => simp [Nat.repeat]
  | cons y ys ih =>
    simp only [List.length_cons]
    rw [repeat_succ']
    have := ih (done ++ [y])
    simpa [endedCleanly] using this

/-- DR-056.c6: resume runs the requests in order: with every run ending cleanly, the requests
start one after another exactly as they were queued. -/
@[dr_claim "DR-056.c6"]
theorem resume_runs_in_order (saved : List Q) :
    (Nat.repeat endedCleanly saved.length (resume (reopen saved))).started = saved := by
  cases saved with
  | nil => rfl
  | cons q rest =>
    have hr : resume (reopen (q :: rest)) =
        { queue := rest, held := false, running := true, started := [q] } := by
      simp [reopen, resume]
    rw [hr, List.length_cons]
    show (endedCleanly (Nat.repeat endedCleanly rest.length _)).started = _
    obtain ⟨h1, h2, _⟩ := drain rest [q]
    simp only [endedCleanly, h2]
    simpa using h1

/-- What `close_session` calls: it takes the session off the desk and stops its processes;
it neither saves the queue nor deletes the file. -/
def closeSessionCalls : List String :=
  ["_deny_pending", "session.close", "_open_session", "_broadcast_state"]

/-- DR-056.c7: closing keeps the saved queue (nothing in `close_session` touches the queue or
the file), and reopening brings it back held. -/
@[dr_claim "DR-056.c7"]
theorem close_keeps_queue (saved : List Q) (h : saved ≠ []) :
    "_keep_queue" ∉ closeSessionCalls ∧ "keep_queue" ∉ closeSessionCalls ∧
    "delete" ∉ closeSessionCalls ∧ (reopen saved).held = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp [reopen, h]⟩

/-- A store: each file holds one record and its queue. -/
abbrev Files := List (String × List Q)

/-- `FileSessionStore.delete`: unlink the session's file. -/
@[py_mirror "logic.persistence.FileSessionStore.delete" "gui.bridge.SessionBridge.delete_session"]
def delete (fs : Files) (id : String) : Files :=
  fs.filter (fun f => Store.safeId f.1 != Store.safeId id)

def loadQueue (fs : Files) (id : String) : Option (List Q) :=
  (fs.find? (fun f => Store.safeId f.1 == Store.safeId id)).map (·.2)

/-- DR-056.c8: deleting the session deletes its queue with it: nothing is left to load. -/
@[dr_claim "DR-056.c8"]
theorem delete_takes_queue (fs : Files) (id : String) : loadQueue (delete fs id) id = none := by
  simp only [loadQueue, delete, Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx; simp at hx; simp [hx.2]

/-- `SessionBridge.delete_session` before GHSA-h38m-xqhp-7jx9: the open-session guard compared
the raw id, so an id naming the same file (`x.` for open `x`) passed it. -/
def deleteBefore (openIds : List String) (fs : Files) (id : String) : Except Nat Files :=
  if openIds.contains id then .error 409 else .ok (delete fs id)

/-- ASCII case folding (`str.casefold` on what `_safe_id` leaves, in the ASCII model). -/
def foldS (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- `same_session_file`: `_safe_id` of both, compared case-folded (one file on a
case-insensitive file system). -/
@[py_mirror "logic.persistence.same_session_file"]
def sameFile (a b : String) : Bool := foldS (Store.safeId a) == foldS (Store.safeId b)

/-- `SessionBridge.delete_session` (with `_open_on_file(cautious=True)`): refused with 409 when
any open session's id may name the same file as `id`, else the store's delete. The Python guard
also refuses when the file's own record names an open session, which only refuses more; that
clause is not modelled, so what is proved of this guard holds of the Python one. -/
@[py_mirror "gui.bridge.SessionBridge._open_on_file"]
def deleteGuarded (openIds : List String) (fs : Files) (id : String) : Except Nat Files :=
  if openIds.any (fun o => sameFile o id) then .error 409 else .ok (delete fs id)

/-- Before the fix (untagged): deleting `x.` while `x` is open removed `x`'s file. -/
theorem lookalike_deletes_open_file_before :
    (deleteBefore ["20261202-101010-abcdef"] [("20261202-101010-abcdef", [])]
      "20261202-101010-abcdef.").toOption = some [] := by decide +kernel

/-- A delete that is not refused leaves every open session's stored entry as it was: whatever the
id, what each open session would load (its queue, in this model of the store) is unchanged
(GHSA-h38m-xqhp-7jx9). The store here is case-sensitive; the guard compares case-folded, so it
refuses at least as often as a case-insensitive file system needs. -/
theorem delete_keeps_open_files (openIds : List String) (fs fs' : Files) (id : String)
    (h : deleteGuarded openIds fs id = .ok fs') :
    ∀ o ∈ openIds, loadQueue fs' o = loadQueue fs o := by
  unfold deleteGuarded at h
  split at h
  · cases h
  · rename_i hany
    cases h
    intro o ho
    have hne : Store.safeId o ≠ Store.safeId id := by
      intro heq
      apply hany
      exact List.any_eq_true.mpr ⟨o, ho, by simp [sameFile, heq]⟩
    unfold loadQueue delete
    congr 1
    induction fs with
    | nil => rfl
    | cons f rest ih =>
      by_cases hf : Store.safeId f.1 = Store.safeId id
      · have hq : (Store.safeId f.1 == Store.safeId o) = false := by
          simp only [beq_eq_false_iff_ne]; rw [hf]; exact fun e => hne e.symm
        rw [List.filter_cons, List.find?_cons, hq]
        simp only [hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, hf, not_false_eq_true, ↓reduceIte,
          List.find?_cons]
        split <;> simp_all

example : (deleteGuarded ["20261202-101010-abcdef"] [("20261202-101010-abcdef", [])]
    "20261202-101010-abcdef.").toOption = none := by decide +kernel

example : (deleteGuarded ["20261202-101010-abcdef"] [("20261202-101010-abcdef", [])]
    "20261202-101010-ABCDEF").toOption = none := by decide +kernel

end AutoSE.Session.Queue
