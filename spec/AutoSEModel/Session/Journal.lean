/-
The change journal and the undo built on it (DR-024, DR-061):

* `ChangeJournal.observe` / `record` / `_read` / `revert` / `_revert_one` / `from_changes`
  (`src/logic/common/changes.py`);
* `Session.undo_last_change` / `undo_file` / `_later_change` / `_last_changing_turn`
  (`src/logic/session.py`);
* the dashboard's `/api/undo` dispatch (`server._undo`, `SessionBridge.undo` / `undo_file`).

Abstractions. A file's content is `Option Bytes` (`None`: the file does not exist), and bytes
are a `List Nat`, so nothing about text decoding enters. The workspace is a function from a
display path to its content; `Workspace.resolve`/`display` are taken as the identity on display
paths (an escaping path is never recorded, so it never reaches undo). Reading and writing
always succeed (`OSError` branches are not modelled). The `tool` field is left out: nothing
decides on it.
-/
import AutoSEModel.Trace

namespace AutoSE.Session.Journal

abbrev Bytes := List Nat
abbrev Path := String
/-- `None` is a file that does not exist. -/
abbrev Content := Option Bytes

structure FileChange where
  path : Path
  before : Content
  after : Content
  restorable : Bool := true
  reason : String := ""
  /-- `edited_outside`: something other than the file tools changed the file between two of
  the run's writes to it (#14). -/
  editedOutside : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `_too_large_reason()` with the default 2 MiB cap. -/
def tooLargeReason : String := "it is larger than the 2048 KiB AutoSE keeps for undo"

structure Journal where
  changes : List FileChange := []
  overflowed : Nat := 0
  maxFiles : Nat := 500
  /-- `_past_cap_origin`: for a file past the cap whose first snapshot was held, what it said
  before the turn. The Python keeps a SHA-256 digest; the model keeps the content, so digest
  collisions are not modelled. -/
  pastCapOrigin : List (Path × Content) := []
  deriving DecidableEq, Repr

def Journal.find? (j : Journal) (p : Path) : Option FileChange := j.changes.find? (·.path == p)

/-- Re-assigning a key of a Python dict keeps its position. -/
def setAt (cs : List FileChange) (c : FileChange) : List FileChange :=
  cs.map (fun x => if x.path == c.path then c else x)

def delAt (cs : List FileChange) (p : Path) : List FileChange := cs.filter (·.path != p)

/-- `_past_file_cap_reason()`: why a file past the journal's file cap is not restorable. -/
def pastCapReason (n : Nat) : String :=
  s!"it came after the {n} files AutoSE keeps for undo in one turn"

/-- The change recorded for a file past the cap: no content held, not restorable (#51). -/
def pastCapChange (path : Path) (n : Nat) : FileChange :=
  ⟨path, none, none, false, pastCapReason n, false⟩

/-- `ChangeJournal.record`. -/
@[py_mirror "logic.common.changes.ChangeJournal.record"]
def record (j : Journal) (path : Path) (before after : Content) (restorable : Bool) : Journal :=
  match j.find? path with
  | none =>
    if before == after && restorable then j
    else if j.changes.length - j.overflowed ≥ j.maxFiles then
      { j with changes := j.changes ++ [pastCapChange path j.maxFiles],
               overflowed := j.overflowed + 1,
               pastCapOrigin := if restorable then j.pastCapOrigin ++ [(path, before)]
                 else j.pastCapOrigin }
    else
      let c : FileChange := ⟨path, before, after, restorable,
        if restorable then "" else tooLargeReason, false⟩
      { j with changes := j.changes ++ [c] }
  | some e =>
    -- A file past the cap holds no content whatever it is written to next, and leaves the
    -- journal only when a held write puts it back to what it said before the turn.
    if !e.restorable && e.reason == pastCapReason j.maxFiles then
      if restorable && j.pastCapOrigin.lookup path == some after then
        { j with changes := delAt j.changes path, overflowed := j.overflowed - 1,
                 pastCapOrigin := j.pastCapOrigin.filter (·.1 != path) }
      else j
    else
    let comb := e.restorable && restorable
    if e.before == after && comb then { j with changes := delAt j.changes path }
    else
      -- The file should still hold what the journal last recorded; if not, it was edited in
      -- between, and that sticks to the change.
      let out := e.editedOutside || (comb && e.after != before)
      let c : FileChange := ⟨path, e.before, after, comb,
        if comb then "" else tooLargeReason, out⟩
      { j with changes := setAt j.changes c }

/-- A snapshot: the content, and whether it was held (`_read`'s `(content, held)`). -/
structure Snap where
  content : Content
  held : Bool
  deriving DecidableEq, Repr

/-- `_read`: an absent file is held as `None`; one past the cap is not held. -/
@[py_mirror "logic.common.changes.ChangeJournal._read"]
def snapshot (cap : Nat) (c : Content) : Snap :=
  match c with
  | none => ⟨none, true⟩
  | some b => if b.length > cap then ⟨none, false⟩ else ⟨some b, true⟩

inductive HandlerResult where
  /-- The handler returned a string starting with `Error:`. -/
  | error
  | ok
  deriving DecidableEq, Repr

/-- `observe(handler)(path, …)`: snapshot, call, snapshot, record unless refused. -/
@[py_mirror "logic.common.changes.ChangeJournal.observe"]
def observe (j : Journal) (path : Path) (before : Snap) (res : HandlerResult) (after : Snap) :
    Journal :=
  if path == "" then j
  else match res with
    | .error => j
    | .ok => record j path before.content after.content (before.held && after.held)

/-! ### Revert -/

abbrev FS := Path → Content

def FS.set (fs : FS) (p : Path) (c : Content) : FS := fun q => if q == p then c else fs q

def changedSince : String := "it has changed since AutoSE wrote it"
def defaultTooLarge : String := "its contents were too large to keep for undo"
/-- `CHANGED_DURING_RUN`. -/
def changedDuringRun : String :=
  "it was also changed outside AutoSE's file tools during the run, " ++
  "and putting it back would lose that change"

/-- `_revert_one`: `.error why` is a skip, `.ok fs'` a restore. -/
@[py_mirror "logic.common.changes.ChangeJournal._revert_one"]
def revertOne (c : FileChange) (fs : FS) : Except String FS :=
  if !c.restorable then .error (if c.reason == "" then defaultTooLarge else c.reason)
  else if c.editedOutside then .error changedDuringRun
  else if fs c.path != c.after then .error changedSince
  else .ok (fs.set c.path c.before)

structure Report where
  restored : List Path := []
  skipped : List (Path × String) := []
  deriving DecidableEq, Repr

/-- `RevertReport.complete`. -/
def Report.complete (r : Report) : Bool := !r.restored.isEmpty && r.skipped.isEmpty

def revertLoop : List FileChange → FS → Report → Report × FS
  | [], fs, r => (r, fs)
  | c :: cs, fs, r =>
    match revertOne c fs with
    | .ok fs' => revertLoop cs fs' { r with restored := r.restored ++ [c.path] }
    | .error why => revertLoop cs fs { r with skipped := r.skipped ++ [(c.path, why)] }

/-- `revert()`: newest first; restored changes leave the journal, skipped ones stay. -/
@[py_mirror "logic.common.changes.ChangeJournal.revert"]
def revert (j : Journal) (fs : FS) : Report × FS × Journal :=
  let (r, fs') := revertLoop j.changes.reverse fs {}
  (r, fs', if r.restored.isEmpty then j
    else { j with changes := j.changes.filter (fun c => !(r.restored.contains c.path)) })

/-- `from_changes`: a journal holding exactly the changes carried on a turn. -/
@[py_mirror "logic.common.changes.ChangeJournal.from_changes"]
def fromChanges (cs : List FileChange) : Journal := { changes := cs }

/-! ### Lemmas -/

theorem find_append_none {cs : List FileChange} {p : Path} {c : FileChange}
    (h : cs.find? (·.path == p) = none) (hc : c.path = p) :
    (cs ++ [c]).find? (·.path == p) = some c := by
  rw [List.find?_append, h]; simp [hc]

theorem find_setAt {cs : List FileChange} {p : Path} {c e : FileChange}
    (h : cs.find? (·.path == p) = some e) (hc : c.path = p) :
    (setAt cs c).find? (·.path == p) = some c := by
  induction cs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [setAt, List.map_cons, List.find?_cons] at h ⊢
    by_cases hx : x.path = p
    · simp [hx, hc]
    · have hx' : (x.path == c.path) = false := by simp [hc, hx]
      have hx'' : (x.path == p) = false := by simp [hx]
      rw [hx''] at h
      simp only [hx', Bool.false_eq_true, ↓reduceIte, hx'']
      exact ih h

theorem find_delAt (cs : List FileChange) (p : Path) :
    (delAt cs p).find? (·.path == p) = none := by
  rw [List.find?_eq_none]; intro x hx; simp [delAt] at hx; simp [hx.2]

theorem length_setAt (cs : List FileChange) (c : FileChange) :
    (setAt cs c).length = cs.length := by simp [setAt]

theorem length_delAt_lt {cs : List FileChange} {p : Path} {e : FileChange}
    (h : cs.find? (·.path == p) = some e) : (delAt cs p).length < cs.length := by
  unfold delAt
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨e, List.mem_of_find?_eq_some h, by have := List.find?_some h; simpa using this⟩

/-! ### DR-024 -/

/-- DR-024.c1: the pair is kept as bytes, and an undo writes the `before` bytes back exactly,
whatever they are (no decoding happens anywhere on the path). -/
@[dr_claim "DR-024.c1"]
theorem bytes_restored_exactly (j : Journal) (p : Path) (b a : Bytes) (hp : p ≠ "")
    (hne : b ≠ a) (hfresh : j.find? p = none) (hroom : j.changes.length < j.maxFiles)
    (fs : FS) (hnow : fs p = some a) :
    let j' := observe j p ⟨some b, true⟩ .ok ⟨some a, true⟩
    j'.find? p = some ⟨p, some b, some a, true, "", false⟩ ∧
    ∃ fs', revertOne ⟨p, some b, some a, true, "", false⟩ fs = .ok fs' ∧ fs' p = some b := by
  have hp' : (p == "") = false := by simp [hp]
  have hlt : ¬ j.changes.length - j.overflowed ≥ j.maxFiles := by omega
  refine ⟨?_, ?_⟩
  · simp only [observe, hp', record, hfresh, Bool.false_eq_true, ↓reduceIte, hlt, Bool.and_true]
    have : (some b == some a) = false := by simp [hne]
    simp only [this, Bool.false_eq_true, ↓reduceIte, Journal.find?]
    exact find_append_none hfresh rfl
  · refine ⟨fs.set p (some b), ?_, by simp [FS.set]⟩
    simp [revertOne, hnow]

theorem record_fresh (j : Journal) (p : Path) (b a : Content) (r : Bool)
    (hfresh : j.find? p = none) (hroom : j.changes.length < j.maxFiles)
    (hch : (b == a && r) = false) :
    record j p b a r = { j with changes := j.changes ++
      [{ path := p, before := b, after := a, restorable := r,
         reason := if r then "" else tooLargeReason }] } := by
  have hlt : ¬ j.changes.length - j.overflowed ≥ j.maxFiles := by omega
  unfold record; rw [hfresh]; simp only [hlt, hch]; rfl

theorem accepted_recorded (j : Journal) (p : Path) (b a : Snap) (hp : p ≠ "")
    (hne : b.content ≠ a.content) (hfresh : j.find? p = none)
    (hroom : j.changes.length < j.maxFiles) :
    ((observe j p b .ok a).find? p).isSome := by
  have hp' : (p == "") = false := by simp [hp]
  have hb : (b.content == a.content && (b.held && a.held)) = false := by simp [hne]
  simp only [observe, hp', Bool.false_eq_true, ↓reduceIte]
  rw [record_fresh j p _ _ _ hfresh hroom hb]
  simp only [Journal.find?]
  rw [find_append_none hfresh rfl]; rfl

/-- DR-024.c2: a refused call (an `Error:` result) leaves the journal as it was, while an
accepted one that changed the file is recorded. -/
@[dr_claim "DR-024.c2"]
theorem refusal_not_recorded (j : Journal) (p : Path) (b a : Snap) :
    observe j p b .error a = j ∧
    (p ≠ "" → b.content ≠ a.content → j.find? p = none → j.changes.length < j.maxFiles →
      ((observe j p b .ok a).find? p).isSome) := by
  refine ⟨by unfold observe; split <;> rfl, fun hp hne hf hr => accepted_recorded j p b a hp hne hf hr⟩

/-- Successive accepted writes of one file, each starting where the last ended, with every
snapshot held: `c₀ → c₁ → … → cₙ`. -/
def chain (j : Journal) (p : Path) : Content → List Content → Journal
  | _, [] => j
  | cur, next :: rest => chain (record j p cur next true) p next rest

/-- The invariant of a chain started at `c₀` and currently at `cur`. -/
def ChainInv (c₀ : Content) (p : Path) (j : Journal) (cur : Content) : Prop :=
  (cur = c₀ ∧ j.find? p = none ∧ j.changes.length < j.maxFiles) ∨
  (cur ≠ c₀ ∧ j.find? p = some ⟨p, c₀, cur, true, "", false⟩ ∧ j.changes.length ≤ j.maxFiles)

theorem chain_step (c₀ : Content) (p : Path) (j : Journal) (cur next : Content)
    (h : ChainInv c₀ p j cur) : ChainInv c₀ p (record j p cur next true) next := by
  unfold ChainInv
  rcases h with ⟨hc, hn, hl⟩ | ⟨hc, hs, hl⟩
  · subst hc
    have hlt : ¬ j.changes.length - j.overflowed ≥ j.maxFiles := by omega
    by_cases he : next = cur
    · subst he
      have hrec : record j p next next true = j := by simp [record, hn]
      rw [hrec]; exact Or.inl ⟨rfl, hn, hl⟩
    · have hb : (cur == next) = false := by simp; exact fun h => he h.symm
      have hrec : record j p cur next true =
          { j with changes := j.changes ++ [⟨p, cur, next, true, "", false⟩] } := by
        simp [record, hn, hlt, hb]
      rw [hrec]
      refine Or.inr ⟨he, find_append_none hn rfl, ?_⟩
      simp; omega
  · simp only [Journal.find?] at hs
    by_cases he : next = c₀
    · subst he
      have hrec : record j p cur next true = { j with changes := delAt j.changes p } := by
        simp [record, Journal.find?, hs]
      rw [hrec]
      exact Or.inl ⟨rfl, find_delAt _ _, Nat.lt_of_lt_of_le (length_delAt_lt hs) hl⟩
    · have hb : (c₀ == next) = false := by simp; exact fun h => he h.symm
      have hrec : record j p cur next true =
          { j with changes := setAt j.changes ⟨p, c₀, next, true, "", false⟩ } := by
        simp [record, Journal.find?, hs, hb]
      rw [hrec]
      exact Or.inr ⟨he, find_setAt hs rfl, by simp only [length_setAt]; exact hl⟩

theorem chain_inv (c₀ : Content) (p : Path) :
    ∀ (rest : List Content) (j : Journal) (cur : Content), ChainInv c₀ p j cur →
      ChainInv c₀ p (chain j p cur rest) (rest.getLast?.getD cur)
  | [], j, cur, h => by simpa [chain] using h
  | next :: rest, j, cur, h => by
    rw [show (next :: rest).getLast?.getD cur = rest.getLast?.getD next by
      simp [List.getLast?_cons]]
    exact chain_inv c₀ p rest _ next (chain_step c₀ p j cur next h)

/-- DR-024.c4: any number of edits to one file coalesce into one change whose `before` is the
content when the turn started and whose `after` is the current content. -/
@[dr_claim "DR-024.c4"]
theorem edits_coalesce (j : Journal) (p : Path) (c₀ : Content) (rest : List Content)
    (hn : j.find? p = none) (hl : j.changes.length < j.maxFiles)
    (hend : rest.getLast?.getD c₀ ≠ c₀) :
    (chain j p c₀ rest).find? p = some ⟨p, c₀, rest.getLast?.getD c₀, true, "", false⟩ := by
  rcases chain_inv c₀ p rest j c₀ (Or.inl ⟨rfl, hn, hl⟩) with ⟨h, _⟩ | ⟨_, h, _⟩
  · exact absurd h hend
  · exact h

/-- …and a file edited back to where it started leaves no change, *when every snapshot was
held*. -/
theorem back_to_start_leaves_nothing (j : Journal) (p : Path) (c₀ : Content)
    (rest : List Content) (hn : j.find? p = none) (hl : j.changes.length < j.maxFiles)
    (hend : rest.getLast?.getD c₀ = c₀) : (chain j p c₀ rest).find? p = none := by
  rcases chain_inv c₀ p rest j c₀ (Or.inl ⟨rfl, hn, hl⟩) with ⟨_, h, _⟩ | ⟨h, _⟩
  · exact h
  · exact absurd hend h

/-- A write that finds the file no longer holding what the journal last recorded (or that
coalesces onto a change already marked) leaves a change that is marked, or not restorable. -/
theorem record_marks_mid_turn_edit (j : Journal) (p : Path) (e : FileChange) (b a : Content)
    (r : Bool) (he : j.find? p = some e)
    (hmid : e.editedOutside = true ∨ e.after ≠ b)
    (c : FileChange) (hc : (record j p b a r).find? p = some c) :
    c.editedOutside = true ∨ c.restorable = false := by
  simp only [Journal.find?] at he hc
  unfold record at hc
  simp only [Journal.find?, he] at hc
  split at hc
  · -- A file past the cap: dropped when put back, else the journal is unchanged, so `c` is
    -- `e`, which is unrestorable.
    rename_i hcap
    split at hc
    · rw [find_delAt] at hc; cases hc
    rw [he] at hc; cases hc
    right; revert hcap; cases e.restorable <;> simp
  split at hc
  · rw [find_delAt] at hc; cases hc
  · rw [find_setAt he rfl] at hc
    cases hc
    rcases hmid with h | h3
    · simp [h]
    · have : (e.after != b) = true := by simpa using h3
      cases e.restorable <;> cases r <;> simp [this]

/-- …and undo skips such a change, saying why: it never puts `before` back over the edit. -/
theorem revertOne_skips_marked (c : FileChange) (fs : FS)
    (h : c.editedOutside = true ∨ c.restorable = false) :
    revertOne c fs = .error (if c.restorable then changedDuringRun
      else if c.reason == "" then defaultTooLarge else c.reason) := by
  rcases h with h | h <;> cases hr : c.restorable <;> simp_all [revertOne]

/-- DR-024.c7 and c13 (#14): within one turn the agent writes X→Y, the person edits Y→U, and
the agent edits U→Z. The journal still shows the change X→Z, but undo skips it with its reason
and leaves Z in place. Before the fix it restored X, erasing U. -/
@[dr_claim "DR-024.c7" "DR-024.c13"]
theorem mid_turn_edit_not_overwritten (j : Journal) (p : Path) (e : FileChange)
    (b a : Content) (r : Bool) (he : j.find? p = some e)
    (hmid : e.editedOutside = true ∨ e.after ≠ b)
    (c : FileChange) (hc : (record j p b a r).find? p = some c) (fs : FS) :
    ∃ why, revertOne c fs = .error why ∧ (c.restorable = true → why = changedDuringRun) := by
  have hm := record_marks_mid_turn_edit j p e b a r he hmid c hc
  refine ⟨_, revertOne_skips_marked c fs hm, fun hr => by simp [hr]⟩

/-- The issue's witness, run through `observe` and `revert`. -/
example :
    let j1 := observe {} "u" ⟨some [1], true⟩ .ok ⟨some [2], true⟩
    let j2 := observe j1 "u" ⟨some [3], true⟩ .ok ⟨some [4], true⟩
    let fs : FS := fun p => if p == "u" then some [4] else none
    let (r, fs', _) := revert j2 fs
    j2.find? "u" = some ⟨"u", some [1], some [4], true, "", true⟩ ∧
    r.skipped = [("u", changedDuringRun)] ∧ fs' "u" = some [4] := by
  decide +kernel

/-- DR-024.c5: "A file edited back to exactly where it started leaves no change at all." A
file over the snapshot cap (here 4 bytes, `ABCDEFGH`) edited away and back to exactly its
original bytes still leaves a change, recorded as unrestorable and, since neither side is
held, with `before = None`: it reads as a file the turn *created*. -/
@[dr_refutes "DR-024.c5" 50]
theorem oversize_round_trip_leaves_change :
    let big := [65, 66, 67, 68, 69, 70, 71, 72]
    let other := [90, 90, 90, 90, 90, 90, 90, 90]
    let j1 := observe {} "big.txt" (snapshot 4 (some big)) .ok (snapshot 4 (some other))
    let j2 := observe j1 "big.txt" (snapshot 4 (some other)) .ok (snapshot 4 (some big))
    j2.find? "big.txt" = some ⟨"big.txt", none, none, false, tooLargeReason, false⟩ := by
  decide +kernel

theorem revertLoop_mono : ∀ (cs : List FileChange) (fs : FS) (r : Report),
    (∀ q, q ∈ r.restored → q ∈ (revertLoop cs fs r).1.restored) ∧
    (∀ q, q ∈ r.skipped.map Prod.fst → q ∈ (revertLoop cs fs r).1.skipped.map Prod.fst)
  | [], _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | y :: ys, fs, r => by
    rcases hy : revertOne y fs with why | fs'
    · simp only [revertLoop, hy]
      have := revertLoop_mono ys fs { r with skipped := r.skipped ++ [(y.path, why)] }
      exact ⟨fun q h => this.1 q h, fun q h => this.2 q (by simp at h ⊢; exact Or.inl h)⟩
    · simp only [revertLoop, hy]
      have := revertLoop_mono ys fs' { r with restored := r.restored ++ [y.path] }
      exact ⟨fun q h => this.1 q (by simp [h]), fun q h => this.2 q h⟩

/-- One revert pass sorts every change into restored or skipped. -/
theorem revertLoop_partition : ∀ (cs : List FileChange) (fs : FS) (r : Report),
    ∀ c ∈ cs, c.path ∈ (revertLoop cs fs r).1.restored ∨
      c.path ∈ (revertLoop cs fs r).1.skipped.map Prod.fst
  | [], _, _, c, hc => by simp at hc
  | x :: xs, fs, r, c, hc => by
    simp only [List.mem_cons] at hc
    rcases hx : revertOne x fs with why | fs'
    · simp only [revertLoop, hx]
      rcases hc with rfl | hc
      · right; exact (revertLoop_mono xs fs _).2 _ (by simp)
      · exact revertLoop_partition xs _ _ c hc
    · simp only [revertLoop, hx]
      rcases hc with rfl | hc
      · left; exact (revertLoop_mono xs fs' _).1 _ (by simp)
      · exact revertLoop_partition xs _ _ c hc

/-- DR-024.c8: a partial revert keeps exactly what it did not restore, and everything it keeps
was reported skipped, so the next attempt retries only those. -/
@[dr_claim "DR-024.c8"]
theorem partial_revert_keeps_only_skipped (j : Journal) (fs : FS) :
    let (r, _, j') := revert j fs
    (∀ c ∈ j'.changes, c.path ∈ r.skipped.map Prod.fst ∨ c.path ∉ r.restored → c ∈ j.changes) ∧
    (∀ c ∈ j'.changes, c.path ∉ r.restored) ∧
    (∀ c ∈ j.changes, c.path ∉ r.restored → c ∈ j'.changes) ∧
    (∀ c ∈ j'.changes, c.path ∈ r.skipped.map Prod.fst) := by
  simp only [revert]
  have part := revertLoop_partition j.changes.reverse fs {}
  generalize revertLoop j.changes.reverse fs {} = res at part ⊢
  obtain ⟨r, fs'⟩ := res
  simp only
  split
  · rename_i hr
    have hr' : r.restored = [] := by simpa using hr
    refine ⟨fun c hc _ => hc, fun c _ => by simp [hr'], fun c hc _ => hc, fun c hc => ?_⟩
    rcases part c (List.mem_reverse.mpr hc) with h | h
    · simp [hr'] at h
    · exact h
  · refine ⟨fun c hc _ => (List.mem_filter.mp hc).1, fun c hc => ?_, fun c hc hn => ?_,
      fun c hc => ?_⟩
    · have := (List.mem_filter.mp hc).2; simpa using this
    · exact List.mem_filter.mpr ⟨hc, by simpa using hn⟩
    · have h1 := List.mem_filter.mp hc
      rcases part c (List.mem_reverse.mpr h1.1) with h | h
      · have := h1.2; simp at this; exact absurd h this
      · exact h

/-- DR-024.c9: what undo does depends only on the changes carried on the turn: a journal
rebuilt from them reverts exactly as the live one would. -/
@[dr_claim "DR-024.c9"]
theorem rebuilt_journal_reverts_alike (j : Journal) (fs : FS) :
    (revert (fromChanges j.changes) fs).1 = (revert j fs).1 ∧
    (revert (fromChanges j.changes) fs).2.1 = (revert j fs).2.1 ∧
    (revert (fromChanges j.changes) fs).2.2.changes = (revert j fs).2.2.changes := by
  unfold revert fromChanges
  refine ⟨rfl, rfl, ?_⟩
  by_cases h : (revertLoop j.changes.reverse fs {}).1.restored.isEmpty = true <;> simp [h]

/-- Every change a journal holds is reported by the next revert, restored or skipped; an
unrestorable one is always skipped, so the report cannot be complete. -/
theorem revertLoop_skips_unrestorable : ∀ (cs : List FileChange) (fs : FS) (r : Report),
    (∃ c ∈ cs, c.restorable = false) → (revertLoop cs fs r).1.skipped ≠ []
  | [], _, _, ⟨_, hc, _⟩ => by simp at hc
  | x :: xs, fs, r, ⟨c, hc, hr⟩ => by
    rcases hx : revertOne x fs with why | fs'
    · simp only [revertLoop, hx]
      intro h
      have := (revertLoop_mono xs fs { r with skipped := r.skipped ++ [(x.path, why)] }).2
        x.path (by simp)
      rw [h] at this; simp at this
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [revertOne, hr] at hx
      · simp only [revertLoop, hx]
        exact revertLoop_skips_unrestorable xs fs' _ ⟨c, hc, hr⟩

theorem lookup_append_new {l : List (Path × Content)} {p : Path} {b : Content}
    (h : l.lookup p = none) : (l ++ [(p, b)]).lookup p = some b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : p = k
    · subst hk; simp [List.lookup] at h
    · have hk' : (p == k) = false := by simp [hk]
      simp only [List.lookup, hk', List.cons_append] at h ⊢
      exact ih h

/-- The 500-files half of DR-024.c12 (#51): a real change to a new file when the journal is
already at its cap is recorded with no content held and marked not restorable; a later write
leaves it so, unless it is a held write that puts the file back to what it held before the
turn, which leaves no change at all (DR-024.c5, as within the cap); and any undo of the journal
skips it, so undo never calls itself complete. `horig` (no stale origin for the path) holds of
every journal `record` builds, by inspection rather than by a proved invariant: an origin is
added and removed together with its change, `revert` never removes an unrestorable change, and
`fromChanges` starts with none. -/
theorem past_file_cap_change (j : Journal) (p : Path) (b a : Content)
    (ok : Bool) (hnew : j.find? p = none) (horig : j.pastCapOrigin.lookup p = none)
    (hcap : j.changes.length - j.overflowed ≥ j.maxFiles) (hchange : (b == a && ok) = false) :
    let j' := record j p b a ok
    j'.find? p = some (pastCapChange p j.maxFiles) ∧
    (∀ b' a' ok', (ok && ok' && a' == b) = false → record j' p b' a' ok' = j') ∧
    (∀ b', ok = true → (record j' p b' b true).find? p = none) ∧
    (∀ fs, (revert j' fs).1.complete = false) := by
  have hrec : record j p b a ok =
      ⟨j.changes ++ [pastCapChange p j.maxFiles], j.overflowed + 1, j.maxFiles,
        if ok then j.pastCapOrigin ++ [(p, b)] else j.pastCapOrigin⟩ := by
    unfold record; rw [hnew]; simp only [hchange, Bool.false_eq_true, ↓reduceIte, hcap]
  have hfind : (record j p b a ok).find? p = some (pastCapChange p j.maxFiles) := by
    rw [hrec]; exact find_append_none hnew rfl
  refine ⟨hfind, fun b' a' ok' hno => ?_, fun b' hok => ?_, fun fs => ?_⟩
  · rw [hrec] at hfind ⊢
    unfold record; rw [hfind]
    clear hrec hfind
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pastCapChange, Bool.not_false,
        beq_self_eq_true, Bool.and_self, horig]
      cases ok' <;> simp
    | true =>
      simp only [↓reduceIte, pastCapChange, Bool.not_false, beq_self_eq_true, Bool.and_self,
        lookup_append_new horig]
      have hne : (ok' && (some b == some a')) = false := by
        cases ok' <;> simp at hno ⊢; exact fun h => hno h.symm
      rw [hne]; rfl
  · subst hok
    rw [hrec] at hfind ⊢
    unfold record; rw [hfind]
    simp only [pastCapChange, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      lookup_append_new horig]
    simp [Journal.find?, find_delAt]
  · have hmem : pastCapChange p j.maxFiles ∈ (record j p b a ok).changes :=
      List.mem_of_find?_eq_some hfind
    have := revertLoop_skips_unrestorable (record j p b a ok).changes.reverse fs {}
      ⟨_, List.mem_reverse.mpr hmem, rfl⟩
    simp only [revert, Report.complete]
    simp [this]

/-- DR-024.c12: "Snapshots are capped (2 MiB per file, 500 files per turn). A file past the cap
is still *reported* as changed and explicitly marked not restorable, rather than being silently
held or silently dropped". First conjunct: past the file cap (`past_file_cap_change`). Second:
past the size cap, an accepted write whose snapshots are both too large is recorded, with
neither side held, not restorable and with its reason. -/
@[dr_claim "DR-024.c12"]
theorem past_file_cap_reported_not_restorable :
    (∀ (j : Journal) (p : Path) (b a : Content) (ok : Bool), j.find? p = none →
      j.pastCapOrigin.lookup p = none →
      j.changes.length - j.overflowed ≥ j.maxFiles → (b == a && ok) = false →
      let j' := record j p b a ok
      j'.find? p = some (pastCapChange p j.maxFiles) ∧
      (∀ b' a' ok', (ok && ok' && a' == b) = false → record j' p b' a' ok' = j') ∧
      (∀ fs, (revert j' fs).1.complete = false)) ∧
    (∀ (j : Journal) (p : Path) (cap : Nat) (b a : Bytes), p ≠ "" → j.find? p = none →
      j.changes.length < j.maxFiles → b.length > cap → a.length > cap →
      (observe j p (snapshot cap (some b)) .ok (snapshot cap (some a))).find? p =
        some ⟨p, none, none, false, tooLargeReason, false⟩) := by
  refine ⟨fun j p b a ok hn ho hc hch => ?_, fun j p cap b a hp hn hroom hb ha => ?_⟩
  · have h := past_file_cap_change j p b a ok hn ho hc hch
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · have hp' : (p == "") = false := by simp [hp]
    simp only [observe, hp', Bool.false_eq_true, ↓reduceIte, snapshot, hb, ha, Bool.and_self]
    rw [record_fresh j p none none false hn hroom (by simp)]
    exact find_append_none hn rfl

/-- The old witness of #51, now: with the cap at one file, the second file the turn writes is
in the journal, unrestorable, and undo is not complete while that file keeps the turn's bytes. -/
theorem overflow_now_reported :
    let j1 := observe { maxFiles := 1 } "a" ⟨some [1], true⟩ .ok ⟨some [2], true⟩
    let j2 := observe j1 "b" ⟨some [3], true⟩ .ok ⟨some [4], true⟩
    let fs : FS := fun p => if p == "a" then some [2] else if p == "b" then some [4] else none
    let (r, fs', _) := revert j2 fs
    j2.find? "b" = some (pastCapChange "b" 1) ∧ j2.overflowed = 1 ∧ r.complete = false ∧
      fs' "b" = some [4] := by
  decide +kernel

/-- A snapshot past the per-file cap is not held, so the change is recorded unrestorable with
its reason (the 2 MiB half of DR-024.c12, which does hold). -/
theorem oversize_marked_unrestorable (cap : Nat) (b : Bytes) (h : b.length > cap) :
    snapshot cap (some b) = ⟨none, false⟩ := by simp [snapshot, h]

/-! ### DR-024.c3: what is journalled (a fact table checked against the source) -/

/-- `track_changes`'s default `tools`, and the `tools=` arguments its callers pass (none). -/
@[py_mirror "logic.common.changes.track_changes"]
def trackedTools : List String := ["write_file", "edit_file"]

def trackChangesCallerOverrides : List (List String) := []

/-- Every place a `FileChange` is constructed. -/
def fileChangeConstructors : List String :=
  ["logic.common.changes.ChangeJournal.record", "logic.persistence._change_from_dict"]

/-- DR-024.c3: only `write_file` and `edit_file` are wrapped, no caller widens that, and a
`FileChange` is made only by the journal's `record` (or read back from a stored session), so a
shell command's writes never become one. -/
@[dr_claim "DR-024.c3"]
theorem shell_writes_not_journalled :
    "run_command" ∉ trackedTools ∧ trackChangesCallerOverrides = [] ∧
    fileChangeConstructors.all (fun s => s == "logic.common.changes.ChangeJournal.record" ||
      s == "logic.persistence._change_from_dict") := by decide +kernel

/-! ### Opting into edit approval (DR-024.c10) -/

/-- `APPROVAL_REQUIRED_TOOLS`. -/
def approvalRequired : List String := ["run_command", "web_search", "fetch_url"]
/-- `EDIT_APPROVAL_TOOLS`. -/
def editApproval : List String := ["write_file", "edit_file"]

/-- `ApprovalPolicy.resolve`: `including_edits()` when the workspace asks, else `default()`.
A policy is an immutable value (a frozen dataclass over a `frozenset`). -/
@[py_mirror "logic.common.approval.ApprovalPolicy.resolve"
  "logic.common.approval.ApprovalPolicy.including_edits"]
def resolvePolicy (requireEditApproval : Bool) : List String :=
  if requireEditApproval then approvalRequired ++ editApproval else approvalRequired

/-- `ApprovalPolicy.gates_edits`. -/
@[py_mirror "logic.common.approval.ApprovalPolicy.gates_edits"]
def gatesEdits (tools : List String) : Bool := editApproval.any tools.contains

/-- Number of places `session.py` assigns `self._approval_policy` (only `__init__`). -/
def policyAssignments : Nat := 1

/-- Sessions in one process, each built with its workspace's flag: each gets its own policy. -/
@[py_mirror "logic.session.Session.approval_policy"]
def policies (flags : List Bool) : List (List String) := flags.map resolvePolicy

/-- DR-024.c10: a workspace that sets `require_edit_approval` gets `write_file`/`edit_file`
added to its gate, and another session in the same process keeps the default posture: each
session's policy is a value fixed from its own flag, assigned once. -/
@[dr_claim "DR-024.c10"]
theorem edit_approval_per_session (flags : List Bool) (i : Nat) (b : Bool)
    (h : flags[i]? = some b) :
    (policies flags)[i]? = some (resolvePolicy b) ∧
    gatesEdits (resolvePolicy true) = true ∧ gatesEdits (resolvePolicy false) = false ∧
    (∀ t ∈ approvalRequired, t ∈ resolvePolicy true) ∧ policyAssignments = 1 := by
  refine ⟨by simp [policies, h], by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-! ### DR-061: one file of one run -/

structure TurnR where
  changes : List FileChange := []
  undone : List FileChange := []
  deriving DecidableEq, Repr, Inhabited

/-- What a one-file undo did. -/
inductive UndoFile where
  /-- `LookupError`: no such run, or it never wrote the path. -/
  | lookupError
  | skipped (path : Path) (why : String)
  /-- Restored: the new turn list, the workspace, whether the session was saved, and
  `changes_reverted`'s `(restored path, turn index)`. -/
  | restored (turns : List TurnR) (fs : FS) (saved : Bool) (event : Path × Nat)

def holds (turns : List TurnR) (p : Path) (i : Nat) : Bool :=
  match turns[i]? with
  | some r => r.changes.any (·.path == p)
  | none => false

/-- `_later_change`: the newest later run whose record still holds a change to `p`. -/
@[py_mirror "logic.session.Session._later_change"]
def laterChange (turns : List TurnR) (t : Nat) (p : Path) : Option Nat :=
  ((List.range turns.length).reverse.filter (fun i => t < i)).find? (holds turns p)

def laterReason (n : Nat) : String :=
  "run " ++ toString (n + 1) ++ " changed it afterwards; undo run " ++ toString (n + 1) ++
    "'s change to it first"

def moved (r : TurnR) (p : Path) (c : FileChange) : TurnR :=
  { r with changes := r.changes.filter (·.path != p), undone := r.undone ++ [c] }

/-- `Session.undo_file(turn, path)` (a negative `turn` is a `LookupError` too; see
`apiUndo`). -/
@[py_mirror "logic.session.Session.undo_file"]
def undoFile (turns : List TurnR) (t : Nat) (p : Path) (fs : FS) : UndoFile :=
  match turns[t]? with
  | none => .lookupError
  | some r =>
    match r.changes.find? (·.path == p) with
    | none => if r.undone.any (·.path == p) then .skipped p "it has already been undone"
              else .lookupError
    | some c =>
      match laterChange turns t p with
      | some n => .skipped p (laterReason n)
      | none =>
        match revert (fromChanges [c]) fs with
        | (rep, fs', _) =>
          if rep.restored.isEmpty then
            .skipped p (match rep.skipped with | (_, why) :: _ => why | [] => changedSince)
          else .restored (turns.set t (moved r p c)) fs' true (p, t)

theorem undoFile_eq (turns : List TurnR) (t : Nat) (p : Path) (fs : FS) (r : TurnR)
    (c : FileChange) (hr : turns[t]? = some r) (hc : r.changes.find? (·.path == p) = some c)
    (hl : laterChange turns t p = none) :
    undoFile turns t p fs = match revertOne c fs with
      | .ok fs' => .restored (turns.set t (moved r p c)) fs' true (p, t)
      | .error why => .skipped p why := by
  rcases h : revertOne c fs with why | fs' <;>
    simp [undoFile, hr, hc, hl, revert, fromChanges, revertLoop, h]

theorem revertOne_ok {c : FileChange} {fs fs' : FS} (h : revertOne c fs = .ok fs') :
    fs' = fs.set c.path c.before ∧ fs c.path = c.after ∧ c.restorable = true := by
  unfold revertOne at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h3
        injection h with h
        simp at h1 h3
        exact ⟨h.symm, h3, h1⟩

/-- DR-024.c6: undo writes a file back only when it holds exactly what the journal last
recorded for it. -/
@[dr_claim "DR-024.c6"]
theorem revert_only_own_content {c : FileChange} {fs fs' : FS} (h : revertOne c fs = .ok fs') :
    fs c.path = c.after := (revertOne_ok h).2.1

theorem path_of_find {cs : List FileChange} {p : Path} {c : FileChange}
    (h : cs.find? (·.path == p) = some c) : c.path = p := by
  have := List.find?_some h; simpa using this

/-- DR-061.c1: the file gets its content from before the run (removed when the run created
it, back when it deleted it), and no other file is touched. -/
@[dr_claim "DR-061.c1"]
theorem undo_one_file_restores_only_it (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) :
    ∀ ts fs' s e, undoFile turns t p fs = .restored ts fs' s e →
      fs' p = c.before ∧ ∀ q, q ≠ p → fs' q = fs q := by
  intro ts fs' s e h
  have hp := path_of_find hc
  cases hl : laterChange turns t p with
  | some n => simp [undoFile, hr, hc, hl] at h
  | none =>
    rw [undoFile_eq turns t p fs r c hr hc hl] at h
    rcases hrv : revertOne c fs with why | fs''
    · rw [hrv] at h; cases h
    · rw [hrv] at h
      simp only [UndoFile.restored.injEq] at h
      obtain ⟨_, rfl, _, _⟩ := h
      obtain ⟨rfl, _, _⟩ := revertOne_ok hrv
      exact ⟨by simp [FS.set, hp], fun q hq => by simp [FS.set, hp, hq]⟩

/-- DR-061.c2: a file that no longer holds what the run wrote is not written, and the reason
is given. -/
@[dr_claim "DR-061.c2"]
theorem undo_one_file_needs_own_bytes (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) (hres : c.restorable = true)
    (hcur : fs p ≠ c.after) :
    ∃ why, why ≠ "" ∧ undoFile turns t p fs = .skipped p why := by
  have hp := path_of_find hc
  cases hl : laterChange turns t p with
  | some n =>
    refine ⟨laterReason n, fun h => ?_, by simp [undoFile, hr, hc, hl]⟩
    have := congrArg String.length h
    simp [laterReason] at this
  | none =>
    rw [undoFile_eq turns t p fs r c hr hc hl]
    cases hE : c.editedOutside
    · have : revertOne c fs = .error changedSince := by
        simp [revertOne, hres, hE, hp, hcur]
      exact ⟨changedSince, by decide, by rw [this]⟩
    · have : revertOne c fs = .error changedDuringRun := by simp [revertOne, hres, hE]
      exact ⟨changedDuringRun, by decide +kernel, by rw [this]⟩

/-- DR-061.c9 (#14): a change marked as edited during its run is refused with that reason,
even when the file still holds exactly what the run wrote. -/
@[dr_claim "DR-061.c9"]
theorem undo_one_file_refuses_marked (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) (hres : c.restorable = true)
    (hm : c.editedOutside = true) (hl : laterChange turns t p = none) :
    undoFile turns t p fs = .skipped p changedDuringRun := by
  rw [undoFile_eq turns t p fs r c hr hc hl]
  have : revertOne c fs = .error changedDuringRun := by simp [revertOne, hres, hm]
  rw [this]

/-- DR-061.c3 and c4: a later run whose record still holds a change to the file comes first,
the reason names it, and this holds whatever bytes the file has now. -/
@[dr_claim "DR-061.c3" "DR-061.c4"]
theorem later_run_comes_first (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (n : Nat) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c)
    (hl : laterChange turns t p = some n) :
    undoFile turns t p fs = .skipped p (laterReason n) ∧ t < n ∧ holds turns p n = true := by
  refine ⟨by simp [undoFile, hr, hc, hl], ?_⟩
  have := List.find?_some hl
  have hm := List.mem_of_find?_eq_some hl
  simp only [List.mem_filter, decide_eq_true_eq] at hm
  exact ⟨hm.2, this⟩

/-- DR-061.c5: a change whose content was not kept is refused with the reason it carries. -/
@[dr_claim "DR-061.c5"]
theorem unkept_refused_with_its_reason (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) (hres : c.restorable = false)
    (hreason : c.reason ≠ "") (hl : laterChange turns t p = none) :
    undoFile turns t p fs = .skipped p c.reason := by
  rw [undoFile_eq turns t p fs r c hr hc hl]
  simp [revertOne, hres, hreason]

/-- DR-061.c6: the change moves from `changes` to `undone`, the session is saved, and
`changes_reverted` names the one path and the run's index. -/
@[dr_claim "DR-061.c6"]
theorem undone_moves_and_saves (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) :
    ∀ ts fs' s e, undoFile turns t p fs = .restored ts fs' s e →
      ts[t]? = some { r with changes := r.changes.filter (·.path != p),
                             undone := r.undone ++ [c] } ∧ s = true ∧ e = (p, t) := by
  intro ts fs' s e h
  have ht : t < turns.length := (List.getElem?_eq_some_iff.mp hr).1
  cases hl : laterChange turns t p with
  | some n => simp [undoFile, hr, hc, hl] at h
  | none =>
    rw [undoFile_eq turns t p fs r c hr hc hl] at h
    rcases hrv : revertOne c fs with why | fs''
    · rw [hrv] at h; cases h
    · rw [hrv] at h
      simp only [UndoFile.restored.injEq] at h
      obtain ⟨rfl, _, rfl, rfl⟩ := h
      exact ⟨List.getElem?_set_self ht, rfl, rfl⟩

/-! ### Whole-run undo -/

/-- `_last_changing_turn`: the newest turn that still holds a change. -/
@[py_mirror "logic.session.Session._last_changing_turn"]
def lastChanging (turns : List TurnR) : Option TurnR :=
  turns.reverse.find? (fun r => !r.changes.isEmpty)

/-- `undo_last_change`: revert that turn's `changes` (never its `undone`) and move what was
restored to `undone`. `none` when nothing is left to undo. -/
@[py_mirror "logic.session.Session.undo_last_change"]
def undoLast (turns : List TurnR) (fs : FS) : Option (Report × FS × TurnR) :=
  match lastChanging turns with
  | none => none
  | some r =>
    match revert (fromChanges r.changes) fs with
    | (rep, fs', _) =>
      some (rep, fs', { r with
        changes := r.changes.filter (fun c => !rep.restored.contains c.path),
        undone := r.undone ++ r.changes.filter (fun c => rep.restored.contains c.path) })

/-- DR-061.c7: the whole-run undo picks the newest run that still has `changes`, so a run
whose files were all undone one by one (its `changes` now empty) is passed over, and what it
reverts is that run's `changes` alone. -/
@[dr_claim "DR-061.c7"]
theorem whole_undo_passes_undone (turns : List TurnR) (r : TurnR)
    (h : lastChanging turns = some r) :
    r.changes ≠ [] ∧ (∃ older later, turns = older ++ r :: later ∧
      ∀ x ∈ later, x.changes = []) ∧
    ∀ fs rep fs' r', undoLast turns fs = some (rep, fs', r') →
      rep = (revert (fromChanges r.changes) fs).1 := by
  have h' := h
  unfold lastChanging at h'
  rw [List.find?_eq_some_iff_append] at h'
  obtain ⟨hp, as, bs, heq, hbefore⟩ := h'
  refine ⟨by simpa using hp, ⟨bs.reverse, as.reverse, ?_, ?_⟩, ?_⟩
  · have := congrArg List.reverse heq
    simpa using this
  · intro x hx
    have := hbefore x (List.mem_reverse.mp hx)
    simpa using this
  · intro fs rep fs' r' hu
    simp only [undoLast, h, Option.some.injEq, Prod.mk.injEq] at hu
    exact hu.1.symm

/-- The reason a one-file undo gave for refusing, if it refused (`UndoFile` holds a workspace
function, so it has no decidable equality of its own). -/
def UndoFile.skipReason : UndoFile → Option String
  | .skipped _ why => some why
  | _ => none

/-- DR-061.c10: "(\"run 3 changed it afterwards; undo run 3's change to it first\"), since
undoing that change first is what makes this one possible". Not when that change cannot be
undone. With the snapshot cap at 2 bytes standing in for 2 MiB: run 1 edits `todo.txt` and
`notes.txt` (`[1]` to `[2]`), run 2 grows `notes.txt` past the cap, so its change is held
unrestorable. A one-file undo of run 1's `notes.txt` is refused and told to undo run 2's
change first; a one-file undo of run 2's change is refused as too large; and the whole-run
undo picks run 2, skips `notes.txt`, restores nothing and leaves both run 2 and the workspace
exactly as they were, so every later `/undo` does the same and never reaches run 1's
`todo.txt`. Found while fixing #51. -/
@[dr_refutes "DR-061.c10" 102]
theorem unrestorable_later_change_blocks_forever :
    let run1 := observe (observe {} "todo.txt" (snapshot 2 (some [1])) .ok (snapshot 2 (some [2])))
      "notes.txt" (snapshot 2 (some [1])) .ok (snapshot 2 (some [2]))
    let run2 := observe {} "notes.txt" (snapshot 2 (some [2])) .ok (snapshot 2 (some [2, 9, 9]))
    let turns : List TurnR := [{ changes := run1.changes }, { changes := run2.changes }]
    let fs : FS := fun p =>
      if p == "todo.txt" then some [2] else if p == "notes.txt" then some [2, 9, 9] else none
    (undoFile turns 0 "notes.txt" fs).skipReason = some (laterReason 1) ∧
    (undoFile turns 1 "notes.txt" fs).skipReason = some tooLargeReason ∧
    lastChanging turns = some { changes := run2.changes } ∧
    (undoLast turns fs).map (fun (rep, _, r) => (rep, r)) =
      some ({ skipped := [("notes.txt", tooLargeReason)] }, { changes := run2.changes }) ∧
    (undoLast turns fs).map (fun (_, fs', _) => (fs' "todo.txt", fs' "notes.txt")) =
      some (fs "todo.txt", fs "notes.txt") := by
  decide +kernel

/-! ### `/api/undo` (DR-061.c8) -/

/-- The JSON `turn` field: absent, an integer (not a bool), or anything else. -/
inductive TurnArg where
  | absent | int (n : Int) | other
  deriving DecidableEq, Repr

/-- The JSON `path` field: absent, a string (blank or not), or anything else. -/
inductive PathArg where
  | absent | str (blank : Bool) | other
  deriving DecidableEq, Repr

/-- What the session's undo returned, as the bridge sees it. -/
inductive SessionUndo where
  | lookupError | skipped (why : String) | restored
  deriving DecidableEq, Repr

/-- `server._undo` → `SessionBridge.undo` / `undo_file`: the HTTP status, and the reason a
409 carries. `wholeUndone` is whether `undo_last_change` found anything. -/
@[py_mirror "gui.server.DashboardHandler._undo" "gui.bridge.SessionBridge.undo"
  "gui.bridge.SessionBridge.undo_file" "gui.bridge.SessionBridge._require_nothing_running"]
def apiUndo (turn : TurnArg) (path : PathArg) (anyRunning : Bool) (wholeUndone : Bool)
    (one : SessionUndo) : Nat × Option String :=
  match turn, path with
  | .absent, .absent =>
    if anyRunning then (409, none) else if wholeUndone then (200, none) else (409, none)
  | .int _, .str false =>
    if anyRunning then (409, none)
    else match one with
      | .lookupError => (404, none)
      | .skipped why => (409, some why)
      | .restored => (200, none)
  | _, _ => (400, none)

/-- DR-061.c8: neither field undoes the last run; both undo that file (409 with the reason
when it cannot be put back, 404 when the run or file is not there); one without the other is
a 400; and nothing is undone while any session is running. -/
@[dr_claim "DR-061.c8"]
theorem api_undo_statuses (n : Int) (why : String) (w : Bool) (one : SessionUndo) :
    (apiUndo .absent .absent false true one).1 = 200 ∧
    apiUndo (.int n) (.str false) false w (.skipped why) = (409, some why) ∧
    (apiUndo (.int n) (.str false) false w .lookupError).1 = 404 ∧
    (apiUndo (.int n) (.str false) false w .restored).1 = 200 ∧
    (apiUndo (.int n) .absent false w one).1 = 400 ∧
    (apiUndo .absent (.str false) false w one).1 = 400 ∧
    (∀ t p, (t = .absent ∧ p = .absent ∨ (∃ k, t = .int k) ∧ p = .str false) →
      (apiUndo t p true w one).1 = 409) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro t p (⟨rfl, rfl⟩ | ⟨⟨k, rfl⟩, rfl⟩) <;> rfl

end AutoSE.Session.Journal
