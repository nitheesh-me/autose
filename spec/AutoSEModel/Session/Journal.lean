/-
The change journal and the undo built on it (DR-024, DR-061):

* `ChangeJournal.observe` / `record` / `_read` / `revert` / `_revert_one` / `from_changes`
  (`src/logic/common/changes.py`);
* `Session.undo_last_change` / `undo_file` / `_later_change` / `_blocker` / `_later_reason` /
  `_turn_to_undo` / `_passed_over` (`src/logic/session.py`), and `never_restorable`;
* the dashboard's `/api/undo` dispatch (`server._undo`, `SessionBridge.undo` / `undo_file`).

Abstractions. A file's content is `Option Bytes` (`None`: the file does not exist), and bytes
are a `List Nat`, so nothing about text decoding enters. The workspace is a function from a
display path to its content; `Workspace.resolve`/`display` are taken as the identity on display
paths (an escaping path is never recorded, so it never reaches undo). Reading and writing
always succeed (`OSError` branches are not modelled). The `tool` field is left out: nothing
decides on it. A side's fingerprint (`fingerprint`: the size and SHA-256 of the content) is
modelled by the content itself, so hash collisions are not modelled.
-/
import AutoSEModel.Trace

namespace AutoSE.Session.Journal

abbrev Bytes := List Nat
abbrev Path := String
/-- `None` is a file that does not exist. -/
abbrev Content := Option Bytes

/-- A side's fingerprint (`fingerprint`, #101, #50): `none` is `""`, not known; `some none` is
`ABSENT`, a file that did not exist; `some (some b)` is the size and SHA-256 of `b`. -/
abbrev Print := Option Content

structure FileChange where
  path : Path
  before : Content
  after : Content
  restorable : Bool := true
  reason : String := ""
  /-- `edited_outside`: something other than the file tools changed the file between two of
  the run's writes to it (#14). -/
  editedOutside : Bool := false
  /-- `before_print` and `after_print`: kept on a change that is not restorable, so it still
  knows its kind and whether the file was put back. -/
  beforePrint : Print := none
  afterPrint : Print := none
  deriving DecidableEq, Repr, Inhabited

/-- A side's fingerprint from its content alone: unknown for a side neither held nor there. -/
def knownPrint (c : Content) (held : Bool) : Print :=
  match c with
  | some b => some (some b)
  | none => if held then some none else none

/-- `_side_print(content, print, held)`: from the content when it is held, else the fingerprint
kept, else `ABSENT` for a held side and unknown for one that was not. -/
@[py_mirror "logic.common.changes._side_print"]
def orKnown (p : Print) (c : Content) (held : Bool) : Print :=
  match c with
  | some b => some (some b)
  | none => match p with
    | some x => some x
    | none => if held then some none else none

@[simp] theorem knownPrint_held (c : Content) : knownPrint c true = some c := by
  cases c <;> rfl

@[simp] theorem orKnown_none (c : Content) (h : Bool) : orKnown none c h = knownPrint c h := by
  cases c <;> rfl

/-- `FileChange.original`: the fingerprint of the file before the change. -/
@[py_mirror "logic.common.changes.FileChange.original"]
def FileChange.original (c : FileChange) : Print := orKnown c.beforePrint c.before c.restorable

/-- `FileChange.result`: the fingerprint of the file after the change. -/
@[py_mirror "logic.common.changes.FileChange.result"]
def FileChange.result (c : FileChange) : Print := orKnown c.afterPrint c.after c.restorable

/-- `_existed`: content held, or a fingerprint that is neither unknown nor `ABSENT`. -/
def existed (c : Content) (p : Print) : Bool :=
  c.isSome || match p with | some (some _) => true | _ => false

/-- `FileChange.kind`, as the journal records it. -/
def FileChange.kind (c : FileChange) : String :=
  if !existed c.before c.beforePrint then "created"
  else if !existed c.after c.afterPrint then "deleted" else "modified"

/-- `FileChange.kind` before #101: from the halves alone. -/
def FileChange.kindBefore (c : FileChange) : String :=
  if c.before.isNone then "created" else if c.after.isNone then "deleted" else "modified"

/-- `_too_large_reason()` with the default 2 MiB cap. -/
def tooLargeReason : String := "it is larger than the 2048 KiB AutoSE keeps for undo"

structure Journal where
  changes : List FileChange := []
  overflowed : Nat := 0
  maxFiles : Nat := 500
  deriving DecidableEq, Repr

def Journal.find? (j : Journal) (p : Path) : Option FileChange := j.changes.find? (·.path == p)

/-- Re-assigning a key of a Python dict keeps its position. -/
def setAt (cs : List FileChange) (c : FileChange) : List FileChange :=
  cs.map (fun x => if x.path == c.path then c else x)

def delAt (cs : List FileChange) (p : Path) : List FileChange := cs.filter (·.path != p)

/-- `_past_file_cap_reason()`: why a file past the journal's file cap is not restorable. -/
def pastCapReason (n : Nat) : String :=
  s!"it came after the {n} files AutoSE keeps for undo in one turn"

/-- The change recorded for a file past the cap: no content held, not restorable (#51), with
the fingerprint of each side (#101). -/
def pastCapChange (path : Path) (n : Nat) (bp ap : Print) : FileChange :=
  ⟨path, none, none, false, pastCapReason n, false, bp, ap⟩

/-- `_past_file_cap`. -/
def isPastCap (j : Journal) (e : FileChange) : Bool := !e.restorable && e.reason == pastCapReason j.maxFiles

/-- `ChangeJournal.record`, with its `before_print` and `after_print` arguments. -/
@[py_mirror "logic.common.changes.ChangeJournal.record"]
def recordP (j : Journal) (path : Path) (before after : Content) (restorable : Bool)
    (bp ap : Print) : Journal :=
  let hb := orKnown bp before restorable
  let ha := orKnown ap after restorable
  match j.find? path with
  | none =>
    -- A call that changed nothing is not a change, whether or not its content was held.
    if hb.isSome && hb == ha then j
    else if j.changes.length - j.overflowed ≥ j.maxFiles then
      { j with changes := j.changes ++ [pastCapChange path j.maxFiles hb ha],
               overflowed := j.overflowed + 1 }
    else
      let c : FileChange := ⟨path, before, after, restorable,
        if restorable then "" else tooLargeReason, false,
        if restorable then none else hb, if restorable then none else ha⟩
      { j with changes := j.changes ++ [c] }
  | some e =>
    -- Back to exactly where it started, held or not: no net change remains (#50).
    if e.original.isSome && e.original == ha then
      { j with changes := delAt j.changes path,
               overflowed := if isPastCap j e then j.overflowed - 1 else j.overflowed }
    -- A file past the file cap holds no content whatever it is written to next; it only learns
    -- what the file now is.
    else if isPastCap j e then { j with changes := setAt j.changes { e with afterPrint := ha } }
    else
    let comb := e.restorable && restorable
    -- The file should still hold what the journal last recorded; if not, it was edited in
    -- between, and that sticks to the change.
    let out := e.editedOutside || (comb && e.after != before)
    let c : FileChange := ⟨path, e.before, after, comb,
      if comb then "" else tooLargeReason, out,
      if comb then none else e.original, if comb then none else ha⟩
    { j with changes := setAt j.changes c }

/-- `ChangeJournal.record` called without fingerprints: they are worked out from the content. -/
def record (j : Journal) (path : Path) (before after : Content) (restorable : Bool) : Journal :=
  recordP j path before after restorable none none

/-- `ChangeJournal.record` before #50, untagged, past the size cap only (the file-cap branch,
which the witness below never reaches, is left out): a change was dropped as no net change only
when every snapshot was held. -/
def recordBefore (j : Journal) (path : Path) (before after : Content) (restorable : Bool) :
    Journal :=
  match j.find? path with
  | none =>
    if before == after && restorable then j
    else { j with changes := j.changes ++ [⟨path, before, after, restorable,
      if restorable then "" else tooLargeReason, false, none, none⟩] }
  | some e =>
    let comb := e.restorable && restorable
    if e.before == after && comb then { j with changes := delAt j.changes path }
    else
      let out := e.editedOutside || (comb && e.after != before)
      { j with changes := setAt j.changes ⟨path, e.before, after, comb,
        if comb then "" else tooLargeReason, out, none, none⟩ }

/-- A snapshot: the content, whether it was held, and its fingerprint (`_snapshot`'s
`(content, held, fingerprint)`). -/
structure Snap where
  content : Content
  held : Bool
  print : Print
  deriving DecidableEq, Repr

/-- `_snapshot` over `_read` and `file_fingerprint`: an absent file is held as `None`; one past
the cap is not held, but its fingerprint is taken. -/
@[py_mirror "logic.common.changes.ChangeJournal._read" "logic.common.changes.ChangeJournal._snapshot"
  "logic.common.changes.file_fingerprint" "logic.common.changes.fingerprint"]
def snapshot (cap : Nat) (c : Content) : Snap :=
  match c with
  | none => ⟨none, true, some none⟩
  | some b => if b.length > cap then ⟨none, false, some (some b)⟩ else ⟨some b, true, some (some b)⟩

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
    | .ok => recordP j path before.content after.content (before.held && after.held)
        before.print after.print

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

/-- `never_restorable`: why undo can never put the change back, whatever the file holds now
(#102); `none` when it could, if the file still holds what the run wrote. -/
@[py_mirror "logic.common.changes.never_restorable"]
def neverRestorable (c : FileChange) : Option String :=
  if !c.restorable then some (if c.reason == "" then defaultTooLarge else c.reason)
  else if c.editedOutside then some changedDuringRun
  else none

/-- `_revert_one` starts with `never_restorable`: such a change is always skipped with its
reason. -/
theorem revertOne_never {c : FileChange} {why : String} (h : neverRestorable c = some why)
    (fs : FS) : revertOne c fs = .error why := by
  unfold neverRestorable at h
  unfold revertOne
  split at h
  · cases h; simp_all
  · split at h
    · cases h; simp_all
    · cases h

/-- A change `never_restorable` lets through is held and clean. -/
theorem neverRestorable_none {c : FileChange} (h : neverRestorable c = none) :
    c.restorable = true ∧ c.editedOutside = false := by
  unfold neverRestorable at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 h2; simp at h1 h2; exact ⟨h1, h2⟩

structure Report where
  restored : List Path := []
  skipped : List (Path × String) := []
  deriving DecidableEq, Repr

/-- `RevertReport.complete`. -/
@[py_mirror "logic.common.changes.RevertReport.complete"]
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

theorem path_of_find? {cs : List FileChange} {p : Path} {e : FileChange}
    (h : cs.find? (·.path == p) = some e) : e.path = p := by
  have := List.find?_some h; simpa using this

/-- DR-024.c1: the pair is kept as bytes, and an undo writes the `before` bytes back exactly,
whatever they are (no decoding happens anywhere on the path). -/
@[dr_claim "DR-024.c1"]
theorem bytes_restored_exactly (j : Journal) (p : Path) (b a : Bytes) (hp : p ≠ "")
    (hne : b ≠ a) (hfresh : j.find? p = none) (hroom : j.changes.length < j.maxFiles)
    (fs : FS) (hnow : fs p = some a) :
    let j' := observe j p ⟨some b, true, some (some b)⟩ .ok ⟨some a, true, some (some a)⟩
    j'.find? p = some ⟨p, some b, some a, true, "", false, none, none⟩ ∧
    ∃ fs', revertOne ⟨p, some b, some a, true, "", false, none, none⟩ fs = .ok fs' ∧
      fs' p = some b := by
  have hp' : (p == "") = false := by simp [hp]
  have hlt : ¬ j.changes.length - j.overflowed ≥ j.maxFiles := by omega
  refine ⟨?_, ?_⟩
  · simp only [observe, hp', recordP, hfresh, Bool.false_eq_true, ↓reduceIte, hlt,
      Bool.and_true, orKnown]
    have : (some (some b) == some (some a)) = false := by simp [hne]
    simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Journal.find?]
    exact find_append_none hfresh rfl
  · refine ⟨fs.set p (some b), ?_, by simp [FS.set]⟩
    simp [revertOne, hnow]

theorem recordP_fresh (j : Journal) (p : Path) (b a : Content) (r : Bool) (bp ap : Print)
    (hfresh : j.find? p = none) (hroom : j.changes.length - j.overflowed < j.maxFiles)
    (hch : ((orKnown bp b r).isSome && orKnown bp b r == orKnown ap a r) = false) :
    recordP j p b a r bp ap = { j with changes := j.changes ++
      [⟨p, b, a, r, if r then "" else tooLargeReason, false,
        if r then none else orKnown bp b r, if r then none else orKnown ap a r⟩] } := by
  have hlt : ¬ j.changes.length - j.overflowed ≥ j.maxFiles := by omega
  unfold recordP; rw [hfresh]; simp only [hch, hlt, Bool.false_eq_true, ↓reduceIte]

theorem snapshot_print (cap : Nat) (c : Content) : (snapshot cap c).print = some c := by
  cases c with
  | none => rfl
  | some b => simp only [snapshot]; split <;> rfl

theorem snapshot_held (cap : Nat) (c : Content) (h : (snapshot cap c).held = true) :
    (snapshot cap c).content = c := by
  cases c with
  | none => rfl
  | some b => by_cases hb : b.length > cap <;> simp [snapshot, hb] at h ⊢

/-- Whether or not `_read` held it, a snapshot's side is the file's content. -/
@[simp] theorem snapshot_side (cap : Nat) (c : Content) (h : Bool) :
    orKnown (snapshot cap c).print (snapshot cap c).content h = some c := by
  cases c with
  | none => rfl
  | some b => by_cases hb : b.length > cap <;> simp [snapshot, hb, orKnown]

@[simp] theorem orKnown_snapshot (cap : Nat) (c : Content) (h : Bool) :
    orKnown (some c) (snapshot cap c).content h = some c := by
  have := snapshot_side cap c h; rwa [snapshot_print] at this

theorem accepted_recorded (j : Journal) (p : Path) (cap : Nat) (b a : Content) (hp : p ≠ "")
    (hne : b ≠ a) (hfresh : j.find? p = none) (hroom : j.changes.length < j.maxFiles) :
    ((observe j p (snapshot cap b) .ok (snapshot cap a)).find? p).isSome := by
  have hp' : (p == "") = false := by simp [hp]
  simp only [observe, hp', Bool.false_eq_true, ↓reduceIte, snapshot_print]
  rw [recordP_fresh j p _ _ _ _ _ hfresh (by omega) (by simp only [orKnown_snapshot]; simp [hne])]
  simp only [Journal.find?]
  rw [find_append_none hfresh rfl]; rfl

/-- DR-024.c2: a refused call (an `Error:` result) leaves the journal as it was, while an
accepted one that changed the file is recorded: for snapshots `_read` takes of real content, and
for any snapshots at all, a side that could not be read (no content, unknown fingerprint)
included, unless both fingerprints are known and equal. -/
@[dr_claim "DR-024.c2"]
theorem refusal_not_recorded (j : Journal) (p : Path) (sb sa : Snap) (cap : Nat) (b a : Content) :
    observe j p sb .error sa = j ∧
    (p ≠ "" → b ≠ a → j.find? p = none → j.changes.length < j.maxFiles →
      ((observe j p (snapshot cap b) .ok (snapshot cap a)).find? p).isSome) ∧
    (p ≠ "" → j.find? p = none → j.changes.length < j.maxFiles →
      ((orKnown sb.print sb.content (sb.held && sa.held)).isSome &&
        orKnown sb.print sb.content (sb.held && sa.held) ==
          orKnown sa.print sa.content (sb.held && sa.held)) = false →
      ((observe j p sb .ok sa).find? p).isSome) := by
  refine ⟨by unfold observe; split <;> rfl,
    fun hp hne hf hr => accepted_recorded j p cap b a hp hne hf hr, fun hp hf hr hch => ?_⟩
  have hp' : (p == "") = false := by simp [hp]
  simp only [observe, hp', Bool.false_eq_true, ↓reduceIte]
  rw [recordP_fresh j p _ _ _ _ _ hf (by omega) hch]
  simp only [Journal.find?]
  rw [find_append_none hf rfl]; rfl

/-- Successive accepted writes of one file, each starting where the last ended, with every
snapshot held: `c₀ → c₁ → … → cₙ`. -/
def chain (j : Journal) (p : Path) : Content → List Content → Journal
  | _, [] => j
  | cur, next :: rest => chain (record j p cur next true) p next rest

/-- The invariant of a chain started at `c₀` and currently at `cur`. -/
def ChainInv (c₀ : Content) (p : Path) (j : Journal) (cur : Content) : Prop :=
  (cur = c₀ ∧ j.find? p = none ∧ j.changes.length < j.maxFiles) ∨
  (cur ≠ c₀ ∧ j.find? p = some ⟨p, c₀, cur, true, "", false, none, none⟩ ∧
    j.changes.length ≤ j.maxFiles)

theorem chain_step (c₀ : Content) (p : Path) (j : Journal) (cur next : Content)
    (h : ChainInv c₀ p j cur) : ChainInv c₀ p (record j p cur next true) next := by
  unfold ChainInv
  rcases h with ⟨hc, hn, hl⟩ | ⟨hc, hs, hl⟩
  · subst hc
    by_cases he : next = cur
    · subst he
      have hrec : record j p next next true = j := by simp [record, recordP, hn]
      rw [hrec]; exact Or.inl ⟨rfl, hn, hl⟩
    · have hrec : record j p cur next true =
          { j with changes := j.changes ++ [⟨p, cur, next, true, "", false, none, none⟩] } := by
        unfold record
        rw [recordP_fresh j p cur next true none none hn (by omega)
          (by simp; exact fun h => he h.symm)]
        rfl
      rw [hrec]
      refine Or.inr ⟨he, find_append_none hn rfl, ?_⟩
      simp; omega
  · simp only [Journal.find?] at hs
    by_cases he : next = c₀
    · subst he
      have hrec : record j p cur next true = { j with changes := delAt j.changes p } := by
        simp [record, recordP, Journal.find?, hs, FileChange.original, isPastCap]
      rw [hrec]
      exact Or.inl ⟨rfl, find_delAt _ _, Nat.lt_of_lt_of_le (length_delAt_lt hs) hl⟩
    · have hrec : record j p cur next true =
          { j with changes := setAt j.changes ⟨p, c₀, next, true, "", false, none, none⟩ } := by
        have hb : ¬ c₀ = next := fun h => he h.symm
        simp [record, recordP, Journal.find?, hs, FileChange.original, isPastCap, hb]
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
    (chain j p c₀ rest).find? p =
      some ⟨p, c₀, rest.getLast?.getD c₀, true, "", false, none, none⟩ := by
  rcases chain_inv c₀ p rest j c₀ (Or.inl ⟨rfl, hn, hl⟩) with ⟨h, _⟩ | ⟨_, h, _⟩
  · exact absurd h hend
  · exact h

/-- …and a file edited back to where it started leaves no change, when every snapshot was
held. `back_to_start_leaves_nothing_past_the_cap` drops that condition. -/
theorem back_to_start_leaves_nothing (j : Journal) (p : Path) (c₀ : Content)
    (rest : List Content) (hn : j.find? p = none) (hl : j.changes.length < j.maxFiles)
    (hend : rest.getLast?.getD c₀ = c₀) : (chain j p c₀ rest).find? p = none := by
  rcases chain_inv c₀ p rest j c₀ (Or.inl ⟨rfl, hn, hl⟩) with ⟨_, h, _⟩ | ⟨h, _⟩
  · exact h
  · exact absurd hend h

/-- Successive accepted writes of one file through `observe`, each snapshot taken by `_read`
with snapshot cap `cap`, so any of them may be too large to hold: `c₀ → c₁ → … → cₙ`. -/
def chainS (j : Journal) (p : Path) (cap : Nat) : Content → List Content → Journal
  | _, [] => j
  | cur, next :: rest =>
    chainS (observe j p (snapshot cap cur) .ok (snapshot cap next)) p cap next rest

/-- The invariant of `chainS` started at `c₀` and now at `cur`: no change while the file says
what it said at the start, else one change that remembers the start. -/
def ChainSInv (c₀ : Content) (p : Path) (j : Journal) (cur : Content) : Prop :=
  (cur = c₀ ∧ j.find? p = none) ∨
  (cur ≠ c₀ ∧ ∃ e, j.find? p = some e ∧ e.original = some c₀ ∧
    (e.restorable = true → e.beforePrint = none))

theorem fresh_original (cap : Nat) (c : Content) (r : Bool)
    (hr : r = true → (snapshot cap c).held = true) :
    orKnown (if r then none else some c) (snapshot cap c).content r = some c := by
  cases c with
  | none => cases r <;> rfl
  | some b =>
    by_cases hb : b.length > cap
    · have : r = false := by cases r <;> simp_all [snapshot]
      subst this; simp [snapshot, hb, orKnown]
    · simp [snapshot, hb, orKnown]

theorem coalesce_original (e : FileChange) (comb : Bool)
    (h : comb = true → e.restorable = true ∧ e.beforePrint = none) :
    orKnown (if comb then none else e.original) e.before comb = e.original := by
  rcases e with ⟨_, before, _, r, _, _, bp, _⟩
  cases comb
  · cases before <;> simp only [FileChange.original, orKnown] <;> split <;> simp_all
  · obtain ⟨h1, h2⟩ := h rfl
    simp only at h1 h2; subst h1; subst h2
    cases before <;> rfl

theorem chainS_step (c₀ : Content) (p : Path) (cap : Nat) (hp : p ≠ "") (j : Journal)
    (cur next : Content) (h : ChainSInv c₀ p j cur) :
    ChainSInv c₀ p (observe j p (snapshot cap cur) .ok (snapshot cap next)) next := by
  have hp' : (p == "") = false := by simp [hp]
  unfold ChainSInv
  simp only [observe, hp', Bool.false_eq_true, ↓reduceIte]
  unfold recordP
  simp only [snapshot_side]
  rcases h with ⟨hc, hn⟩ | ⟨hc, e, hs, ho, hr⟩
  · subst hc
    simp only [Journal.find?] at hn
    simp only [Journal.find?, hn]
    by_cases he : next = cur
    · subst he
      left; simp only [Option.isSome_some, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact ⟨trivial, hn⟩
    · right
      refine ⟨he, ?_⟩
      have hne : (some cur == some next) = false := by simp; exact fun h => he h.symm
      simp only [Option.isSome_some, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨_, find_append_none hn rfl,
          by simp [FileChange.original, orKnown, pastCapChange], by simp [pastCapChange]⟩
      · refine ⟨_, find_append_none hn rfl, ?_, ?_⟩
        · simp only [FileChange.original]
          exact fresh_original cap cur _ (fun h => by simp at h; exact h.1)
        · intro hrr; simp at hrr ⊢; simp [hrr]
  · simp only [Journal.find?] at hs
    have hep := path_of_find? hs
    simp only [Journal.find?, hs]
    by_cases he : next = c₀
    · subst he
      simp only [ho, Option.isSome_some, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      left; exact ⟨by trivial, find_delAt _ _⟩
    · have hne : (some c₀ == some next) = false := by simp; exact fun h => he h.symm
      simp only [ho, Option.isSome_some, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      right; refine ⟨he, ?_⟩
      split
      · exact ⟨_, find_setAt hs hep, by simpa [FileChange.original] using ho,
          fun h' => by rename_i hpc; simp [isPastCap] at hpc; simp [hpc.1] at h'⟩
      · refine ⟨_, find_setAt hs rfl, ?_, ?_⟩
        · simp only [FileChange.original]
          rw [← ho]
          exact coalesce_original e _ (fun h => by
            simp at h; exact ⟨h.1, hr h.1⟩)
        · intro hrr; simp at hrr ⊢; simp [hrr]

theorem chainS_inv (c₀ : Content) (p : Path) (cap : Nat) (hp : p ≠ "") :
    ∀ (rest : List Content) (j : Journal) (cur : Content), ChainSInv c₀ p j cur →
      ChainSInv c₀ p (chainS j p cap cur rest) (rest.getLast?.getD cur)
  | [], j, cur, h => by simpa [chainS] using h
  | next :: rest, j, cur, h => by
    rw [show (next :: rest).getLast?.getD cur = rest.getLast?.getD next by
      simp [List.getLast?_cons]]
    exact chainS_inv c₀ p cap hp rest _ next (chainS_step c₀ p cap hp j cur next h)

/-- DR-024.c5: "A file edited back to exactly where it started leaves no change at all." Any
run of accepted writes to one file that ends where it started leaves no change for it, whatever
the snapshot cap, so whether or not any snapshot was held, and whether or not the file is past
the file cap (#50). The fingerprints of both sides decide, not the content. -/
@[dr_claim "DR-024.c5"]
theorem back_to_start_leaves_nothing_past_the_cap (j : Journal) (p : Path) (cap : Nat)
    (hp : p ≠ "") (c₀ : Content) (rest : List Content) (hn : j.find? p = none)
    (hend : rest.getLast?.getD c₀ = c₀) : (chainS j p cap c₀ rest).find? p = none := by
  rcases chainS_inv c₀ p cap hp rest j c₀ (Or.inl ⟨rfl, hn⟩) with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd hend h

/-- A write that finds the file no longer holding what the journal last recorded (or that
coalesces onto a change already marked) leaves a change that is marked, or not restorable. -/
theorem record_marks_mid_turn_edit (j : Journal) (p : Path) (e : FileChange) (b a : Content)
    (r : Bool) (bp ap : Print) (he : j.find? p = some e)
    (hmid : e.editedOutside = true ∨ e.after ≠ b)
    (c : FileChange) (hc : (recordP j p b a r bp ap).find? p = some c) :
    c.editedOutside = true ∨ c.restorable = false := by
  simp only [Journal.find?] at he hc
  have hep := path_of_find? he
  unfold recordP at hc
  simp only [Journal.find?, he] at hc
  split at hc
  · rw [find_delAt] at hc; cases hc
  split at hc
  · -- A file past the file cap: the same change with a new `after` fingerprint, still
    -- unrestorable.
    rename_i hcap
    dsimp only at hc
    rw [find_setAt (c := { e with afterPrint := orKnown ap a r }) he hep] at hc
    cases hc
    right; simp [isPastCap] at hcap; exact hcap.1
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
    (b a : Content) (r : Bool) (bp ap : Print) (he : j.find? p = some e)
    (hmid : e.editedOutside = true ∨ e.after ≠ b)
    (c : FileChange) (hc : (recordP j p b a r bp ap).find? p = some c) (fs : FS) :
    ∃ why, revertOne c fs = .error why ∧ (c.restorable = true → why = changedDuringRun) := by
  have hm := record_marks_mid_turn_edit j p e b a r bp ap he hmid c hc
  refine ⟨_, revertOne_skips_marked c fs hm, fun hr => by simp [hr]⟩

/-- The issue's witness, run through `observe` and `revert`. -/
example :
    let j1 := observe {} "u" ⟨some [1], true, some (some [1])⟩ .ok ⟨some [2], true, some (some [2])⟩
    let j2 := observe j1 "u" ⟨some [3], true, some (some [3])⟩ .ok ⟨some [4], true, some (some [4])⟩
    let fs : FS := fun p => if p == "u" then some [4] else none
    let (r, fs', _) := revert j2 fs
    j2.find? "u" = some ⟨"u", some [1], some [4], true, "", true, none, none⟩ ∧
    r.skipped = [("u", changedDuringRun)] ∧ fs' "u" = some [4] := by
  decide +kernel

/-- The #50 witness before the fix, untagged: a file over the snapshot cap (here 4 bytes,
`ABCDEFGH`) edited away and back to exactly its original bytes still left a change, recorded as
unrestorable and, since neither side was held, with `before = None`: it read as a file the turn
*created*. -/
theorem oversize_round_trip_leaves_change_before :
    let big := [65, 66, 67, 68, 69, 70, 71, 72]
    let other := [90, 90, 90, 90, 90, 90, 90, 90]
    let s := snapshot 4 (some big)
    let o := snapshot 4 (some other)
    let j1 := recordBefore {} "big.txt" s.content o.content (s.held && o.held)
    let j2 := recordBefore j1 "big.txt" o.content s.content (o.held && s.held)
    j2.find? "big.txt" = some ⟨"big.txt", none, none, false, tooLargeReason, false, none, none⟩ ∧
    (j2.find? "big.txt").map FileChange.kindBefore = some "created" := by
  decide +kernel

/-- The same witness now: no change is left; and the first write alone is an edit (#101). -/
theorem oversize_round_trip_now :
    let big := [65, 66, 67, 68, 69, 70, 71, 72]
    let other := [90, 90, 90, 90, 90, 90, 90, 90]
    let j1 := observe {} "big.txt" (snapshot 4 (some big)) .ok (snapshot 4 (some other))
    let j2 := observe j1 "big.txt" (snapshot 4 (some other)) .ok (snapshot 4 (some big))
    j2.find? "big.txt" = none ∧ (j1.find? "big.txt").map FileChange.kind = some "modified" := by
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

/-- The 500-files half of DR-024.c12 (#51): a real change to a new file when the journal is
already at its cap is recorded with no content held and marked not restorable, keeping the
fingerprint of each side (#101); a later write leaves it so, learning only the new `after`
fingerprint, unless it puts the file back to what it held before the turn, which leaves no
change at all (DR-024.c5, as within the cap); and any undo of the journal skips it, so undo
never calls itself complete. -/
theorem past_file_cap_change (j : Journal) (p : Path) (b a : Content)
    (ok : Bool) (hnew : j.find? p = none)
    (hcap : j.changes.length - j.overflowed ≥ j.maxFiles)
    (hchange : ((knownPrint b ok).isSome && knownPrint b ok == knownPrint a ok) = false) :
    let j' := record j p b a ok
    j'.find? p = some (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a ok)) ∧
    (∀ b' a' ok', ((knownPrint b ok).isSome && knownPrint b ok == knownPrint a' ok') = false →
      record j' p b' a' ok' = { j' with changes := (setAt j'.changes
        (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a' ok'))) } ∧
      (record j' p b' a' ok').find? p =
        some (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a' ok'))) ∧
    (∀ b', (knownPrint b ok).isSome → (record j' p b' b true).find? p = none) ∧
    (∀ fs, (revert j' fs).1.complete = false) := by
  have hrec : record j p b a ok =
      { j with changes := j.changes ++ [pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a ok)],
               overflowed := j.overflowed + 1 } := by
    unfold record recordP; rw [hnew]
    simp only [orKnown_none, hchange, Bool.false_eq_true, ↓reduceIte, hcap]
  have hfind : (record j p b a ok).find? p =
      some (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a ok)) := by
    rw [hrec]; exact find_append_none hnew rfl
  have horig : (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a ok)).original =
      knownPrint b ok := by
    cases b <;> cases ok <;> rfl
  have hpc : isPastCap (record j p b a ok)
      (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a ok)) = true := by
    rw [hrec]; simp [isPastCap, pastCapChange]
  refine ⟨hfind, fun b' a' ok' hno => ?_, fun b' hk => ?_, fun fs => ?_⟩
  · have heq : record (record j p b a ok) p b' a' ok' = { record j p b a ok with
        changes := (setAt (record j p b a ok).changes
          (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a' ok'))) } := by
      show recordP (record j p b a ok) p b' a' ok' none none = _
      unfold recordP; rw [hfind]
      simp only [orKnown_none, horig, hno, Bool.false_eq_true, ↓reduceIte, hpc]
      rfl
    refine ⟨heq, ?_⟩
    rw [heq]; simp only [Journal.find?]
    exact find_setAt hfind rfl
  · show (recordP (record j p b a ok) p b' b true none none).find? p = _
    unfold recordP; rw [hfind]
    have hsame : ((knownPrint b ok).isSome && knownPrint b ok == knownPrint b true) = true := by
      cases b <;> cases ok <;> simp_all [knownPrint]
    simp only [orKnown_none, horig, hsame, ↓reduceIte]
    simp [Journal.find?, find_delAt]
  · have hmem : pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a ok) ∈
        (record j p b a ok).changes := List.mem_of_find?_eq_some hfind
    have := revertLoop_skips_unrestorable (record j p b a ok).changes.reverse fs {}
      ⟨_, List.mem_reverse.mpr hmem, rfl⟩
    simp only [revert, Report.complete]
    simp [this]

/-- DR-024.c12: "Snapshots are capped (2 MiB per file, 500 files per turn). A file past the cap
is still *reported* as changed and explicitly marked not restorable, rather than being silently
held or silently dropped". First conjunct: past the file cap (`past_file_cap_change`), where a
later write that does not put the file back leaves the journal as it was, `overflowed` and
every other entry included, except that the file's change, still past the cap, holding no
content and not restorable, takes the new `after` fingerprint. Second:
past the size cap, an accepted write that changed the file, whose snapshots are both too large,
is recorded, with neither side held, not restorable, with its reason and the fingerprint of each
side. -/
@[dr_claim "DR-024.c12"]
theorem past_file_cap_reported_not_restorable :
    (∀ (j : Journal) (p : Path) (b a : Content) (ok : Bool), j.find? p = none →
      j.changes.length - j.overflowed ≥ j.maxFiles →
      ((knownPrint b ok).isSome && knownPrint b ok == knownPrint a ok) = false →
      let j' := record j p b a ok
      j'.find? p = some (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a ok)) ∧
      (∀ b' a' ok', ((knownPrint b ok).isSome && knownPrint b ok == knownPrint a' ok') = false →
        record j' p b' a' ok' = { j' with changes := (setAt j'.changes
          (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a' ok'))) } ∧
        (record j' p b' a' ok').find? p =
          some (pastCapChange p j.maxFiles (knownPrint b ok) (knownPrint a' ok'))) ∧
      (∀ fs, (revert j' fs).1.complete = false)) ∧
    (∀ (j : Journal) (p : Path) (cap : Nat) (b a : Bytes), p ≠ "" → b ≠ a → j.find? p = none →
      j.changes.length < j.maxFiles → b.length > cap → a.length > cap →
      (observe j p (snapshot cap (some b)) .ok (snapshot cap (some a))).find? p =
        some ⟨p, none, none, false, tooLargeReason, false, some (some b), some (some a)⟩) := by
  refine ⟨fun j p b a ok hn hc hch => ?_, fun j p cap b a hp hne hn hroom hb ha => ?_⟩
  · have h := past_file_cap_change j p b a ok hn hc hch
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · have hp' : (p == "") = false := by simp [hp]
    simp only [observe, hp', Bool.false_eq_true, ↓reduceIte, snapshot, hb, ha, Bool.and_self]
    rw [recordP_fresh j p none none false _ _ hn (by omega) (by simp [orKnown, hne])]
    exact find_append_none hn rfl

/-- The old witness of #51, now: with the cap at one file, the second file the turn writes is
in the journal, unrestorable, and undo is not complete while that file keeps the turn's bytes. -/
theorem overflow_now_reported :
    let j1 := observe { maxFiles := 1 } "a" ⟨some [1], true, some (some [1])⟩ .ok
      ⟨some [2], true, some (some [2])⟩
    let j2 := observe j1 "b" ⟨some [3], true, some (some [3])⟩ .ok
      ⟨some [4], true, some (some [4])⟩
    let fs : FS := fun p => if p == "a" then some [2] else if p == "b" then some [4] else none
    let (r, fs', _) := revert j2 fs
    j2.find? "b" = some (pastCapChange "b" 1 (some (some [3])) (some (some [4]))) ∧
      j2.overflowed = 1 ∧ r.complete = false ∧ fs' "b" = some [4] ∧
      (j2.find? "b").map FileChange.kind = some "modified" := by
  decide +kernel

/-- A snapshot past the per-file cap is not held, so the change is recorded unrestorable with
its reason (the 2 MiB half of DR-024.c12, which does hold); its fingerprint is still taken. -/
theorem oversize_marked_unrestorable (cap : Nat) (b : Bytes) (h : b.length > cap) :
    snapshot cap (some b) = ⟨none, false, some (some b)⟩ := by simp [snapshot, h]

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

/-- Newest first, the first `f i` that is `some`, for `lo ≤ i < k`: the Python's
`range(len(turns) - 1, lo - 1, -1)` loops. -/
def scanDown {α : Type} (f : Nat → Option α) (lo : Nat) : Nat → Option α
  | 0 => none
  | k + 1 => if lo ≤ k then (match f k with | some a => some a | none => scanDown f lo k)
    else none

theorem scanDown_some {α : Type} {f : Nat → Option α} {lo : Nat} :
    ∀ {k : Nat} {a : α}, scanDown f lo k = some a →
      ∃ i, lo ≤ i ∧ i < k ∧ f i = some a ∧ ∀ j, i < j → j < k → f j = none
  | 0, _, h => by simp [scanDown] at h
  | k + 1, a, h => by
    unfold scanDown at h
    by_cases hlo : lo ≤ k
    · simp only [hlo, ↓reduceIte] at h
      cases hf : f k with
      | some b =>
        rw [hf] at h; cases h
        exact ⟨k, hlo, by omega, hf, fun j h1 h2 => by omega⟩
      | none =>
        rw [hf] at h
        obtain ⟨i, h1, h2, h3, h4⟩ := scanDown_some h
        refine ⟨i, h1, by omega, h3, fun j hj hk => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact hf
        · exact h4 j hj (by omega)
    · simp only [hlo, ↓reduceIte] at h; cases h

theorem scanDown_none {α : Type} {f : Nat → Option α} {lo : Nat} :
    ∀ {k : Nat}, scanDown f lo k = none → ∀ j, lo ≤ j → j < k → f j = none
  | 0, _, j, _, hk => by omega
  | k + 1, h, j, hl, hk => by
    unfold scanDown at h
    by_cases hlo : lo ≤ k
    · simp only [hlo, ↓reduceIte] at h
      cases hf : f k with
      | some b => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        by_cases hjk : j = k
        · subst hjk; exact hf
        · exact scanDown_none h j hl (by omega)
    · omega

theorem scanDown_none_of {α : Type} {f : Nat → Option α} {lo : Nat} :
    ∀ {k : Nat}, (∀ j, lo ≤ j → j < k → f j = none) → scanDown f lo k = none
  | 0, _ => rfl
  | k + 1, h => by
    unfold scanDown
    by_cases hlo : lo ≤ k
    · simp only [hlo, ↓reduceIte, h k hlo (by omega)]
      exact scanDown_none_of (fun j h1 h2 => h j h1 (by omega))
    · simp only [hlo, ↓reduceIte]

/-- `_later_change`: the newest later run whose record still holds a change to `p`. -/
@[py_mirror "logic.session.Session._later_change"]
def laterChange (turns : List TurnR) (t : Nat) (p : Path) : Option Nat :=
  scanDown (fun i => if holds turns p i then some i else none) (t + 1) turns.length

/-- Run `i`'s change to `p`, if its record still holds one. -/
def changeAt (turns : List TurnR) (i : Nat) (p : Path) : Option FileChange :=
  match turns[i]? with
  | some r => r.changes.find? (·.path == p)
  | none => none

/-- `_blocker`: the newest run after `t` whose change to `p` undo can never put back, and why
(#102). -/
@[py_mirror "logic.session.Session._blocker"]
def blocker (turns : List TurnR) (t : Nat) (p : Path) : Option (Nat × String) :=
  scanDown (fun i => match changeAt turns i p with
    | some c => (neverRestorable c).map (fun w => (i, w))
    | none => none) (t + 1) turns.length

def laterReason (n : Nat) : String :=
  "run " ++ toString (n + 1) ++ " changed it afterwards; undo run " ++ toString (n + 1) ++
    "'s change to it first"

/-- The refusal when a later run's change to the file can never be undone (#102). -/
def blockedReason (n : Nat) (why : String) : String :=
  "run " ++ toString (n + 1) ++ " changed it afterwards, and that change cannot be undone: " ++
    why

/-- Why a later run keeps a change from being put back: it comes first (`first n`), or its
change never can be undone (`cannot n why`). -/
inductive Later where
  | first (n : Nat)
  | cannot (n : Nat) (why : String)
  deriving DecidableEq, Repr

def Later.run : Later → Nat
  | .first n => n
  | .cannot n _ => n

def Later.text : Later → String
  | .first n => laterReason n
  | .cannot n why => blockedReason n why

/-- `_later_reason` (as the decision, `Later.text` being the string): a later change that can
never be undone is named before the newest later change. -/
@[py_mirror "logic.session.Session._later_reason"]
def later (turns : List TurnR) (t : Nat) (p : Path) : Option Later :=
  match blocker turns t p with
  | some (n, why) => some (.cannot n why)
  | none => (laterChange turns t p).map .first

theorem changeAt_lt {turns : List TurnR} {i : Nat} {p : Path} {c : FileChange}
    (h : changeAt turns i p = some c) : i < turns.length := by
  unfold changeAt at h
  cases hr : turns[i]? with
  | none => rw [hr] at h; cases h
  | some r => exact (List.getElem?_eq_some_iff.mp hr).1

theorem holds_of_changeAt {turns : List TurnR} {i : Nat} {p : Path} {c : FileChange}
    (h : changeAt turns i p = some c) : holds turns p i = true := by
  unfold changeAt at h; unfold holds
  cases hr : turns[i]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    dsimp only at h ⊢
    simp only [List.any_eq_true]
    have h1 := List.find?_some h
    exact ⟨c, List.mem_of_find?_eq_some h, h1⟩

theorem changeAt_of_holds {turns : List TurnR} {i : Nat} {p : Path}
    (h : holds turns p i = true) : ∃ c, changeAt turns i p = some c := by
  unfold changeAt; unfold holds at h
  cases hr : turns[i]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only
    cases hf : r.changes.find? (·.path == p) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
      exact absurd hp (hf x hx)

theorem laterChange_none_blocker {turns : List TurnR} {t : Nat} {p : Path}
    (h : laterChange turns t p = none) : blocker turns t p = none := by
  have hn := scanDown_none h
  refine scanDown_none_of (fun j h1 h2 => ?_)
  cases hc : changeAt turns j p with
  | none => rfl
  | some c =>
    have := hn j h1 h2
    simp [holds_of_changeAt hc] at this

theorem later_none_iff {turns : List TurnR} {t : Nat} {p : Path} :
    later turns t p = none ↔ laterChange turns t p = none := by
  constructor
  · intro h
    unfold later at h
    cases hb : blocker turns t p with
    | some x => rw [hb] at h; cases h
    | none => rw [hb] at h; simpa using h
  · intro h
    unfold later
    rw [laterChange_none_blocker h, h]; rfl

/-- The run a `Later` names comes after `t` and still holds a change to the file. -/
theorem later_run {turns : List TurnR} {t : Nat} {p : Path} {l : Later}
    (h : later turns t p = some l) : t < l.run ∧ holds turns p l.run = true := by
  unfold later at h
  cases hb : blocker turns t p with
  | some x =>
    rw [hb] at h; cases h
    obtain ⟨i, h1, _, h3, _⟩ := scanDown_some hb
    cases hc : changeAt turns i p with
    | none => rw [hc] at h3; cases h3
    | some c =>
      rw [hc] at h3
      dsimp only at h3
      cases hw : neverRestorable c with
      | none => rw [hw] at h3; cases h3
      | some w =>
        rw [hw] at h3; cases h3
        exact ⟨by simp [Later.run]; omega, holds_of_changeAt hc⟩
  | none =>
    rw [hb] at h
    cases hl : laterChange turns t p with
    | none => rw [hl] at h; cases h
    | some n =>
      rw [hl] at h; cases h
      obtain ⟨i, h1, _, h3, _⟩ := scanDown_some hl
      by_cases hh : holds turns p i = true
      · simp [hh] at h3; subst h3; exact ⟨by simp [Later.run]; omega, hh⟩
      · simp [hh] at h3

theorem Later.text_ne_empty (l : Later) : l.text ≠ "" := by
  intro h
  have := congrArg String.length h
  cases l <;> simp [Later.text, laterReason, blockedReason] at this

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
      match later turns t p with
      | some l => .skipped p l.text
      | none =>
        match revert (fromChanges [c]) fs with
        | (rep, fs', _) =>
          if rep.restored.isEmpty then
            .skipped p (match rep.skipped with | (_, why) :: _ => why | [] => changedSince)
          else .restored (turns.set t (moved r p c)) fs' true (p, t)

theorem undoFile_eq (turns : List TurnR) (t : Nat) (p : Path) (fs : FS) (r : TurnR)
    (c : FileChange) (hr : turns[t]? = some r) (hc : r.changes.find? (·.path == p) = some c)
    (hl : later turns t p = none) :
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
  cases hl : later turns t p with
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
  cases hl : later turns t p with
  | some l => exact ⟨l.text, l.text_ne_empty, by simp [undoFile, hr, hc, hl]⟩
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
  rw [undoFile_eq turns t p fs r c hr hc (later_none_iff.mpr hl)]
  have : revertOne c fs = .error changedDuringRun := by simp [revertOne, hres, hm]
  rw [this]

/-- DR-061.c3 and c4: a later run whose record still holds a change to the file comes first,
the reason names it, and this holds whatever bytes the file has now. Since #102 the run named
is the newest later one whose change can never be undone, if there is one, else the newest
later one. -/
@[dr_claim "DR-061.c3" "DR-061.c4"]
theorem later_run_comes_first (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (n : Nat) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c)
    (hl : laterChange turns t p = some n) :
    ∃ l : Later, undoFile turns t p fs = .skipped p l.text ∧ t < l.run ∧ holds turns p l.run = true := by
  cases hL : later turns t p with
  | none => rw [later_none_iff, hl] at hL; cases hL
  | some l => exact ⟨l, by simp [undoFile, hr, hc, hL], later_run hL⟩

/-- DR-061.c5: a change whose content was not kept is refused with the reason it carries. -/
@[dr_claim "DR-061.c5"]
theorem unkept_refused_with_its_reason (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) (hres : c.restorable = false)
    (hreason : c.reason ≠ "") (hl : laterChange turns t p = none) :
    undoFile turns t p fs = .skipped p c.reason := by
  rw [undoFile_eq turns t p fs r c hr hc (later_none_iff.mpr hl)]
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
  cases hl : later turns t p with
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

/-- Whether undo could ever put run `i`'s change back: its content is held and clean, and no
later run holds a change to the file that never can be put back (#102). -/
def canUndo (turns : List TurnR) (i : Nat) (c : FileChange) : Bool :=
  (neverRestorable c).isNone && (blocker turns i c.path).isNone

/-- `_turn_to_undo`: the newest run that still holds a change undo could put back, passing
over newer runs whose changes never can be; when there is none, the newest run that still
holds any change (#102). The Python keeps a running set of the paths newer runs hold a change
to that never can be undone, which is `blocker` computed once per run. -/
@[py_mirror "logic.session.Session._turn_to_undo" "logic.session.Session.undo_turn"]
def turnToUndo (turns : List TurnR) : Option Nat :=
  match scanDown (fun i => if (turns.getD i {}).changes.any (canUndo turns i) then some i
      else none) 0 turns.length with
  | some i => some i
  | none => scanDown (fun i => if (turns.getD i {}).changes.isEmpty then none else some i) 0
      turns.length

/-- Why a passed-over run's change can never be undone. -/
def stuckWhy (turns : List TurnR) (j : Nat) (c : FileChange) : String :=
  match neverRestorable c with
  | some w => w
  | none => match later turns j c.path with
    | some l => l.text
    | none => ""

/-- `_passed_over`: each file of a run after `i` that still holds a change, newest run
first, with why it can never be undone. -/
@[py_mirror "logic.session.Session._passed_over"]
def passedOver (turns : List TurnR) (i : Nat) : List (Path × String) :=
  ((List.range turns.length).reverse.filter (i < ·)).flatMap fun j =>
    (turns.getD j {}).changes.map fun c =>
      (c.path, "run " ++ toString (j + 1) ++ "'s change to it cannot be undone: " ++
        stuckWhy turns j c)

/-- What a whole-run undo did: the report, the runs it passed over, the workspace after, the
run it reverted, and that run's record after. -/
structure UndoLast where
  report : Report
  passed : List (Path × String)
  fs : FS
  turn : Nat
  record : TurnR

/-- `undo_last_change`: revert that run's `changes` (never its `undone`), except a file a
later run still holds a change to, which is skipped with the reason naming that run; move
what was restored to `undone`. `none` when nothing is left to undo. -/
@[py_mirror "logic.session.Session.undo_last_change"]
def undoLast (turns : List TurnR) (fs : FS) : Option UndoLast :=
  match turnToUndo turns with
  | none => none
  | some i =>
    let r := turns.getD i {}
    let blocked := r.changes.reverse.filterMap fun c =>
      (later turns i c.path).map fun l => (c.path, l.text)
    let free := r.changes.filter fun c => (later turns i c.path).isNone
    match revert (fromChanges free) fs with
    | (rep, fs', _) =>
      some { report := { restored := rep.restored, skipped := rep.skipped ++ blocked },
             passed := passedOver turns i, fs := fs', turn := i,
             record := { r with
               changes := r.changes.filter (fun c => !rep.restored.contains c.path),
               undone := r.undone ++ r.changes.filter (fun c => rep.restored.contains c.path) } }

theorem any_ne_nil {cs : List FileChange} {f : FileChange → Bool}
    (h : cs.any f = true) : cs ≠ [] := by
  intro hc; subst hc; simp at h

/-- DR-024.c15 (#102): the whole-run undo reverts the newest run that still holds a change
undo could put back, and every newer run it passes over holds only changes undo can never put
back. When no run holds such a change, it reverts the newest run that still holds any. Either
way it is never an arbitrary point (DR-024.c11). -/
@[dr_claim "DR-024.c11" "DR-024.c15" "DR-024.c16"]
theorem undo_passes_over_only_what_never_can_be_undone (turns : List TurnR) (i : Nat)
    (h : turnToUndo turns = some i) :
    i < turns.length ∧ (turns.getD i {}).changes ≠ [] ∧
    (((turns.getD i {}).changes.any (canUndo turns i) = true ∧
       ∀ j, i < j → j < turns.length → ∀ c ∈ (turns.getD j {}).changes,
         canUndo turns j c = false) ∨
     ((∀ j, j < turns.length → ∀ c ∈ (turns.getD j {}).changes, canUndo turns j c = false) ∧
       ∀ j, i < j → j < turns.length → (turns.getD j {}).changes = [])) := by
  unfold turnToUndo at h
  have noneUndo : ∀ j, (if (turns.getD j {}).changes.any (canUndo turns j) then some j
      else none) = none → ∀ c ∈ (turns.getD j {}).changes, canUndo turns j c = false := by
    intro j hj c hc
    by_cases hb : (turns.getD j {}).changes.any (canUndo turns j) = true
    · simp only [hb, ↓reduceIte] at hj; cases hj
    · rw [List.any_eq_true] at hb
      cases hcu : canUndo turns j c
      · rfl
      · exact absurd ⟨c, hc, hcu⟩ hb
  cases h1 : scanDown (fun i => if (turns.getD i {}).changes.any (canUndo turns i) then some i
      else none) 0 turns.length with
  | some k =>
    rw [h1] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨i', _, hlt, hf, hrest⟩ := scanDown_some h1
    by_cases ha : (turns.getD i' {}).changes.any (canUndo turns i') = true
    · simp only [ha, ↓reduceIte] at hf
      cases hf
      exact ⟨hlt, any_ne_nil ha, Or.inl ⟨ha, fun j hj hjl => noneUndo j (hrest j hj hjl)⟩⟩
    · simp only [ha] at hf; cases hf
  | none =>
    rw [h1] at h
    have hall := scanDown_none h1
    obtain ⟨i', _, hlt, hf, hrest⟩ := scanDown_some h
    by_cases he : (turns.getD i' {}).changes.isEmpty = true
    · simp only [he, ↓reduceIte] at hf; cases hf
    · simp only [he] at hf
      cases hf
      refine ⟨hlt, fun hn => he (by rw [hn]; rfl), Or.inr ⟨fun j hj =>
        noneUndo j (hall j (Nat.zero_le _) hj), fun j hj hjl => ?_⟩⟩
      have := hrest j hj hjl
      by_cases he' : (turns.getD j {}).changes.isEmpty = true
      · exact List.isEmpty_iff.mp he'
      · simp only [he'] at this; cases this

theorem neverRestorable_ne_empty {c : FileChange} {w : String}
    (h : neverRestorable c = some w) : w ≠ "" := by
  unfold neverRestorable at h
  split at h
  · cases h
    split
    · decide
    · rename_i hr; simpa using hr
  · split at h
    · cases h; decide +kernel
    · cases h

/-- A change undo can never put back has a non-empty reason saying why. -/
theorem stuckWhy_ne_empty {turns : List TurnR} {j : Nat} {c : FileChange}
    (h : canUndo turns j c = false) : stuckWhy turns j c ≠ "" := by
  unfold stuckWhy
  cases hn : neverRestorable c with
  | some w => exact neverRestorable_ne_empty hn
  | none =>
    simp only
    have hb : (blocker turns j c.path).isSome = true := by
      unfold canUndo at h; simpa [hn] using h
    cases hL : later turns j c.path with
    | some l => exact l.text_ne_empty
    | none =>
      have := laterChange_none_blocker (later_none_iff.mp hL)
      rw [this] at hb; cases hb

/-- DR-024.c15, "naming their files and why": every entry the whole-run undo reports as
passed over is a file of a later run that still holds a change to it, with that run's number
and a non-empty reason, and that change is one undo can never put back. -/
@[dr_claim "DR-024.c15"]
theorem passed_over_names_later_files (turns : List TurnR) (i : Nat)
    (hi : turnToUndo turns = some i) :
    ∀ x ∈ passedOver turns i, ∃ j, i < j ∧ j < turns.length ∧
      ∃ c ∈ (turns.getD j {}).changes, canUndo turns j c = false ∧
        stuckWhy turns j c ≠ "" ∧ x = (c.path, "run " ++ toString (j + 1) ++
        "'s change to it cannot be undone: " ++ stuckWhy turns j c) := by
  intro x hx
  simp only [passedOver, List.mem_flatMap, List.mem_filter, List.mem_reverse, List.mem_range,
    decide_eq_true_eq, List.mem_map] at hx
  obtain ⟨j, ⟨hjl, hij⟩, c, hc, rfl⟩ := hx
  have hstuck : canUndo turns j c = false := by
    rcases (undo_passes_over_only_what_never_can_be_undone turns i hi).2.2 with
      ⟨_, hlater⟩ | ⟨_, hempty⟩
    · exact hlater j hij hjl c hc
    · rw [hempty j hij hjl] at hc; cases hc
  exact ⟨j, hij, hjl, c, hc, hstuck, stuckWhy_ne_empty hstuck, rfl⟩

/-- DR-024.c15, "naming their files", the other direction: every file of every run newer than
the one undone is named as passed over, with that run's number and why. -/
@[dr_claim "DR-024.c15"]
theorem passed_over_names_every_later_file (turns : List TurnR) (i j : Nat) (hij : i < j)
    (hjl : j < turns.length) (c : FileChange) (hc : c ∈ (turns.getD j {}).changes) :
    (c.path, "run " ++ toString (j + 1) ++ "'s change to it cannot be undone: " ++
      stuckWhy turns j c) ∈ passedOver turns i := by
  simp only [passedOver, List.mem_flatMap, List.mem_filter, List.mem_reverse, List.mem_range,
    decide_eq_true_eq, List.mem_map]
  exact ⟨j, ⟨hjl, hij⟩, c, hc, rfl⟩

theorem revertLoop_skipped_mono : ∀ (cs : List FileChange) (fs : FS) (r : Report),
    ∀ q ∈ r.skipped, q ∈ (revertLoop cs fs r).1.skipped
  | [], _, _, _, h => h
  | y :: ys, fs, r, q, h => by
    rcases hy : revertOne y fs with why | fs'
    · simp only [revertLoop, hy]
      exact revertLoop_skipped_mono ys fs _ q (by simp [h])
    · simp only [revertLoop, hy]
      exact revertLoop_skipped_mono ys fs' _ q h

theorem revertLoop_all_never : ∀ (cs : List FileChange) (fs : FS) (r : Report),
    (∀ c ∈ cs, (neverRestorable c).isSome = true) →
    (revertLoop cs fs r).1.restored = r.restored ∧
    ∀ c ∈ cs, ∃ w, neverRestorable c = some w ∧ (c.path, w) ∈ (revertLoop cs fs r).1.skipped
  | [], _, _, _ => ⟨rfl, fun _ h => by simp at h⟩
  | x :: xs, fs, r, h => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    simp only [revertLoop, revertOne_never hw]
    obtain ⟨h1, h2⟩ := revertLoop_all_never xs fs { r with skipped := r.skipped ++ [(x.path, w)] }
      (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨h1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨w, hw, revertLoop_skipped_mono xs fs _ _ (by simp)⟩
    · exact h2 c hc

theorem revertLoop_keeps : ∀ (cs : List FileChange) (fs : FS) (r : Report) (p : Path),
    (∀ c ∈ cs, c.path ≠ p) → (revertLoop cs fs r).2 p = fs p
  | [], _, _, _, _ => rfl
  | c :: cs, fs, r, p, h => by
    rcases hrv : revertOne c fs with why | fs'
    · simp only [revertLoop, hrv]
      exact revertLoop_keeps cs fs _ p (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · simp only [revertLoop, hrv]
      rw [revertLoop_keeps cs fs' _ p (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      obtain ⟨rfl, _, _⟩ := revertOne_ok hrv
      simp [FS.set, Ne.symm (h c List.mem_cons_self)]

theorem revertLoop_restored_sub : ∀ (cs : List FileChange) (fs : FS) (r : Report),
    ∀ q ∈ (revertLoop cs fs r).1.restored, q ∈ r.restored ∨ ∃ c ∈ cs, c.path = q
  | [], _, _, q, h => Or.inl h
  | c :: cs, fs, r, q, h => by
    rcases hrv : revertOne c fs with why | fs'
    · simp only [revertLoop, hrv] at h
      rcases revertLoop_restored_sub cs fs _ q h with h1 | ⟨x, hx, hxq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxq⟩
    · simp only [revertLoop, hrv] at h
      rcases revertLoop_restored_sub cs fs' _ q h with h1 | ⟨x, hx, hxq⟩
      · simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨c, List.mem_cons_self, h1.symm⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxq⟩

/-- DR-024.c15, the second half: a file a passed-over run (any later run) still holds a
change to is never written by the whole-run undo, and it is reported as left alone, with the
reason naming the later run. -/
@[dr_claim "DR-024.c15"]
theorem undo_leaves_a_later_runs_file_alone (turns : List TurnR) (fs : FS) (u : UndoLast)
    (h : undoLast turns fs = some u) (p : Path) (j : Nat) (hj : u.turn < j)
    (hjl : j < turns.length) (hh : holds turns p j = true) :
    u.fs p = fs p ∧
    ∀ c ∈ (turns.getD u.turn {}).changes, c.path = p →
      ∃ l : Later, later turns u.turn p = some l ∧ u.turn < l.run ∧
        holds turns p l.run = true ∧ (p, l.text) ∈ u.report.skipped := by
  unfold undoLast at h
  cases ht : turnToUndo turns with
  | none => rw [ht] at h; cases h
  | some i =>
    rw [ht] at h
    simp only [Option.some.injEq] at h
    subst h
    have hlater : laterChange turns i p ≠ none := by
      intro hn
      have := scanDown_none hn j (by simp at hj; omega) hjl
      simp [hh] at this
    refine ⟨?_, fun c hc hcp => ?_⟩
    · simp only [revert, fromChanges]
      apply revertLoop_keeps
      intro c hc hcp
      simp only [List.mem_reverse, List.mem_filter] at hc
      apply hlater
      rw [← later_none_iff, ← hcp]
      simpa using hc.2
    · cases hL : later turns i p with
      | none => exact absurd (later_none_iff.mp hL) hlater
      | some l =>
        refine ⟨l, rfl, (later_run hL).1, (later_run hL).2, ?_⟩
        simp only [List.mem_append, List.mem_filterMap, List.mem_reverse]
        exact Or.inr ⟨c, hc, by rw [hcp, hL]; rfl⟩

/-- DR-024.c16 (#102): when no run holds a change undo could put back, the whole-run undo
(on the newest run that still holds any change, by `undo_passes_over_only_what_never_can_be_
undone`) puts nothing back and says, for each of that run's files, why it stays. -/
@[dr_claim "DR-024.c16"]
theorem undo_fallback_says_why_each_file_stays (turns : List TurnR) (fs : FS) (u : UndoLast)
    (h : undoLast turns fs = some u)
    (hnone : ∀ j, j < turns.length → ∀ c ∈ (turns.getD j {}).changes, canUndo turns j c = false) :
    u.report.restored = [] ∧
    ∀ c ∈ (turns.getD u.turn {}).changes, ∃ w, w ≠ "" ∧ (c.path, w) ∈ u.report.skipped := by
  unfold undoLast at h
  cases ht : turnToUndo turns with
  | none => rw [ht] at h; cases h
  | some i =>
    rw [ht] at h
    simp only [Option.some.injEq] at h
    subst h
    have hil := (undo_passes_over_only_what_never_can_be_undone turns i ht).1
    have hfree : ∀ c ∈ ((turns.getD i {}).changes.filter
        fun c => (later turns i c.path).isNone).reverse, (neverRestorable c).isSome = true := by
      intro c hc
      simp only [List.mem_reverse, List.mem_filter, Option.isNone_iff_eq_none] at hc
      have hb : blocker turns i c.path = none :=
        laterChange_none_blocker (later_none_iff.mp hc.2)
      have := hnone i hil c hc.1
      unfold canUndo at this
      rw [hb] at this
      cases hn : neverRestorable c with
      | none => rw [hn] at this; simp at this
      | some w => rfl
    obtain ⟨hr, hs⟩ := revertLoop_all_never _ fs {} hfree
    simp only [revert, fromChanges]
    refine ⟨hr, fun c hc => ?_⟩
    cases hL : later turns i c.path with
    | some l =>
      refine ⟨l.text, l.text_ne_empty, ?_⟩
      simp only [List.mem_append, List.mem_filterMap, List.mem_reverse]
      exact Or.inr ⟨c, hc, by rw [hL]; rfl⟩
    | none =>
      obtain ⟨w, hw, hmem⟩ := hs c (List.mem_reverse.mpr (List.mem_filter.mpr ⟨hc, by simp [hL]⟩))
      exact ⟨w, neverRestorable_ne_empty hw, List.mem_append_left _ hmem⟩

/-- What `canUndo` means for undo itself, one way: a change it says no to is never put back by
the one-file undo, whatever the file holds now. -/
@[dr_claim "DR-024.c15" "DR-024.c16"]
theorem cannot_undo_is_never_restored (turns : List TurnR) (j : Nat) (r : TurnR)
    (c : FileChange) (hr : turns[j]? = some r) (hc : r.changes.find? (·.path == c.path) = some c)
    (h : canUndo turns j c = false) (fs : FS) :
    ∃ why, why ≠ "" ∧ undoFile turns j c.path fs = .skipped c.path why := by
  cases hL : later turns j c.path with
  | some l => exact ⟨l.text, l.text_ne_empty, by simp [undoFile, hr, hc, hL]⟩
  | none =>
    have hb := laterChange_none_blocker (later_none_iff.mp hL)
    cases hn : neverRestorable c with
    | none => unfold canUndo at h; rw [hn, hb] at h; cases h
    | some w =>
      refine ⟨w, neverRestorable_ne_empty hn, ?_⟩
      rw [undoFile_eq turns j c.path fs r c hr hc hL, revertOne_never hn]

theorem blocker_none_later {turns : List TurnR} {i m : Nat} {p : Path}
    (hb : blocker turns i p = none) (him : i < m) :
    blocker turns m p = none ∧ ∀ c', changeAt turns m p = some c' → neverRestorable c' = none := by
  have hn := scanDown_none hb
  refine ⟨scanDown_none_of (fun k h1 h2 => hn k (by omega) h2), fun c' hc' => ?_⟩
  have := hn m (by omega) (changeAt_lt hc')
  rw [hc'] at this
  cases hw : neverRestorable c' with
  | none => rfl
  | some w => simp [hw] at this

theorem revertLoop_restores : ∀ (cs : List FileChange) (fs : FS) (r : Report) (c : FileChange),
    c ∈ cs → (cs.map (·.path)).Nodup → neverRestorable c = none → fs c.path = c.after →
    c.path ∈ (revertLoop cs fs r).1.restored ∧ (revertLoop cs fs r).2 c.path = c.before
  | [], _, _, _, hc, _, _, _ => by simp at hc
  | x :: xs, fs, r, c, hc, hnd, hn, hcur => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    obtain ⟨hx, hxs⟩ := hnd
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨hres, hout⟩ := neverRestorable_none hn
      have hok : revertOne c fs = .ok (fs.set c.path c.before) := by
        simp [revertOne, hres, hout, hcur]
      simp only [revertLoop, hok]
      refine ⟨(revertLoop_mono xs _ _).1 _ (by simp), ?_⟩
      rw [revertLoop_keeps xs _ _ c.path (fun y hy hyp => hx y hy hyp)]
      simp [FS.set]
    · have hne : x.path ≠ c.path := fun he => hx c hc he.symm
      rcases hrv : revertOne x fs with why | fs'
      · simp only [revertLoop, hrv]
        exact revertLoop_restores xs fs _ c hc hxs hn hcur
      · simp only [revertLoop, hrv]
        obtain ⟨rfl, _, _⟩ := revertOne_ok hrv
        exact revertLoop_restores xs _ _ c hc hxs hn
          (by simp [FS.set, Ne.symm hne, hcur])

/-- What `canUndo` means for undo itself, the other way (DR-024.c15, "a change it could put
back"; c16, "never passes over a turn it could undo"): in the run the whole-run undo picks,
every change `canUndo` says yes to is put back whenever the file still holds what the run
wrote. A run records each file once. -/
@[dr_claim "DR-024.c15" "DR-024.c16"]
theorem undo_puts_back_what_it_could (turns : List TurnR) (fs : FS) (u : UndoLast)
    (h : undoLast turns fs = some u)
    (hnd : ((turns.getD u.turn {}).changes.map (·.path)).Nodup)
    (c : FileChange) (hc : c ∈ (turns.getD u.turn {}).changes)
    (hcu : canUndo turns u.turn c = true) (hcur : fs c.path = c.after) :
    c.path ∈ u.report.restored ∧ u.fs c.path = c.before := by
  unfold undoLast at h
  cases ht : turnToUndo turns with
  | none => rw [ht] at h; cases h
  | some i =>
    rw [ht] at h
    simp only [Option.some.injEq] at h
    subst h
    simp only at hnd hc hcu ⊢
    have hb : blocker turns i c.path = none := by
      unfold canUndo at hcu; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcu
      exact hcu.2
    have hn : neverRestorable c = none := by
      unfold canUndo at hcu; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcu
      exact hcu.1
    have hL : later turns i c.path = none := by
      rw [later_none_iff]
      cases hlc : laterChange turns i c.path with
      | none => rfl
      | some m =>
        exfalso
        obtain ⟨m', hm1, hml, hmf, _⟩ := scanDown_some hlc
        have hh : holds turns c.path m' = true := by
          by_cases hh : holds turns c.path m' = true
          · exact hh
          · simp [hh] at hmf
        obtain ⟨c', hc'⟩ := changeAt_of_holds hh
        obtain ⟨hbm, hnm⟩ := blocker_none_later (m := m') hb (by omega)
        have hstuck : canUndo turns m' c' = false := by
          rcases (undo_passes_over_only_what_never_can_be_undone turns i ht).2.2 with
            ⟨_, hlater⟩ | ⟨hall, _⟩
          · apply hlater m' (by omega) hml
            unfold changeAt at hc'
            cases hrm : turns[m']? with
            | none => rw [hrm] at hc'; cases hc'
            | some rm =>
              rw [hrm] at hc'
              have : turns.getD m' {} = rm := by simp [List.getD, hrm]
              rw [this]; exact List.mem_of_find?_eq_some hc'
          · have := hall i (undo_passes_over_only_what_never_can_be_undone turns i ht).1 c hc
            rw [hcu] at this; cases this
        have hp : c'.path = c.path := by
          unfold changeAt at hc'
          cases hrm : turns[m']? with
          | none => rw [hrm] at hc'; cases hc'
          | some rm => rw [hrm] at hc'; exact path_of_find hc'
        unfold canUndo at hstuck
        rw [hnm c' hc', hp, hbm] at hstuck
        cases hstuck
    have hmem : c ∈ ((turns.getD i {}).changes.filter
        fun c => (later turns i c.path).isNone).reverse :=
      List.mem_reverse.mpr (List.mem_filter.mpr ⟨hc, by simp [hL]⟩)
    have hnd' : (((turns.getD i {}).changes.filter
        fun c => (later turns i c.path).isNone).reverse.map (·.path)).Nodup := by
      rw [List.map_reverse]
      exact ((List.reverse_perm _).nodup_iff).mpr (hnd.sublist (List.filter_sublist.map _))
    obtain ⟨h1, h2⟩ := revertLoop_restores _ fs {} c hmem hnd' hn hcur
    simp only [revert, fromChanges]
    exact ⟨h1, h2⟩

/-- DR-061.c7: the whole-run undo picks a run that still has `changes`, so a run whose files
were all undone one by one (its `changes` now empty) is passed over, and what it restores
comes from that run's `changes` alone. -/
@[dr_claim "DR-061.c7"]
theorem whole_undo_passes_undone (turns : List TurnR) (fs : FS) (u : UndoLast)
    (h : undoLast turns fs = some u) :
    (turns.getD u.turn {}).changes ≠ [] ∧
    ∀ q ∈ u.report.restored, ∃ c ∈ (turns.getD u.turn {}).changes, c.path = q := by
  unfold undoLast at h
  cases ht : turnToUndo turns with
  | none => rw [ht] at h; cases h
  | some i =>
    rw [ht] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨(undo_passes_over_only_what_never_can_be_undone turns i ht).2.1, fun q hq => ?_⟩
    simp only [revert, fromChanges] at hq
    rcases revertLoop_restored_sub _ fs {} q hq with h1 | ⟨c, hc, hcq⟩
    · simp at h1
    · simp only [List.mem_reverse, List.mem_filter] at hc
      exact ⟨c, hc.1, hcq⟩

/-- The reason a one-file undo gave for refusing, if it refused (`UndoFile` holds a workspace
function, so it has no decidable equality of its own). -/
def UndoFile.skipReason : UndoFile → Option String
  | .skipped _ why => some why
  | _ => none

/-- DR-061.c10: "(\"run 3 changed it afterwards; undo run 3's change to it first\"), since
undoing that change first is what makes this one possible". Since #102 that advice is given
only when no later run holds a change to the file that can never be undone; and the step it
names can be taken: no run after run `n` holds a change to the file, so run `n`'s own one-file
undo puts the file back whenever the file still holds what run `n` wrote. -/
@[dr_claim "DR-061.c10"]
theorem later_advice_can_be_followed (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (n : Nat) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c)
    (hl : later turns t p = some (.first n)) :
    undoFile turns t p fs = .skipped p (laterReason n) ∧ t < n ∧
    (∀ i c', t < i → changeAt turns i p = some c' → neverRestorable c' = none) ∧
    ∀ rn c', turns[n]? = some rn → rn.changes.find? (·.path == p) = some c' →
      fs p = c'.after → ∃ fs', undoFile turns n p fs =
        .restored (turns.set n (moved rn p c')) fs' true (p, n) ∧ fs' p = c'.before := by
  have hskip : undoFile turns t p fs = .skipped p (laterReason n) := by
    simp [undoFile, hr, hc, hl, Later.text]
  unfold later at hl
  cases hb : blocker turns t p with
  | some x => rw [hb] at hl; cases hl
  | none =>
    rw [hb] at hl
    cases hlc : laterChange turns t p with
    | none => rw [hlc] at hl; cases hl
    | some m =>
      rw [hlc] at hl
      simp only [Option.map_some, Option.some.injEq, Later.first.injEq] at hl
      subst hl
      have hbn := scanDown_none hb
      have hclean : ∀ i c', t < i → changeAt turns i p = some c' →
          neverRestorable c' = none := by
        intro i c' hi hc'
        have := hbn i (by omega) (changeAt_lt hc')
        rw [hc'] at this
        simpa using this
      obtain ⟨k, hk1, hkl, hkf, hkrest⟩ := scanDown_some hlc
      have hkn : k = m := by
        by_cases hh : holds turns p k = true
        · simpa [hh] using hkf
        · simp [hh] at hkf
      subst hkn
      refine ⟨hskip, by omega, hclean, fun rk c' hrk hc' hcur => ?_⟩
      have hnone : laterChange turns k p = none :=
        scanDown_none_of (fun j h1 h2 => hkrest j (by omega) h2)
      have hLn : later turns k p = none := later_none_iff.mpr hnone
      have hclean' := hclean k c' (by omega) (by unfold changeAt; rw [hrk]; exact hc')
      have hp := path_of_find hc'
      obtain ⟨hres, hout⟩ := neverRestorable_none hclean'
      rw [undoFile_eq turns k p fs rk c' hrk hc' hLn]
      have hok : revertOne c' fs = .ok (fs.set c'.path c'.before) := by
        simp [revertOne, hres, hout, hp, hcur]
      rw [hok]
      exact ⟨_, rfl, by simp [FS.set, hp]⟩

theorem find_moved_none (rn : TurnR) (p : Path) (c : FileChange) :
    (moved rn p c).changes.find? (·.path == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [moved, List.mem_filter, bne_iff_ne, ne_eq] at hx
  simpa using hx.2

theorem changeAt_set_moved {turns : List TurnR} {n : Nat} {rn : TurnR} {p : Path}
    {c : FileChange} (hn : n < turns.length) (i : Nat) :
    changeAt (turns.set n (moved rn p c)) i p = if i = n then none else changeAt turns i p := by
  unfold changeAt
  rw [List.getElem?_set]
  by_cases h : n = i
  · subst h; simp [hn, find_moved_none]
  · simp [h, Ne.symm h]

/-- DR-061.c10, the step: once run `n`'s change is undone as the advice says, the advice for
run `t` names a run strictly between `t` and `n`, or there is no later change left; and it is
still never a change that cannot be undone. So following the advice reaches run `t` after at
most `n - t - 1` more steps. -/
@[dr_claim "DR-061.c10"]
theorem later_advice_moves_closer (turns : List TurnR) (t : Nat) (p : Path) (n : Nat)
    (rn : TurnR) (c' : FileChange) (hl : later turns t p = some (.first n))
    (hrn : turns[n]? = some rn) :
    later (turns.set n (moved rn p c')) t p = none ∨
      ∃ m, later (turns.set n (moved rn p c')) t p = some (.first m) ∧ t < m ∧ m < n := by
  have hn : n < turns.length := (List.getElem?_eq_some_iff.mp hrn).1
  unfold later at hl
  cases hb : blocker turns t p with
  | some x => rw [hb] at hl; cases hl
  | none =>
    rw [hb] at hl
    cases hlc : laterChange turns t p with
    | none => rw [hlc] at hl; cases hl
    | some m0 =>
      rw [hlc] at hl
      simp only [Option.map_some, Option.some.injEq, Later.first.injEq] at hl
      subst m0
      have hbn := scanDown_none hb
      have hbts : blocker (turns.set n (moved rn p c')) t p = none := by
        unfold blocker
        rw [List.length_set]
        refine scanDown_none_of (fun j h1 h2 => ?_)
        rw [changeAt_set_moved hn]
        by_cases hj : j = n
        · simp [hj]
        · simpa [hj] using hbn j h1 h2
      obtain ⟨k, hk1, hkl, hkf, hkrest⟩ := scanDown_some hlc
      have hkn : k = n := by
        by_cases hh : holds turns p k = true
        · simpa [hh] using hkf
        · simp [hh] at hkf
      subst k
      unfold later
      rw [hbts]
      cases hts : laterChange (turns.set n (moved rn p c')) t p with
      | none => left; rfl
      | some m =>
        right
        refine ⟨m, rfl, ?_⟩
        obtain ⟨m', hm1, hml, hmf, _⟩ := scanDown_some hts
        rw [List.length_set] at hml
        by_cases hh : holds (turns.set n (moved rn p c')) p m' = true
        · simp only [hh, ↓reduceIte, Option.some.injEq] at hmf
          subst hmf
          obtain ⟨cm, hcm⟩ := changeAt_of_holds hh
          rw [changeAt_set_moved hn] at hcm
          by_cases hmn : m' = n
          · simp [hmn] at hcm
          · simp only [hmn, ↓reduceIte] at hcm
            have hhold := holds_of_changeAt hcm
            refine ⟨by omega, ?_⟩
            by_cases hgt : n < m'
            · have := hkrest m' hgt hml
              simp [hhold] at this
            · omega
        · simp only [hh] at hmf; cases hmf

/-- DR-061.c10, the last step: when no later run holds a change to the file any more, run
`t`'s own one-file undo puts the file back whenever the file holds what run `t` wrote and the
change is one undo can put back. -/
@[dr_claim "DR-061.c10"]
theorem undo_possible_once_nothing_later (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) (hl : later turns t p = none)
    (hclean : neverRestorable c = none) (hcur : fs p = c.after) :
    ∃ fs', undoFile turns t p fs = .restored (turns.set t (moved r p c)) fs' true (p, t) ∧
      fs' p = c.before := by
  have hp := path_of_find hc
  obtain ⟨hres, hout⟩ := neverRestorable_none hclean
  rw [undoFile_eq turns t p fs r c hr hc hl]
  have hok : revertOne c fs = .ok (fs.set c.path c.before) := by
    simp [revertOne, hres, hout, hp, hcur]
  rw [hok]
  exact ⟨_, rfl, by simp [FS.set, hp]⟩

/-- When `later` names a change that can never be undone, the refusal says so and names that
run. `later_unrestorable_change_named` starts from the change itself. -/
theorem unrestorable_later_change_named (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (n : Nat) (why : String) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c)
    (hl : later turns t p = some (.cannot n why)) :
    undoFile turns t p fs = .skipped p (blockedReason n why) ∧ t < n ∧
    ∃ c', changeAt turns n p = some c' ∧ neverRestorable c' = some why := by
  refine ⟨by simp [undoFile, hr, hc, hl, Later.text], (later_run hl).1, ?_⟩
  unfold later at hl
  cases hb : blocker turns t p with
  | none =>
    rw [hb] at hl
    cases hlc : laterChange turns t p with
    | none => rw [hlc] at hl; cases hl
    | some m => rw [hlc] at hl; cases hl
  | some x =>
    rw [hb] at hl
    simp only [Option.some.injEq, Later.cannot.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨i, _, _, hf, _⟩ := scanDown_some hb
    cases hci : changeAt turns i p with
    | none => rw [hci] at hf; cases hf
    | some c' =>
      rw [hci] at hf
      dsimp only at hf
      cases hw : neverRestorable c' with
      | none => rw [hw] at hf; cases hf
      | some w =>
        rw [hw] at hf
        simp only [Option.map_some, Option.some.injEq] at hf
        subst hf
        exact ⟨c', hci, hw⟩

/-- DR-061.c11 and c12 (#102): when any later run's change to the file can never be undone,
the refusal says so, names a later run whose change never can be, and says why; it never asks
for a step first. That holds whatever other later runs changed the file, newer ones included. -/
@[dr_claim "DR-061.c11" "DR-061.c12"]
theorem later_unrestorable_change_named (turns : List TurnR) (t : Nat) (p : Path) (fs : FS)
    (r : TurnR) (c : FileChange) (hr : turns[t]? = some r)
    (hc : r.changes.find? (·.path == p) = some c) (i : Nat) (c' : FileChange) (w : String)
    (hi : t < i) (hci : changeAt turns i p = some c') (hw : neverRestorable c' = some w) :
    ∃ n why, undoFile turns t p fs = .skipped p (blockedReason n why) ∧ why ≠ "" ∧ t < n ∧
      ∃ c'', changeAt turns n p = some c'' ∧ neverRestorable c'' = some why := by
  cases hb : blocker turns t p with
  | none =>
    have := scanDown_none hb i (by omega) (changeAt_lt hci)
    rw [hci] at this
    simp [hw] at this
  | some x =>
    obtain ⟨n, why⟩ := x
    have hl : later turns t p = some (.cannot n why) := by unfold later; rw [hb]
    obtain ⟨h1, h2, c'', h3, h4⟩ := unrestorable_later_change_named turns t p fs r c n why hr hc hl
    exact ⟨n, why, h1, neverRestorable_ne_empty h4, h2, c'', h3, h4⟩

/-- The witness of #102, now. With the snapshot cap at 2 bytes standing in for 2 MiB: run 1
edits `todo.txt` and `notes.txt` (`[1]` to `[2]`), run 2 grows `notes.txt` past the cap, so
its change is held unrestorable. The one-file undo of run 1's `notes.txt` is refused, and the
reason now says run 2's change cannot be undone instead of asking for it to be undone first;
run 2's own undo is still refused as too large; and the whole-run undo passes run 2 over,
reverts run 1 (`todo.txt` goes back), leaves `notes.txt` alone with the same reason, and names
run 2's `notes.txt` as passed over. Before #102 this was
`unrestorable_later_change_blocks_forever`, refuting DR-061.c10. -/
theorem unrestorable_later_change_now_passed_over :
    let run1 := observe (observe {} "todo.txt" (snapshot 2 (some [1])) .ok (snapshot 2 (some [2])))
      "notes.txt" (snapshot 2 (some [1])) .ok (snapshot 2 (some [2]))
    let run2 := observe {} "notes.txt" (snapshot 2 (some [2])) .ok (snapshot 2 (some [2, 9, 9]))
    let turns : List TurnR := [{ changes := run1.changes }, { changes := run2.changes }]
    let fs : FS := fun p =>
      if p == "todo.txt" then some [2] else if p == "notes.txt" then some [2, 9, 9] else none
    (undoFile turns 0 "notes.txt" fs).skipReason = some (blockedReason 1 tooLargeReason) ∧
    (undoFile turns 1 "notes.txt" fs).skipReason = some tooLargeReason ∧
    turnToUndo turns = some 0 ∧
    (undoLast turns fs).map (fun u => (u.report, u.passed, u.turn)) =
      some ({ restored := ["todo.txt"],
              skipped := [("notes.txt", blockedReason 1 tooLargeReason)] },
            [("notes.txt", "run 2's change to it cannot be undone: " ++ tooLargeReason)], 0) ∧
    (undoLast turns fs).map (fun u => (u.fs "todo.txt", u.fs "notes.txt")) =
      some (some [1], fs "notes.txt") := by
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
