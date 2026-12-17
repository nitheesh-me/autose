/-
The batch edit tool, `edit_file` (`src/logic/common/tools/editing.py`), DR-007 as amended by
DR-066.

Text is a list of characters. The file's bytes are abstracted to whether they start with a UTF-8
BOM and the decoded text (`none` when they are not UTF-8); the path check is the
`Workspace.resolve` oracle (`Target.escape`). A call's write is the `Written` value in an `ok`
result, so an `error` result is a call that left the file byte-for-byte unchanged.
-/
import AutoSEModel.Tools

namespace AutoSE.Tools.Edit
open AutoSE.Tools (matchCount pyCount)

abbrev Text := List Char

/-- One element of the `edits` array: a non-object, an object without two strings, or a pair. -/
inductive Entry where
  | notObject
  | notStrings
  | pair (old new : Text)
  deriving DecidableEq, Repr, Inhabited

/-- The `edits` argument: missing, not an array (a string, a dict, a number), or an array. -/
inductive EditsArg where
  | missing
  | notArray
  /-- Text that starts like a JSON array or object but that `_decoded` could not read. -/
  | undecodable
  | array (es : List Entry)
  deriving DecidableEq, Repr

inductive Err where
  | escape | refused | fileNotFound | notFile | missingEdits | notArray | undecodable | emptyBatch
  | tooMany (limit got : Nat) | notUtf8
  | notObject (i : Nat) | notStrings (i : Nat) | emptyOld (i : Nat)
  | oldNotFound (i : Nat) | ambiguous (i count : Nat) | overlap (i j : Nat)
  | noChange (skipped : List Nat) (present : Bool)
  deriving DecidableEq, Repr

/-- `_Replacement`. -/
structure Repl where
  start : Nat
  stop : Nat
  new : Text
  index : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## Line endings -/

/-- `text.replace("\r\n", "\n")`. -/
def crlfToLf : Text → Text
  | '\r' :: '\n' :: rest => '\n' :: crlfToLf rest
  | c :: rest => c :: crlfToLf rest
  | [] => []

/-- `text.replace("\r\n", "")`. -/
def dropCrlf : Text → Text
  | '\r' :: '\n' :: rest => dropCrlf rest
  | c :: rest => c :: dropCrlf rest
  | [] => []

/-- `text.replace("\n", "\r\n")`. -/
def lfToCrlf : Text → Text
  | '\n' :: rest => '\r' :: '\n' :: lfToCrlf rest
  | c :: rest => c :: lfToCrlf rest
  | [] => []

/-- `pat in s`. -/
def isInfix (pat s : Text) : Bool :=
  (List.range (s.length + 1)).any (fun i => pat.isPrefixOf (s.drop i))

/-- `s.index(pat)`, for a `pat` known to occur. -/
def findIdx (s pat : Text) : Nat :=
  ((List.range (s.length + 1)).find? (fun i => pat.isPrefixOf (s.drop i))).getD 0

@[py_mirror "logic.common.tools.editing._is_consistently_crlf"]
def isConsistentlyCrlf (t : Text) : Bool :=
  isInfix ['\r', '\n'] t && !(dropCrlf t).contains '\n'

def norm (crlf : Bool) (t : Text) : Text := if crlf then crlfToLf t else t

/-! ## Planning one entry -/

/-- What `_plan_replacement` decides for one entry, before its index is attached. -/
inductive Step where
  | fail (mk : Nat → Err)
  | noop (old : Text)
  | edit (start stop : Nat) (new : Text)

@[py_mirror "logic.common.tools.editing._plan_replacement"]
def step (content : Text) (crlf : Bool) : Entry → Step
  | .notObject => .fail .notObject
  | .notStrings => .fail .notStrings
  | .pair old new =>
    if (norm crlf old).isEmpty then .fail .emptyOld
    else if norm crlf old == norm crlf new then .noop (norm crlf old)
    else if matchCount content (norm crlf old) == 0 then .fail .oldNotFound
    else if matchCount content (norm crlf old) > 1 then
      -- the number the message gives is `str.count`'s; 1 means "more than once (overlapping)"
      .fail (fun i => .ambiguous i (pyCount content (norm crlf old)))
    else
      .edit (findIdx content (norm crlf old))
        (findIdx content (norm crlf old) + (norm crlf old).length) (norm crlf new)

/-- The `for index, edit in enumerate(edits)` loop: the first problem ends it; a no-op entry
is skipped and remembered with its (normalised) text. -/
def planAll (content : Text) (crlf : Bool) : Nat → List Entry →
    Except Err (List Repl × List (Nat × Text))
  | _, [] => .ok ([], [])
  | i, e :: es =>
    match step content crlf e with
    | .fail mk => .error (mk i)
    | .noop o => (planAll content crlf (i + 1) es).map fun r => (r.1, (i, o) :: r.2)
    | .edit s t n => (planAll content crlf (i + 1) es).map fun r => (⟨s, t, n, i⟩ :: r.1, r.2)

/-- The overlap check over the replacements sorted by start. -/
def firstOverlap : List Repl → Option Err
  | a :: b :: rest => if b.start < a.stop then some (.overlap a.index b.index)
                      else firstOverlap (b :: rest)
  | _ => none

def applyOne (s : Text) (r : Repl) : Text := s.take r.start ++ r.new ++ s.drop r.stop

/-- `for replacement in reversed(ordered)`: back to front. -/
def applyAll (content : Text) (ordered : List Repl) : Text := ordered.reverse.foldl applyOne content

def byStart (a b : Repl) : Bool := decide (a.start ≤ b.start)

/-- The body of `edit_file` after the file is read: plan, refuse, sort, check, apply. -/
def editCore (content : Text) (crlf : Bool) (es : List Entry) : Except Err (Text × Nat × List Nat) :=
  match planAll content crlf 0 es with
  | .error e => .error e
  | .ok (planned, skipped) =>
    if planned.isEmpty then
      .error (.noChange (skipped.map (·.1)) (skipped.all fun s => isInfix s.2 content))
    else
      match firstOverlap (planned.mergeSort byStart) with
      | some e => .error e
      | none => .ok (applyAll content (planned.mergeSort byStart), planned.length,
                     skipped.map (·.1))

/-- `_validate_batch_shape`, with the cap already through `count_limit` (`none` = unlimited). -/
@[py_mirror "logic.common.tools.editing._validate_batch_shape"]
def shape (cap : Option Nat) : EditsArg → Except Err (List Entry)
  | .missing => .error .missingEdits
  | .notArray => .error .notArray
  | .undecodable => .error .undecodable
  | .array [] => .error .emptyBatch
  | .array (e :: es) =>
    match cap with
    | some n => if (e :: es).length > n then .error (.tooMany n (e :: es).length) else .ok (e :: es)
    | none => .ok (e :: es)

/-- Who `_no_change_message` says changed nothing: the one entry, or every entry. -/
def noChangeSubject : List Nat → String
  | [i] => s!"edits[{i}] changes nothing: its old_str and new_str are"
  | _ => "No edit in this batch changes anything: each old_str and new_str are"

/-- `_no_change_message`: a batch that changed nothing, with whether its text is already in the
file. -/
@[py_mirror "logic.common.tools.editing._no_change_message"]
def noChangeMessage (skipped : List Nat) (path : String) (present : Bool) : String :=
  let subject := noChangeSubject skipped
  if !present then
    s!"Error: {subject} identical, and that text is not in {path}. " ++
      "If you meant to change something, send a new_str that differs."
  else
    s!"Error: {subject} identical, and that text is already in {path}. If " ++
      "that is the result you want, the edit is already done: do not send it " ++
      "again, and go on to your next step. If you meant to change it, send a " ++
      "new_str that differs."

/-- The file as `edit_file` finds it. -/
inductive Target where
  | escape
  /-- In AutoSE's settings folder or in git's own folder: `Workspace.settings_refusal` or
  `Workspace.git_refusal` answers. -/
  | refused
  | missing
  | notFile
  | file (bom : Bool) (decoded : Option Text)

/-- What `_write_once` writes. -/
structure Written where
  bom : Bool
  text : Text
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.editing.edit_file" "logic.common.tools.editing._write_once"
  "logic.common.tools.editing._text_of"]
def editFile (t : Target) (cap : Option Nat) (edits : EditsArg) :
    Except Err (Written × Nat × List Nat) :=
  match t with
  | .escape => .error .escape
  | .refused => .error .refused
  | .missing => .error .fileNotFound
  | .notFile => .error .notFile
  | .file bom decoded =>
    match shape cap edits with
    | .error e => .error e
    | .ok es =>
      match decoded with
      | none => .error .notUtf8
      | some original =>
        match editCore (norm (isConsistentlyCrlf original) original)
            (isConsistentlyCrlf original) es with
        | .error e => .error e
        | .ok (updated, n, skipped) =>
          .ok (⟨bom, if isConsistentlyCrlf original then lfToCrlf updated else updated⟩,
               n, skipped)

/-! ## Index-free views -/

abbrev S := Nat × Nat × Text

def strip (r : Repl) : S := (r.start, r.stop, r.new)

def edS (content : Text) (crlf : Bool) (e : Entry) : Option S :=
  match step content crlf e with
  | .edit s t n => some (s, t, n)
  | _ => none

def noopText (content : Text) (crlf : Bool) (e : Entry) : Option Text :=
  match step content crlf e with
  | .noop o => some o
  | _ => none

def fails (content : Text) (crlf : Bool) (e : Entry) : Bool :=
  match step content crlf e with
  | .fail _ => true
  | _ => false

def isNoop (content : Text) (crlf : Bool) (e : Entry) : Bool :=
  match step content crlf e with
  | .noop _ => true
  | _ => false

/-- Indices of the no-op entries, counted from `i`. -/
def noopIdx (content : Text) (crlf : Bool) : Nat → List Entry → List Nat
  | _, [] => []
  | i, e :: es => if isNoop content crlf e then i :: noopIdx content crlf (i + 1) es
                  else noopIdx content crlf (i + 1) es

def byStartS (a b : S) : Bool := decide (a.1 ≤ b.1)

def overlapFreeS : List S → Bool
  | a :: b :: rest => decide (a.2.1 ≤ b.1) && overlapFreeS (b :: rest)
  | _ => true

def applyOneS (s : Text) (r : S) : Text := s.take r.1 ++ r.2.2 ++ s.drop r.2.1

def applyAllS (content : Text) (ordered : List S) : Text := ordered.reverse.foldl applyOneS content

/-! ## Lemmas -/

theorem step_edit_lt {c : Text} {crlf : Bool} {e : Entry} {s t : Nat} {n : Text}
    (h : step c crlf e = .edit s t n) : s < t := by
  cases e with
  | notObject => simp [step] at h
  | notStrings => simp [step] at h
  | pair old new =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            cases hx : norm crlf old with
            | nil => simp [hx] at hne
            | cons _ _ => simp

theorem planAll_ok {c : Text} {crlf : Bool} :
    ∀ (es : List Entry) (i : Nat) (p : List Repl) (sk : List (Nat × Text)),
    planAll c crlf i es = .ok (p, sk) →
      p.map strip = es.filterMap (edS c crlf) ∧ sk.map (·.1) = noopIdx c crlf i es ∧
      sk.map (·.2) = es.filterMap (noopText c crlf) ∧ (∀ r ∈ p, r.start < r.stop) ∧
      (∀ e ∈ es, fails c crlf e = false)
  | [], i, p, sk, h => by
    simp [planAll] at h; obtain ⟨rfl, rfl⟩ := h; simp [noopIdx]
  | e :: es, i, p, sk, h => by
    simp only [planAll] at h
    cases hs : step c crlf e with
    | fail mk => rw [hs] at h; cases h
    | noop o =>
      rw [hs] at h
      cases hr : planAll c crlf (i + 1) es with
      | error x => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; simp [Except.map] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3, h4, h5⟩ := planAll_ok es (i + 1) r.1 r.2 hr
        refine ⟨?_, ?_, ?_, h4, ?_⟩
        · simp [edS, hs, h1]
        · simp [noopIdx, isNoop, hs, h2]
        · simp [noopText, hs, h3]
        · intro x hx; simp at hx; rcases hx with rfl | hx
          · simp [fails, hs]
          · exact h5 x hx
    | edit s t n =>
      rw [hs] at h
      cases hr : planAll c crlf (i + 1) es with
      | error x => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; simp [Except.map] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3, h4, h5⟩ := planAll_ok es (i + 1) r.1 r.2 hr
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [edS, hs, h1, strip]
        · simp [noopIdx, isNoop, hs, h2]
        · simp [noopText, hs, h3]
        · intro x hx; simp at hx; rcases hx with rfl | hx
          · exact step_edit_lt hs
          · exact h4 x hx
        · intro x hx; simp at hx; rcases hx with rfl | hx
          · simp [fails, hs]
          · exact h5 x hx

theorem planAll_of_no_fail {c : Text} {crlf : Bool} :
    ∀ (es : List Entry) (i : Nat), (∀ e ∈ es, fails c crlf e = false) →
      ∃ p sk, planAll c crlf i es = .ok (p, sk)
  | [], i, _ => ⟨[], [], rfl⟩
  | e :: es, i, h => by
    obtain ⟨p, sk, hr⟩ := planAll_of_no_fail es (i + 1) (fun x hx => h x (by simp [hx]))
    have he := h e (by simp)
    simp only [planAll]
    cases hs : step c crlf e with
    | fail mk => simp [fails, hs] at he
    | noop o => exact ⟨p, (i, o) :: sk, by simp [hr, Except.map]⟩
    | edit s t n => exact ⟨⟨s, t, n, i⟩ :: p, sk, by simp [hr, Except.map]⟩

theorem planAll_fail {c : Text} {crlf : Bool} :
    ∀ (es : List Entry) (i : Nat), (∃ e ∈ es, fails c crlf e = true) →
      ∃ x, planAll c crlf i es = .error x
  | [], _, ⟨_, h, _⟩ => by simp at h
  | e :: es, i, ⟨x, hx, hf⟩ => by
    simp only [planAll]
    cases hs : step c crlf e with
    | fail mk => exact ⟨mk i, rfl⟩
    | noop o =>
      simp at hx; rcases hx with rfl | hx
      · simp [fails, hs] at hf
      · obtain ⟨y, hy⟩ := planAll_fail es (i + 1) ⟨x, hx, hf⟩
        exact ⟨y, by simp [hy, Except.map]⟩
    | edit s t n =>
      simp at hx; rcases hx with rfl | hx
      · simp [fails, hs] at hf
      · obtain ⟨y, hy⟩ := planAll_fail es (i + 1) ⟨x, hx, hf⟩
        exact ⟨y, by simp [hy, Except.map]⟩

theorem firstOverlap_none : ∀ l : List Repl,
    firstOverlap l = none ↔ overlapFreeS (l.map strip) = true
  | [] => by simp [firstOverlap, overlapFreeS]
  | [a] => by simp [firstOverlap, overlapFreeS]
  | a :: b :: rest => by
    have ih := firstOverlap_none (b :: rest)
    simp only [List.map_cons] at ih
    simp only [firstOverlap, List.map_cons, overlapFreeS, strip, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases h : b.start < a.stop
    · simp [h]; omega
    · simp only [h, ite_false]; rw [ih]; simp [strip]; omega

theorem overlapFree_of_pairwise : ∀ l : List S,
    l.Pairwise (fun a b => a.2.1 ≤ b.1) → overlapFreeS l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    have h' := List.pairwise_cons.mp h
    simp only [overlapFreeS, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h'.1 b (by simp), overlapFree_of_pairwise (b :: rest) h'.2⟩

theorem applyAll_strip (c : Text) (l : List Repl) : applyAll c l = applyAllS c (l.map strip) := by
  simp only [applyAll, applyAllS, ← List.map_reverse, List.foldl_map]; rfl

theorem sorted_map (planned : List Repl) :
    (planned.mergeSort byStart).map strip = (planned.map strip).mergeSort byStartS :=
  List.map_mergeSort (fun _ _ _ _ => rfl)

/-- A list sorted by start whose neighbours do not overlap, and whose ranges are not empty, has
pairwise disjoint ranges and strictly increasing starts. -/
theorem strict_of_chain : ∀ l : List S, l.Pairwise (fun a b => byStartS a b = true) →
    overlapFreeS l = true → (∀ x ∈ l, x.1 < x.2.1) →
    l.Pairwise (fun a b => a.2.1 ≤ b.1) ∧ l.Pairwise (fun a b => a.1 < b.1)
  | [], _, _, _ => by simp
  | [a], _, _, _ => by simp
  | a :: b :: rest, hp, ho, hl => by
    simp only [overlapFreeS, Bool.and_eq_true, decide_eq_true_eq] at ho
    have hp' := List.pairwise_cons.mp hp
    obtain ⟨ih1, ih2⟩ := strict_of_chain (b :: rest) hp'.2 ho.2
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hab := ho.1
    have hb := hl b (by simp)
    have ha := hl a (by simp)
    refine ⟨List.Pairwise.cons ?_ ih1, List.Pairwise.cons ?_ ih2⟩
    · intro x hx
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx
      · exact hab
      · have := (List.pairwise_cons.mp hp'.2).1 x hx
        simp [byStartS] at this; omega
    · intro x hx
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx
      · omega
      · have := (List.pairwise_cons.mp hp'.2).1 x hx
        simp [byStartS] at this; omega

theorem pairwise_byStartS (l : List S) :
    (l.mergeSort byStartS).Pairwise (fun a b => byStartS a b = true) :=
  List.pairwise_mergeSort (fun a b c h1 h2 => by simp [byStartS] at *; omega)
    (fun a b => by simp [byStartS]; omega) l

/-- What a successful `editCore` is, in terms of the index-free plan `F`. -/
theorem editCore_ok {c : Text} {crlf : Bool} {es : List Entry} {u : Text} {n : Nat}
    {sk : List Nat} (h : editCore c crlf es = .ok (u, n, sk)) :
    es.filterMap (edS c crlf) ≠ [] ∧
      u = applyAllS c ((es.filterMap (edS c crlf)).mergeSort byStartS) ∧
      n = (es.filterMap (edS c crlf)).length ∧ sk = noopIdx c crlf 0 es ∧
      ((es.filterMap (edS c crlf)).mergeSort byStartS).Pairwise (fun a b => a.2.1 ≤ b.1) ∧
      ((es.filterMap (edS c crlf)).mergeSort byStartS).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ e ∈ es, fails c crlf e = false) := by
  unfold editCore at h
  cases hp : planAll c crlf 0 es with
  | error x => rw [hp] at h; cases h
  | ok r =>
    obtain ⟨p, s⟩ := r
    rw [hp] at h
    obtain ⟨h1, h2, _, h4, h5⟩ := planAll_ok es 0 p s hp
    simp only at h
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · rename_i hov
        cases h
        have hov' := (firstOverlap_none _).mp hov
        rw [sorted_map, h1] at hov'
        have hl : ∀ x ∈ (es.filterMap (edS c crlf)).mergeSort byStartS, x.1 < x.2.1 := by
          intro x hx
          have hx' := (List.mergeSort_perm _ byStartS).subset hx
          rw [← h1] at hx'
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx'
          exact h4 r hr
        obtain ⟨hc1, hc2⟩ := strict_of_chain _ (pairwise_byStartS _) hov' hl
        refine ⟨?_, ?_, ?_, h2, hc1, hc2, h5⟩
        · rw [← h1]; cases p with
          | nil => simp at hne
          | cons _ _ => simp
        · rw [applyAll_strip, sorted_map, h1]
        · rw [← h1]; simp

/-- `editCore` gives the same result for any entry list with the same index-free plan. -/
theorem editCore_same_plan {c : Text} {crlf : Bool} {es es' : List Entry} {u : Text} {n : Nat}
    {sk : List Nat} (h : editCore c crlf es = .ok (u, n, sk))
    (hf : ∀ e ∈ es', fails c crlf e = false)
    (hF : es'.filterMap (edS c crlf) = es.filterMap (edS c crlf)) :
    editCore c crlf es' = .ok (u, n, noopIdx c crlf 0 es') := by
  obtain ⟨hne, hu, hn, _, hc1, _, _⟩ := editCore_ok h
  obtain ⟨p, s, hp⟩ := planAll_of_no_fail (c := c) (crlf := crlf) es' 0 hf
  obtain ⟨h1, h2, _, _, _⟩ := planAll_ok es' 0 p s hp
  have hpF : p.map strip = es.filterMap (edS c crlf) := h1.trans hF
  unfold editCore
  rw [hp]
  simp only
  have hpne : p.isEmpty = false := by
    cases p with
    | nil => exact absurd hpF.symm hne
    | cons _ _ => rfl
  rw [hpne]
  simp only [Bool.false_eq_true, ite_false]
  have hov : firstOverlap (p.mergeSort byStart) = none := by
    rw [firstOverlap_none, sorted_map, hpF]
    exact overlapFree_of_pairwise _ hc1
  rw [hov]
  simp only
  rw [applyAll_strip, sorted_map, hpF, ← hu, h2]
  have : p.length = n := by rw [hn, ← hpF]; simp
  rw [this]

