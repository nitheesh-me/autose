/-
What the runner adds to a stage's input from outside the stages themselves:

* the files the plan names, for Execute (`named_files`, `named_files_section`,
  `src/logic/workflows/named_files.py`, DR-069);
* the run's diff, for Validate (`run_changes`, `_as_on_disk`,
  `src/logic/workflows/run_changes.py`, DR-071);
* the commands run after the last edit (`RequestMemory.note_command`,
  `note_file_changed`, `_track_commands`'s `_FINISHED`, `src/logic/common/memory.py` and
  `src/logic/workflows/staged.py`, DR-072).

The disk is an oracle: which tokens resolve to a workspace file (and under what display path),
how long `read_file`'s view of it is, what a file holds now. Text is `List Char`; `\w` and `\d`
are ASCII here (Python's are Unicode; the differential tests stay in ASCII).
-/
import AutoSEModel.Trace

namespace AutoSE.Pipeline.Inputs

abbrev Str := List Char

/-! ## DR-069: the files the plan names -/

def isW (c : Char) : Bool := c.isAlphanum || c == '_'
/-- `[\w./\-]`. -/
def isPathChar (c : Char) : Bool := isW c || c == '.' || c == '/' || c == '-'

/-- Before #38: the largest `j` with `\w\.\w` starting at `j` in `r`. -/
def lastDot (r : Str) : Option Nat :=
  (List.range r.length).reverse.find? fun j =>
    isW (r.getD j ' ') && r.getD (j + 1) ' ' == '.' && isW (r.getD (j + 2) ' ')

/-- Before #38, `_PATH_LIKE.findall(text)` for `[\w./\-]*\w\.\w+`: at each position the greedy
run of path characters, cut back to the end of the word after its last `\w.\w`; if it has none,
the next position. `fuel` is the text's length. -/
def pathTokensBeforeAux : Nat → Str → List Str
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: cs =>
    let r := (c :: cs).takeWhile isPathChar
    match lastDot r with
    | some j =>
      let k := j + 2 + ((r.drop (j + 2)).takeWhile isW).length
      r.take k :: pathTokensBeforeAux n ((c :: cs).drop k)
    | none => pathTokensBeforeAux n cs

def pathTokensBefore (text : Str) : List Str := pathTokensBeforeAux text.length text

/-- `_KNOWN_NAMES`: files known by a name with no extension. -/
def knownNames : List Str :=
  ["Makefile", "makefile", "GNUmakefile", "Dockerfile", "Containerfile", "Justfile", "justfile",
   "Procfile", "Gemfile", "Rakefile", "Jenkinsfile", "Vagrantfile", "Pipfile"].map String.toList

/-- The last index whose character satisfies `p`. -/
def lastIdx (p : Char → Bool) : Str → Option Nat
  | [] => none
  | c :: cs =>
    match lastIdx p cs with
    | some i => some (i + 1)
    | none => if p c then some 0 else none

/-- The largest `j` with `\w\.\w` starting at `j`. -/
def lastExt : Str → Option Nat
  | [] => none
  | c :: cs =>
    match lastExt cs with
    | some i => some (i + 1)
    | none => if isW c && cs.getD 0 ' ' == '.' && isW (cs.getD 1 ' ') then some 0 else none

def isWOrDash (c : Char) : Bool := isW c || c == '-'

/-- The length of `_PATH_LIKE`'s match at the start of `r`, the rest of a run of path
characters, trying its alternatives in order. `atStart`: the lookbehind `(?<![\w./\-])` holds,
which within a run is only at its first character.
* `[\w./\-]*/[\w./\-]*\w`: up to the last `\w`, if a `/` comes before it;
* `[\w./\-]*\w\.\w+`: up to the end of the word after the last `\w.\w`;
* `\.[\w-]*\w`: a `.`, then up to the last `\w` of the `[\w-]` characters after it;
* the known names followed by none of `[\w/\-]`: since every name is `\w` characters, the word
  `r` starts with is a known name and is not followed by `/` or `-`. -/
def matchLen (atStart : Bool) (r : Str) : Option Nat :=
  match lastIdx isW r with
  | some e =>
    if '/' ∈ r.take e then some (e + 1) else
    match lastExt r with
    | some j => some (j + 2 + ((r.drop (j + 2)).takeWhile isW).length)
    | none =>
      if !atStart then none
      else if r.head? == some '.' then
        (lastIdx isW ((r.drop 1).takeWhile isWOrDash)).map (· + 2)
      else
        let v := r.takeWhile isW
        if v ∈ knownNames && !(r.getD v.length ' ' == '/' || r.getD v.length ' ' == '-')
        then some v.length else none
  | none => none

/-- `findall` within one run of path characters. -/
def scanAux : Nat → Bool → Str → List Str
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, atStart, c :: cs =>
    match matchLen atStart (c :: cs) with
    | some k => (c :: cs).take k :: scanAux n false ((c :: cs).drop k)
    | none => scanAux n false cs

def scan (r : Str) : List Str := scanAux r.length true r

/-- The maximal runs of path characters in a text, in order. -/
def runsAux : Nat → Str → List Str
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: cs =>
    if isPathChar c then (c :: cs.takeWhile isPathChar) :: runsAux n (cs.dropWhile isPathChar)
    else runsAux n cs

def runs (text : Str) : List Str := runsAux text.length text

/-- `_PATH_LIKE.findall(text)`. No alternative matches a character outside `[\w./\-]`, so every
match lies within one run of path characters, and the runs are scanned one by one. -/
@[py_mirror "logic.workflows.named_files._PATH_LIKE"]
def pathTokens (text : Str) : List Str := (runs text).flatMap scan

/-- `named_files`: tokens that resolve to a workspace file, by display path, first mention
first, each once. `resolve` is `workspace.resolve` + `is_file()` + `workspace.display`. -/
@[py_mirror "logic.workflows.named_files.named_files"]
def namedFiles (resolve : Str → Option Str) (text : Str) : List Str :=
  (pathTokens text).foldl (fun acc t =>
    match resolve t with
    | some shown => if shown ∈ acc then acc else acc ++ [shown]
    | none => acc) []

def maxFiles : Nat := 4
def maxChars : Nat := 12000

/-- The `named_files_section` loop: which views are included. `view p` is the length of
`read_file`'s view, or `none` when it starts with `Error`. -/
def selectViews (view : Str → Option Nat) : List Str → List (Str × Nat) → List (Str × Nat)
  | [], acc => acc
  | p :: ps, acc =>
    if acc.length == maxFiles then acc else
    match view p with
    | none => selectViews view ps acc
    | some n =>
      if (acc.map (·.2)).sum + n > maxChars then selectViews view ps acc
      else selectViews view ps (acc ++ [(p, n)])

@[py_mirror "logic.workflows.named_files.named_files_section"]
def namedSection (resolve : Str → Option Str) (view : Str → Option Nat) (text : Str) :
    List (Str × Nat) :=
  selectViews view (namedFiles resolve text) []

theorem selectViews_bounds (view : Str → Option Nat) (ps : List Str) (acc : List (Str × Nat))
    (h1 : acc.length ≤ maxFiles) (h2 : (acc.map (·.2)).sum ≤ maxChars) :
    (selectViews view ps acc).length ≤ maxFiles ∧
    ((selectViews view ps acc).map (·.2)).sum ≤ maxChars ∧
    (∀ x ∈ selectViews view ps acc, x ∈ acc ∨ (x.1 ∈ ps ∧ view x.1 = some x.2)) := by
  induction ps generalizing acc with
  | nil => exact ⟨h1, h2, fun x hx => Or.inl hx⟩
  | cons p ps ih =>
    simp only [selectViews]
    split
    · exact ⟨h1, h2, fun x hx => Or.inl hx⟩
    · rename_i hne
      split
      · obtain ⟨a, b, c⟩ := ih acc h1 h2
        exact ⟨a, b, fun x hx => (c x hx).elim Or.inl (fun h => Or.inr ⟨by simp [h.1], h.2⟩)⟩
      · rename_i n hv
        split
        · obtain ⟨a, b, c⟩ := ih acc h1 h2
          exact ⟨a, b, fun x hx => (c x hx).elim Or.inl (fun h => Or.inr ⟨by simp [h.1], h.2⟩)⟩
        · rename_i hle
          have hl : (acc ++ [(p, n)]).length ≤ maxFiles := by
            simp only [beq_iff_eq] at hne; simp; omega
          have hs : ((acc ++ [(p, n)]).map (·.2)).sum ≤ maxChars := by
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]; omega
          obtain ⟨a, b, c⟩ := ih _ hl hs
          refine ⟨a, b, fun x hx => ?_⟩
          rcases c x hx with h | h
          · simp only [List.mem_append, List.mem_singleton] at h
            rcases h with h | rfl
            · exact Or.inl h
            · exact Or.inr ⟨by simp, hv⟩
          · exact Or.inr ⟨by simp [h.1], h.2⟩

/-- DR-069: at most four files and 12,000 characters; each included file is a whole view of a
file the plan named; when the plan names no existing file, nothing is added. -/
@[dr_claim "DR-069.c3"]
theorem named_section_bounded (resolve : Str → Option Str) (view : Str → Option Nat) (text : Str) :
    (namedSection resolve view text).length ≤ 4 ∧
    ((namedSection resolve view text).map (·.2)).sum ≤ 12000 ∧
    (∀ x ∈ namedSection resolve view text, x.1 ∈ namedFiles resolve text ∧ view x.1 = some x.2) ∧
    (namedFiles resolve text = [] → namedSection resolve view text = []) := by
  obtain ⟨a, b, c⟩ := selectViews_bounds view (namedFiles resolve text) [] (by decide) (by decide)
  refine ⟨a, b, fun x hx => ?_, fun h => by simp [namedSection, h, selectViews]⟩
  rcases c x hx with h | h
  · cases h
  · exact h

/-- DR-069: the files are read as the stage starts: Execute's section is a function of the disk
at that moment (`resolve`, `view`) and the plan, with nothing carried over from an earlier pass.
Two Execute starts that see the same disk see the same section; a changed disk is what they see. -/
@[dr_claim "DR-069.c2"]
theorem section_reads_current_disk (text : Str) (r₁ r₂ : Str → Option Str)
    (v₁ v₂ : Str → Option Nat) (hr : r₁ = r₂) (hv : v₁ = v₂) :
    namedSection r₁ v₁ text = namedSection r₂ v₂ text := by
  subst hr hv; rfl

/-- The witness of #38, before the fix: a path with a directory but no extension
(`scripts/deploy`) was not matched by the old `_PATH_LIKE`, so a plan naming it got nothing,
even though it is a file inside the workspace. -/
theorem extensionless_path_missed :
    pathTokensBefore "Edit scripts/deploy and calc.py".toList = ["calc.py".toList] := by
  decide +kernel

/-- The same plan now: both files are found, in the order named. -/
theorem extensionless_path_now_found :
    pathTokens "Edit scripts/deploy and calc.py".toList =
      ["scripts/deploy".toList, "calc.py".toList] := by
  decide +kernel

/-- What the pattern leaves alone: a bare word, a dotfile or known name inside a longer word,
a known name with more after it, and a path that ends in `/`. -/
theorem bare_words_not_paths :
    pathTokens "run the build MyMakefile Makefile-old x-.cfg scripts/".toList = [] := by
  decide +kernel

/-! ### DR-069.c1: every path-like token is found (#38) -/

/-- A name with an extension: `s` then a `\w`, a `.`, and a word (`calc.py`, `a.py.bak`). -/
def HasExt (t : Str) : Prop :=
  ∃ s a e, t = s ++ a :: '.' :: e ∧ isW a = true ∧ e ≠ [] ∧ ∀ c ∈ e, isW c = true

/-- A dotfile: a `.`, then letters, digits, `_` and `-` (`.gitignore`, `.git-blame-ignore-revs`). -/
def IsDotfile (t : Str) : Prop := ∃ u, t = '.' :: u ∧ ∀ c ∈ u, isWOrDash c = true

/-- DR-069's "path-like token", read as the fix reads it: a token that ends in a letter, digit
or `_`, and has a directory (`scripts/deploy`), an extension (`calc.py`), is a dotfile
(`.gitignore`) or is a name such as `Makefile`. A bare word is not one. -/
def PathLike (t : Str) : Prop :=
  (∃ i x, t = i ++ [x] ∧ isW x = true) ∧
    ('/' ∈ t ∨ HasExt t ∨ IsDotfile t ∨ t ∈ knownNames)

theorem knownNames_words : ∀ n ∈ knownNames, ∀ c ∈ n, isW c = true := by decide +kernel

theorem lastIdx_none (p : Char → Bool) : ∀ (d : Str), (∀ x ∈ d, p x = false) → lastIdx p d = none
  | [], _ => rfl
  | c :: d, h => by
    simp only [lastIdx, lastIdx_none p d (fun x hx => h x (by simp [hx])), h c (by simp)]
    rfl

theorem lastIdx_append (p : Char → Bool) (d : Str) (hd : lastIdx p d = none) :
    ∀ (l : Str), lastIdx p (l ++ d) = lastIdx p l
  | [] => by simp [hd, lastIdx]
  | c :: l => by simp only [List.cons_append, lastIdx, lastIdx_append p d hd l]

theorem lastIdx_last (p : Char → Bool) (x : Char) (hx : p x = true) :
    ∀ (i : Str), lastIdx p (i ++ [x]) = some i.length
  | [] => by simp [lastIdx, hx]
  | c :: i => by simp [lastIdx, lastIdx_last p x hx i]

theorem dots_not_w (dots : Str) (hd : ∀ d ∈ dots, d = '.') : ∀ x ∈ dots, isW x = false := by
  intro x hx; rw [hd x hx]; decide

theorem dots_getD_not_w (dots : Str) (hd : ∀ d ∈ dots, d = '.') (k : Nat) :
    isW (dots.getD k ' ') = false := by
  rw [List.getD_eq_getElem?_getD]
  cases h : dots[k]? with
  | none => decide
  | some y => simp only [Option.getD_some]; exact dots_not_w dots hd y (List.mem_of_getElem? h)

theorem lastExt_dots : ∀ (dots : Str), (∀ d ∈ dots, d = '.') → lastExt dots = none
  | [], _ => rfl
  | d :: ds, hd => by
    have h := lastExt_dots ds (fun x hx => hd x (by simp [hx]))
    rw [hd d (by simp)]; simp only [lastExt, h]; simp [isW]

theorem lastExt_noDot (dots : Str) (hd : ∀ d ∈ dots, d = '.') :
    ∀ (u : Str), '.' ∉ u → lastExt (u ++ dots) = none
  | [], _ => lastExt_dots dots hd
  | c :: u, hu => by
    have ih := lastExt_noDot dots hd u (fun h => hu (by simp [h]))
    simp only [List.cons_append, lastExt, ih]
    cases u with
    | cons c' u' =>
      have : c' ≠ '.' := fun h => hu (by simp [h])
      simp [this]
    | nil =>
      have h1 := dots_getD_not_w dots hd 1
      rw [List.getD_eq_getElem?_getD] at h1
      simp [h1]

theorem not_dot_of_w {c : Char} (h : isW c = true) : c ≠ '.' := by
  rintro rfl; simp [isW] at h

theorem lastExt_ext (dots : Str) (hd : ∀ d ∈ dots, d = '.') (a : Char) (e : Str)
    (ha : isW a = true) (he : e ≠ []) (hw : ∀ c ∈ e, isW c = true) :
    ∀ (s : Str), lastExt (s ++ a :: '.' :: e ++ dots) = some s.length
  | [] => by
    have h0 : lastExt (e ++ dots) = none :=
      lastExt_noDot dots hd e (fun h => not_dot_of_w (hw _ h) rfl)
    obtain ⟨e0, e', rfl⟩ := List.exists_cons_of_ne_nil he
    have h1 : lastExt ('.' :: ((e0 :: e') ++ dots)) = none := by
      simp only [lastExt, h0]; simp [isW]
    simp only [List.nil_append, List.cons_append, lastExt] at h1 ⊢
    rw [h1]; simp [ha, hw e0 (by simp)]
  | c :: s => by
    simp only [List.cons_append, List.append_assoc, lastExt] at *
    have := lastExt_ext dots hd a e ha he hw s
    simp only [List.append_assoc, List.cons_append] at this
    rw [this]; simp

theorem takeWhile_dots (p : Char → Bool) (hp : p '.' = false) (dots : Str)
    (hd : ∀ d ∈ dots, d = '.') : dots.takeWhile p = [] := by
  cases dots with
  | nil => rfl
  | cons d ds => rw [hd d (by simp)]; simp [List.takeWhile, hp]

/-- The match at the start of a run is the whole path-like token, less the full stops that
end it. -/
theorem matchLen_pathLike (t dots : Str) (hd : ∀ d ∈ dots, d = '.') (ht : PathLike t) :
    matchLen true (t ++ dots) = some t.length := by
  obtain ⟨⟨i, x, rfl, hx⟩, hkind⟩ := ht
  have hdn : lastIdx isW dots = none := lastIdx_none isW dots (dots_not_w dots hd)
  have hlast : lastIdx isW (i ++ [x] ++ dots) = some i.length := by
    rw [lastIdx_append isW dots hdn, lastIdx_last isW x hx]
  have htake : (i ++ [x] ++ dots).take i.length = i := by simp
  have hx' : x ≠ '/' := by rintro rfl; simp [isW] at hx
  unfold matchLen
  rw [hlast]
  simp only [htake]
  by_cases hs : '/' ∈ i
  · simp [hs]
  · have hs' : '/' ∉ i ++ [x] := by simp [hs, Ne.symm hx']
    simp only [hs, ↓reduceIte]
    rcases hkind with h | ⟨s, a, e, he, ha, hne, hw⟩ | ⟨u, hu, hw⟩ | hn
    · exact absurd h hs'
    · rw [he, lastExt_ext dots hd a e ha hne hw s]
      simp only []
      have hdrop : (s ++ a :: '.' :: e ++ dots).drop (s.length + 2) = e ++ dots := by
        simp [List.drop_append]
      rw [hdrop, List.takeWhile_append_of_pos hw,
        takeWhile_dots isW (by decide) dots hd]
      simp; omega
    · rw [hu]
      have hnd : '.' ∉ u := fun h => by have := hw _ h; simp [isWOrDash, isW] at this
      have hext : lastExt ('.' :: u ++ dots) = none := by
        simp only [List.cons_append, lastExt, lastExt_noDot dots hd u hnd]; simp [isW]
      rw [hext]
      have htw : (u ++ dots).takeWhile isWOrDash = u := by
        rw [List.takeWhile_append_of_pos hw, takeWhile_dots isWOrDash (by decide) dots hd]
        simp
      cases i with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hu
        rw [hu.1] at hx; simp [isW] at hx
      | cons c i' =>
        simp only [List.cons_append, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        simp only [List.cons_append, List.head?_cons, List.drop_succ_cons, List.drop_zero,
          htw, lastIdx_last isW x hx]
        simp
    · have hw := knownNames_words _ hn
      have hnd : '.' ∉ i ++ [x] := fun h => not_dot_of_w (hw _ h) rfl
      rw [lastExt_noDot dots hd _ hnd]
      have htw : (i ++ [x] ++ dots).takeWhile isW = i ++ [x] := by
        rw [List.takeWhile_append_of_pos hw, takeWhile_dots isW (by decide) dots hd]; simp
      have hhead : (i ++ [x] ++ dots).head? ≠ some '.' := by
        cases i with
        | nil => simp; exact not_dot_of_w hx
        | cons c i' => simp; exact not_dot_of_w (hw c (by simp))
      have hnext : (i ++ [x] ++ dots).getD (i ++ [x]).length ' ' = dots.getD 0 ' ' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      have hn' : (dots.getD 0 ' ' == '/' || dots.getD 0 ' ' == '-') = false := by
        cases dots with
        | nil => decide
        | cons d ds => rw [hd d (by simp)]; simp
      have hh : ((i ++ [x] ++ dots).head? == some '.') = false := by
        simpa using hhead
      simp only [hh, Bool.false_eq_true, ↓reduceIte, Bool.not_true, htw, hnext, hn', hn,
        decide_true, Bool.not_false, Bool.and_self]

theorem pathLike_scanned (t dots : Str) (hd : ∀ d ∈ dots, d = '.') (ht : PathLike t) :
    t ∈ scan (t ++ dots) := by
  have hm := matchLen_pathLike t dots hd ht
  obtain ⟨⟨i, x, hi, _⟩, _⟩ := ht
  cases hw : t ++ dots with
  | nil => subst hi; simp at hw
  | cons c cs =>
    rw [hw] at hm
    simp only [scan, List.length_cons, scanAux, hm]
    have : (c :: cs).take t.length = t := by rw [← hw]; simp
    simp [this]

theorem namedFiles_fold (resolve : Str → Option Str) :
    ∀ (l acc : List Str),
      let r := l.foldl (fun acc t => match resolve t with
        | some shown => if shown ∈ acc then acc else acc ++ [shown]
        | none => acc) acc
      (∀ s ∈ acc, s ∈ r) ∧ (∀ t ∈ l, ∀ s, resolve t = some s → s ∈ r) ∧
      (∀ s ∈ r, s ∈ acc ∨ ∃ t ∈ l, resolve t = some s)
  | [], acc => by simp
  | t :: l, acc => by
    simp only [List.foldl_cons]
    generalize hacc' : (match resolve t with
        | some shown => if shown ∈ acc then acc else acc ++ [shown]
        | none => acc) = acc'
    obtain ⟨h1, h2, h3⟩ := namedFiles_fold resolve l acc'
    have hsub : ∀ s ∈ acc, s ∈ acc' := by
      intro s hs; subst hacc'; split
      · split <;> simp [hs]
      · exact hs
    have hown : ∀ s, resolve t = some s → s ∈ acc' := by
      intro s hs; subst hacc'; rw [hs]; simp only
      split
      · assumption
      · simp
    have hback : ∀ s ∈ acc', s ∈ acc ∨ resolve t = some s := by
      intro s hs; subst hacc'; split at hs
      · rename_i shown hr
        split at hs
        · exact Or.inl hs
        · simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact Or.inl hs
          · exact Or.inr hr
      · exact Or.inl hs
    refine ⟨fun s hs => h1 s (hsub s hs), fun t' ht' s hs => ?_, fun s hs => ?_⟩
    · simp only [List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact h1 s (hown s hs)
      · exact h2 t' ht' s hs
    · rcases h3 s hs with h | ⟨t', ht', hr⟩
      · rcases hback s h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨t, by simp, h⟩
      · exact Or.inr ⟨t', by simp [ht'], hr⟩

/-- DR-069.c1: "AutoSE finds every path-like token in the plan and the ledger, keeps those that
are files inside the workspace". Take any run of path characters in the text, less the full
stops that end it (the end of a sentence): if it is path-like, it is one of `_PATH_LIKE`'s
matches, and when it resolves to a workspace file that file is among the files named. Nothing
else is: every file named is what some match resolves to. Adding each one as `read_file` shows
it, within four files and 12,000 characters, is `named_section_bounded` (DR-069.c3). -/
@[dr_claim "DR-069.c1"]
theorem every_path_like_token_found (resolve : Str → Option Str) (text : Str) :
    (∀ w ∈ runs text, ∀ t dots, w = t ++ dots → (∀ d ∈ dots, d = '.') → PathLike t →
      t ∈ pathTokens text ∧ ∀ s, resolve t = some s → s ∈ namedFiles resolve text) ∧
    (∀ s ∈ namedFiles resolve text, ∃ t ∈ pathTokens text, resolve t = some s) := by
  obtain ⟨_, h2, h3⟩ := namedFiles_fold resolve (pathTokens text) []
  refine ⟨fun w hw t dots hwt hd ht => ?_, fun s hs => ?_⟩
  · have hmem : t ∈ pathTokens text :=
      List.mem_flatMap.mpr ⟨w, hw, hwt ▸ pathLike_scanned t dots hd ht⟩
    exact ⟨hmem, fun s hs => h2 t hmem s hs⟩
  · rcases h3 s hs with h | h
    · simp at h
    · exact h

/-! ## DR-071: the run's diff -/

inductive Disk where
  | file (content : Nat) (tooBig : Bool := false)
  | missing
  | unreadable
  deriving DecidableEq, Repr

structure Change where
  path : Str
  before : Option Nat
  after : Option Nat
  restorable : Bool := true
  /-- `len(change.diff())` once re-read from disk. -/
  diffLen : Nat := 1
  deriving DecidableEq, Repr

/-- `_as_on_disk`. -/
@[py_mirror "logic.workflows.run_changes._as_on_disk"]
def asOnDisk (disk : Disk) (c : Change) : Change :=
  if !c.restorable then c else
  match disk with
  | .missing => { c with after := none }
  | .file x big => if big then c else { c with after := some x }
  | .unreadable => c

structure DiffSection where
  shown : List (Str × Nat)
  leftOut : List Str
  deriving DecidableEq, Repr

def diffBudget : List Change → Nat → DiffSection → DiffSection
  | [], _, acc => acc
  | c :: cs, used, acc =>
    if used + c.diffLen > maxChars then diffBudget cs used { acc with leftOut := acc.leftOut ++ [c.path] }
    else diffBudget cs (used + c.diffLen) { acc with shown := acc.shown ++ [(c.path, c.diffLen)] }

/-- `run_changes`: `none` is an empty section. -/
@[py_mirror "logic.workflows.run_changes.run_changes"]
def runChanges (journal : Option (List (Change × Disk))) : Option DiffSection :=
  match journal with
  | none => none
  | some cs =>
    let current := (cs.map fun (c, d) => asOnDisk d c).filter fun c => c.before != c.after || !c.restorable
    if current.isEmpty then none else some (diffBudget current 0 ⟨[], []⟩)

/-- The characters between the diff fences: the blocks joined by `"\n"`. -/
def fencedLength (s : DiffSection) : Nat := (s.shown.map (·.2)).sum + (s.shown.length - 1)

/-- A restorable change re-read from disk shows the file as it is now. -/
theorem shows_disk_now (c : Change) (x : Nat) (hc : c.restorable = true) :
    (asOnDisk (.file x) c).after = some x := by simp [asOnDisk, hc]

/-- DR-071: "a file put back as it was is not shown". A file too large to snapshot is recorded
as not restorable, and a non-restorable change is always shown, even when the file on disk is
byte for byte what it was before the run. -/
@[dr_refutes "DR-071.c2" 39]
theorem put_back_large_file_shown :
    runChanges (some [(⟨"big.txt".toList, none, none, false, 1⟩, .file 7)]) =
      some ⟨[("big.txt".toList, 1)], []⟩ := by decide +kernel

/-- DR-071: "at most 12,000 characters of diff". Each block is budgeted alone, but the blocks
are joined by newlines inside the fence, so two 6,000-character diffs give 12,001. -/
@[dr_refutes "DR-071.c3" 40]
theorem joined_diff_over_budget :
    let s := runChanges (some [(⟨"a.txt".toList, none, some 1, true, 6000⟩, .file 1),
                               (⟨"b.txt".toList, none, some 2, true, 6000⟩, .file 2)])
    s.map fencedLength = some 12001 := by decide +kernel

/-- DR-071: without a journal there is no section, so Validate's input is as before; with one,
a section exists exactly when some journalled file differs on disk (or could not be snapshot).
Files changed only by a command are not journal entries, so they never appear. -/
@[dr_claim "DR-071.c4"]
theorem no_journal_no_section :
    runChanges none = none ∧
    (∀ cs, (runChanges (some cs)).isSome =
      !((cs.map fun (c, d) => asOnDisk d c).filter
          fun c => c.before != c.after || !c.restorable).isEmpty) := by
  refine ⟨rfl, fun cs => ?_⟩
  simp only [runChanges]
  cases h : ((cs.map fun (c, d) => asOnDisk d c).filter
      fun c => c.before != c.after || !c.restorable).isEmpty <;> simp [h]

/-! ## DR-072: the commands run after the last edit -/

def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `str.strip()`. -/
def strip (s : Str) : Str := ((s.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- `"Exit code: "` reversed. -/
def exitKeyRev : Str := "Exit code: ".toList.reverse

/-- `-?`, read backwards. -/
def dropMinus : Str → Str
  | '-' :: x => x
  | x => x

/-- `(?:^|\n)`, read backwards: the start of the text, or a newline. -/
def lineStart : Str → Bool
  | [] => true
  | c :: _ => c == '\n'

theorem dropMinus_space (z : Str) : dropMinus (' ' :: z) = ' ' :: z := rfl
theorem dropMinus_minus (z : Str) : dropMinus ('-' :: z) = z := rfl

/-- `_FINISHED = re.compile(r"(?:^|\n)Exit code: -?\d+$")` with `.search`: `$` also matches
before one final newline. -/
@[py_mirror "logic.workflows.staged._FINISHED"]
def finished (s : Str) : Bool :=
  let t := if s.getLast? == some '\n' then s.dropLast else s
  let r := t.reverse
  if (r.takeWhile isDigit).isEmpty then false else
  let r1 := r.dropWhile isDigit
  let r2 := dropMinus r1
  if r2.take 11 != exitKeyRev then false else
  lineStart (r2.drop 11)

/-- What `run_command` returns, by the branch that produced it. An exit code is a sign and a
non-empty run of digits, as `str(int)` writes it. -/
inductive CmdResult where
  | ran (stdout stderr : Str) (negative : Bool) (digits : Str)
  /-- `refuse_escaping_command`, or the no-manager background refusal. -/
  | refused (message : Str)
  | timedOut (limit : Str)
  | backgroundRunning (head state shown : Str) (pid : Str)
  | cwdMissing (cwd : Str)
  deriving Repr

def joinNl : List Str → Str
  | [] => []
  | [x] => x
  | x :: xs => x ++ '\n' :: joinNl xs

def exitLine (neg : Bool) (ds : Str) : Str :=
  "Exit code: ".toList ++ (if neg then ['-'] else []) ++ ds

def ranParts (out err : Str) (neg : Bool) (ds : Str) : List Str :=
  (if out.isEmpty then [] else [out]) ++ (if err.isEmpty then [] else ["STDERR:\n".toList ++ err]) ++
    [exitLine neg ds]

@[py_mirror "logic.common.tools.shell.run_command"]
def render : CmdResult → Str
  | .ran out err neg ds => strip (joinNl (ranParts out err neg ds))
  | .refused m => m
  | .timedOut limit => "Error: command timed out after ".toList ++ limit
  | .backgroundRunning head state shown pid =>
    head ++ '\n' :: state ++ ". Its output so far:\n".toList ++ shown ++ "\n\n".toList ++
      "Read more later with process_output(process_id=\"".toList ++ pid ++
      "\"); stop it with stop_process(process_id=\"".toList ++ pid ++
      "\"). It is stopped when this session ends.".toList
  | .cwdMissing cwd => "Error: working directory not found: ".toList ++ cwd

/-! ### Lemmas: a string ending in a non-digit is never `finished` -/

theorem finished_of_last_nondigit (s : Str) (c : Char) (hc : isDigit c = false) (hn : c ≠ '\n') :
    finished (s ++ [c]) = false := by
  have h1 : (s ++ [c]).getLast? = some c := by simp
  have hne : (some c == some '\n') = false := by simp [hn]
  simp only [finished, h1, hne, Bool.false_eq_true, ↓reduceIte, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.takeWhile_cons, hc]
  simp

theorem timed_out_not_kept (limit : Str) (h : ∃ p, limit = p ++ ['s'] ∨ limit = p ++ ['d']) :
    finished (render (.timedOut limit)) = false := by
  obtain ⟨p, h | h⟩ := h <;> subst h <;> simp only [render, ← List.append_assoc] <;>
    exact finished_of_last_nondigit _ _ (by decide) (by decide)

theorem background_not_kept (head state shown pid : Str) :
    finished (render (.backgroundRunning head state shown pid)) = false := by
  have : render (.backgroundRunning head state shown pid) =
      (head ++ '\n' :: state ++ ". Its output so far:\n".toList ++ shown ++ "\n\n".toList ++
      "Read more later with process_output(process_id=\"".toList ++ pid ++
      "\"); stop it with stop_process(process_id=\"".toList ++ pid ++
      "\"). It is stopped when this session ends".toList) ++ ['.'] := by
    simp [render]
  rw [this]
  exact finished_of_last_nondigit _ _ (by decide) (by decide)

/-- The refusals `run_command` can give a model-chosen command without running it. -/
def refusals : List Str :=
  ["Error: command references an absolute path. Use paths relative to the workspace root. This check reads the whole command text, so a leading `/` inside quoted data (JSON, test input) is refused too. If the text needs such a value (a URL path, a cookie `Path=/`), write the code to a script file and run the file instead.".toList,
   "Error: command references the home directory. Use paths relative to the workspace root.".toList,
   "Error: command references a parent path. Use paths relative to the workspace root.".toList,
   "Error: command may not change directories; use the 'cwd' argument instead.".toList,
   "Error: this run cannot keep a command running in the background. Run it without the trailing '&' so it finishes on its own.".toList]

theorem refusals_not_kept : refusals.all (fun m => !finished (render (.refused m))) = true := by
  decide +kernel

/-! ### A finished command always ends in its exit code -/

theorem takeWhile_append_nonsat {p : Char → Bool} (l : Str) (c : Char) (r : Str)
    (hl : ∀ x ∈ l, p x = true) (hc : p c = false) :
    (l ++ c :: r).takeWhile p = l ∧ (l ++ c :: r).dropWhile p = c :: r := by
  induction l with
  | nil => simp [hc]
  | cons x xs ih =>
    have := ih (fun y hy => hl y (by simp [hy]))
    simp [List.takeWhile, List.dropWhile, hl x (by simp), this.1, this.2]

/-- `finished (Y ++ exitLine)` when `Y` is empty or ends a line. -/
theorem finished_exit (y : Str) (neg : Bool) (ds : Str) (hds : ds ≠ [])
    (hd : ∀ x ∈ ds, isDigit x = true) (hy : y.reverse = [] ∨ y.reverse.head? = some '\n') :
    finished (y ++ exitLine neg ds) = true := by
  rcases List.eq_nil_or_concat ds with h0 | ⟨ds', d, rfl⟩
  · exact absurd h0 hds
  simp only [List.concat_eq_append] at hd hds ⊢
  have hdd : isDigit d = true := hd d (by simp)
  have hlast : (y ++ exitLine neg (ds' ++ [d])).getLast? = some d := by
    have : y ++ exitLine neg (ds' ++ [d]) =
        (y ++ "Exit code: ".toList ++ (if neg then ['-'] else []) ++ ds') ++ [d] := by
      simp [exitLine]
    rw [this, List.getLast?_append]; rfl
  have hne : (some d == some '\n') = false := by
    have : d ≠ '\n' := by intro h; subst h; simp [isDigit] at hdd
    simp [this]
  have hrev : (y ++ exitLine neg (ds' ++ [d])).reverse =
      (ds' ++ [d]).reverse ++ ((if neg then ['-'] else []) ++ (exitKeyRev ++ y.reverse)) := by
    cases neg <;> simp [exitLine, exitKeyRev, List.reverse_append]
  have hall : ∀ x ∈ (ds' ++ [d]).reverse, isDigit x = true := by
    intro x hx; exact hd x (List.mem_reverse.mp hx)
  have hk : exitKeyRev = ' ' :: ":edoc tixE".toList := by decide
  have hsplit : ∀ c z', isDigit c = false →
      ((ds' ++ [d]).reverse ++ c :: z').takeWhile isDigit = (ds' ++ [d]).reverse ∧
      ((ds' ++ [d]).reverse ++ c :: z').dropWhile isDigit = c :: z' :=
    fun c z' hc => takeWhile_append_nonsat _ c z' hall hc
  have htake : (exitKeyRev ++ y.reverse).take 11 = exitKeyRev := by
    rw [List.take_append_of_le_length (by decide), show exitKeyRev.take 11 = exitKeyRev by decide]
  have hdrop : (exitKeyRev ++ y.reverse).drop 11 = y.reverse := by
    rw [List.drop_append_of_le_length (by decide), show exitKeyRev.drop 11 = [] by decide]; rfl
  have hnonempty : ((ds' ++ [d]).reverse).isEmpty = false := by simp
  have tail : lineStart y.reverse = true := by
    rcases hy with h | h
    · rw [h]; rfl
    · cases hr : y.reverse with
      | nil => rfl
      | cons c t => rw [hr] at h; simp at h; simp [lineStart, h]
  cases neg
  · have e := hsplit ' ' (":edoc tixE".toList ++ y.reverse) (by decide)
    simp only [hk, List.cons_append] at hrev htake hdrop
    simp only [finished, hlast, hne, Bool.false_eq_true, ↓reduceIte, hrev, List.nil_append, e.1,
      hnonempty, e.2, dropMinus_space, htake, bne_self_eq_false, hdrop, tail]
    simp [hk]
  · have e := hsplit '-' (exitKeyRev ++ y.reverse) (by decide)
    simp only [↓reduceIte, List.cons_append, List.nil_append] at hrev
    simp only [finished, hlast, hne, Bool.false_eq_true, ↓reduceIte, hrev, e.1, hnonempty, e.2,
      dropMinus_minus, htake, bne_self_eq_false, hdrop, tail]

theorem joinNl_snoc (a : List Str) (e : Str) :
    joinNl (a ++ [e]) = if a = [] then e else joinNl a ++ '\n' :: e := by
  induction a with
  | nil => simp [joinNl]
  | cons x xs ih =>
    cases xs with
    | nil => simp [joinNl]
    | cons y ys =>
      simp only [List.cons_append, joinNl] at ih ⊢
      simp at ih ⊢
      rw [ih]

/-- Leading `strip` before an `Exit code` line leaves nothing or a text ending in a newline. -/
theorem lstrip_before_exit (p e : Str) (he : ∃ t, e = 'E' :: t) :
    ∃ q, (q.reverse = [] ∨ q.reverse.head? = some '\n') ∧
      (p ++ '\n' :: e).dropWhile isSpace = q ++ e := by
  obtain ⟨t, rfl⟩ := he
  induction p with
  | nil => exact ⟨[], Or.inl rfl, by simp [List.dropWhile, isSpace]⟩
  | cons c p ih =>
    cases hc : isSpace c
    · refine ⟨c :: p ++ ['\n'], Or.inr (by simp), ?_⟩
      simp [List.dropWhile, hc]
    · obtain ⟨q, hq, h⟩ := ih
      exact ⟨q, hq, by simp [List.dropWhile, hc, h]⟩

theorem rstrip_exit (q : Str) (neg : Bool) (ds' : Str) (d : Char) (hd : isDigit d = true) :
    ((q ++ exitLine neg (ds' ++ [d])).reverse.dropWhile isSpace).reverse =
      q ++ exitLine neg (ds' ++ [d]) := by
  have hsp : isSpace d = false := by
    cases h : isSpace d
    · rfl
    · exfalso
      simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ((((h | h) | h) | h) | h) | h <;> subst h <;> simp [isDigit] at hd
  have : (q ++ exitLine neg (ds' ++ [d])).reverse =
      d :: ((q ++ exitLine neg ds').reverse) := by
    have e : exitLine neg (ds' ++ [d]) = exitLine neg ds' ++ [d] := by simp [exitLine]
    rw [e]; simp
  have e : exitLine neg (ds' ++ [d]) = exitLine neg ds' ++ [d] := by simp [exitLine]
  rw [this]; simp [List.dropWhile, hsp, e]

theorem strip_join_exit (A : List Str) (neg : Bool) (ds' : Str) (d : Char) (hdd : isDigit d = true) :
    ∃ y, (y.reverse = [] ∨ y.reverse.head? = some '\n') ∧
      strip (joinNl (A ++ [exitLine neg (ds' ++ [d])])) = y ++ exitLine neg (ds' ++ [d]) := by
  have he : ∃ t, exitLine neg (ds' ++ [d]) = 'E' :: t := ⟨_, rfl⟩
  have hE : (exitLine neg (ds' ++ [d])).dropWhile isSpace = exitLine neg (ds' ++ [d]) := by
    obtain ⟨t, ht⟩ := he; rw [ht]; simp [List.dropWhile, isSpace]
  rw [joinNl_snoc]
  by_cases hA : A = []
  · rw [if_pos hA]
    refine ⟨[], Or.inl rfl, ?_⟩
    simp only [strip, hE]
    exact rstrip_exit [] neg ds' d hdd
  · rw [if_neg hA]
    obtain ⟨q, hq, h⟩ := lstrip_before_exit (joinNl A) _ he
    refine ⟨q, hq, ?_⟩
    simp only [strip, h]
    exact rstrip_exit q neg ds' d hdd

theorem strip_ran (out err : Str) (neg : Bool) (ds : Str) (hds : ds ≠ []) (hd : ∀ x ∈ ds, isDigit x = true) :
    ∃ y, (y.reverse = [] ∨ y.reverse.head? = some '\n') ∧
      render (.ran out err neg ds) = y ++ exitLine neg ds := by
  rcases List.eq_nil_or_concat ds with h0 | ⟨ds', d, rfl⟩
  · exact absurd h0 hds
  simp only [List.concat_eq_append] at hd ⊢
  exact strip_join_exit _ neg ds' d (hd d (by simp))

/-- DR-072: a result that ends in its exit code is kept; a refusal, a timeout, or a command left
running in the background is not. -/
@[dr_claim "DR-072.c2"]
theorem kept_iff_finished (out err : Str) (neg : Bool) (ds : Str) (hds : ds ≠ [])
    (hd : ∀ x ∈ ds, isDigit x = true) (p : Str) (head state shown pid : Str) :
    finished (render (.ran out err neg ds)) = true ∧
    refusals.all (fun m => !finished (render (.refused m))) = true ∧
    finished (render (.timedOut (p ++ " seconds".toList))) = false ∧
    finished (render (.timedOut "unlimited".toList)) = false ∧
    finished (render (.backgroundRunning head state shown pid)) = false := by
  obtain ⟨y, hy, h⟩ := strip_ran out err neg ds hds hd
  refine ⟨by rw [h]; exact finished_exit y neg ds hds hd hy, refusals_not_kept, ?_, ?_,
    background_not_kept head state shown pid⟩
  · exact timed_out_not_kept _ ⟨p ++ " second".toList, Or.inl (by simp)⟩
  · exact timed_out_not_kept _ ⟨"unlimite".toList, Or.inr (by decide)⟩

/-- Not a DR claim, but `_track_commands`'s own docstring: "Only a result ending in its exit
code counts". A missing working directory is an error that ran nothing, yet the model chose the
`cwd`, so the error text can end in a line that reads like an exit code. -/
theorem cwd_error_can_look_finished :
    finished (render (.cwdMissing "x\nExit code: 0".toList)) = true := by decide +kernel

/-! ### `RequestMemory`'s command list -/

abbrev Cmds := List (Str × Str)

def lastN (n : Nat) (l : Cmds) : Cmds := l.drop (l.length - n)

def ellipsis : Char := '…'

/-- `output = "…" + output[-2000:]` when longer. -/
def trim (o : Str) : Str := if o.length > 2000 then ellipsis :: o.drop (o.length - 2000) else o

@[py_mirror "logic.common.memory.RequestMemory.note_command"]
def noteCommand (cmd out : Str) (m : Cmds) : Cmds := lastN 3 (m ++ [(cmd, trim out)])

@[py_mirror "logic.common.memory.RequestMemory.note_file_changed"]
def noteFileChanged (_m : Cmds) : Cmds := []

/-- `track_changes`' notifying wrapper: an accepted write (a result not starting `Error:`)
notifies `note_file_changed`. -/
@[py_mirror "logic.common.changes.track_changes"]
def afterWrite (path result : Str) (m : Cmds) : Cmds :=
  if !path.isEmpty && !("Error:".toList.isPrefixOf result) then noteFileChanged m else m

/-- DR-072: any accepted write clears what was kept. -/
@[dr_claim "DR-072.c3"]
theorem accepted_write_clears (path result : Str) (m : Cmds) (hp : path ≠ [])
    (hr : "Error:".toList.isPrefixOf result = false) : afterWrite path result m = [] := by
  have : path.isEmpty = false := by cases path <;> simp_all
  simp only [afterWrite, this, hr, Bool.not_false, Bool.and_self, ↓reduceIte, noteFileChanged]

/-- DR-072: at most the last 3 commands, with the last 2,000 characters of each (marked with
one leading `…` when cut). -/
@[dr_claim "DR-072.c4"]
theorem kept_bounded (cmd out : Str) (m : Cmds) (hm : m.length ≤ 3) :
    (noteCommand cmd out m).length ≤ 3 ∧
    (noteCommand cmd out m).getLast? = some (cmd, trim out) ∧
    (trim out = out ∧ out.length ≤ 2000 ∨
      trim out = ellipsis :: out.drop (out.length - 2000) ∧ (out.drop (out.length - 2000)).length = 2000) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [noteCommand, lastN]; omega
  · simp only [noteCommand, lastN]
    rw [List.getLast?_drop]
    simp
    omega
  · unfold trim
    split
    · right; refine ⟨rfl, ?_⟩; simp; omega
    · left; exact ⟨rfl, by omega⟩

/-- DR-072: a command (which may itself change files) never clears what was kept: the commands
before it stay, up to the cap of three. -/
@[dr_claim "DR-072.c7"]
theorem command_does_not_clear (cmd out : Str) (m : Cmds) (x : Str × Str) (hx : m.getLast? = some x) :
    x ∈ noteCommand cmd out m := by
  simp only [noteCommand, lastN]
  rcases List.eq_nil_or_concat m with rfl | ⟨m', y, rfl⟩
  · simp at hx
  · simp at hx; subst hx
    simp only [List.concat_eq_append, List.append_assoc, List.singleton_append]
    rw [List.drop_append_of_le_length (by simp)]
    simp

end AutoSE.Pipeline.Inputs
