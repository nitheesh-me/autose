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

/-- `(?:[\w.\-]*/)+(?![\w.\-]*/)(?=[\w\-])[\w.\-]*\w` at the start of `r`, the rest of a run of
path characters: the token up to its last `/`, then the part after it, which must not start with
`.` (`(?=[\w\-])`), up to its last `\w`. The negative lookahead stops the match from ending at an
earlier `/`. -/
def dirLen (r : Str) : Option Nat :=
  match lastIdx (· == '/') r with
  | none => none
  | some q =>
    let u := r.drop (q + 1)
    if u.head? == some '.' then none else (lastIdx isW u).map (q + 2 + ·)

/-- The length of `_PATH_LIKE`'s match at the start of `r`, the rest of a run of path
characters, trying its alternatives in order. `atStart`: the lookbehind `(?<![\w./\-])` holds,
which within a run is only at its first character.
* a directory: `dirLen`;
* `[\w./\-]*\w\.\w+`: up to the end of the word after the last `\w.\w`;
* the known names followed by none of `[\w/\-]`: since every name is `\w` characters, the word
  `r` starts with is a known name and is not followed by `/` or `-`. -/
def matchLen (atStart : Bool) (r : Str) : Option Nat :=
  match lastIdx isW r with
  | some _ =>
    match dirLen r with
    | some n => some n
    | none =>
    match lastExt r with
    | some j => some (j + 2 + ((r.drop (j + 2)).takeWhile isW).length)
    | none =>
      if !atStart then none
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

/-- `path_tokens(text)`, which is `_PATH_LIKE.findall(text)`. No alternative matches a character
outside `[\w./\-]`, so every match lies within one run of path characters, and the runs are
scanned one by one. -/
@[py_mirror "logic.workflows.named_files.path_tokens"]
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

/-- What the pattern leaves alone: a bare word, a known name inside a longer word, a dotfile
with no extension (alone or after a directory), a known name with more after it, and a path
that ends in `/`. -/
theorem bare_words_not_paths :
    pathTokens
      "run the build MyMakefile Makefile-old x-.cfg scripts/ .env config/.env ./.env".toList =
      [] := by
  decide +kernel

/-! ### DR-069.c1: every path-like token is found (#38) -/

/-- A name with an extension: `s` then a `\w`, a `.`, and a word (`calc.py`, `a.py.bak`). -/
def HasExt (t : Str) : Prop :=
  ∃ s a e, t = s ++ a :: '.' :: e ∧ isW a = true ∧ e ≠ [] ∧ ∀ c ∈ e, isW c = true

/-- A path with a directory whose last part does not start with a dot (`scripts/deploy`,
`.github/workflows/ci`, but not `config/.env`). -/
def HasDir (t : Str) : Prop := ∃ d s, t = d ++ '/' :: s ∧ '/' ∉ s ∧ s.head? ≠ some '.'

/-- DR-069's "path-like token", read as the fix reads it: a token that ends in a letter, digit
or `_`, and has a directory whose last part does not start with a dot (`scripts/deploy`), an
extension (`calc.py`, `.env.local`), or is a name such as `Makefile`. A bare word is not one,
and neither is a dotfile with no extension (`.env`, `config/.env`). -/
def PathLike (t : Str) : Prop :=
  (∃ i x, t = i ++ [x] ∧ isW x = true) ∧ (HasDir t ∨ HasExt t ∨ t ∈ knownNames)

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

theorem lastIdx_lt (p : Char → Bool) : ∀ (l : Str) (i : Nat), lastIdx p l = some i → i < l.length
  | [], _, h => by simp [lastIdx] at h
  | c :: l, i, h => by
    simp only [lastIdx] at h
    cases hl : lastIdx p l with
    | some j =>
      rw [hl] at h; simp at h
      have := lastIdx_lt p l j hl; simp; omega
    | none =>
      rw [hl] at h; simp only at h
      split at h
      · cases h; simp
      · cases h

theorem lastIdx_append_some (p : Char → Bool) (b : Str) (i : Nat) (hb : lastIdx p b = some i) :
    ∀ (a : Str), lastIdx p (a ++ b) = some (a.length + i)
  | [] => by simp [hb]
  | c :: a => by
    simp only [List.cons_append, lastIdx, lastIdx_append_some p b i hb a, List.length_cons]
    congr 1; omega

/-- A directory match runs to the last `\w` of what follows. -/
theorem dirLen_some (w : Str) (n : Nat) (h : dirLen w = some n) :
    ∃ m, n = m + 1 ∧ lastIdx isW w = some m := by
  unfold dirLen at h
  dsimp only at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · cases h
    · cases hu : lastIdx isW (w.drop (q + 1)) with
      | none => rw [hu] at h; cases h
      | some i =>
        rw [hu] at h; simp only [Option.map_some, Option.some.injEq] at h
        have hlt := lastIdx_lt _ w q hq
        have hw := lastIdx_append_some isW (w.drop (q + 1)) i hu (w.take (q + 1))
        rw [List.take_append_drop] at hw
        refine ⟨q + 1 + i, by omega, ?_⟩
        rw [hw, List.length_take]; congr 1; omega

theorem dirLen_dir (t dots : Str) (hd : ∀ d ∈ dots, d = '.') (i : Str) (x : Char)
    (ht : t = i ++ [x]) (hx : isW x = true) (hdir : HasDir t) : dirLen (t ++ dots) ≠ none := by
  obtain ⟨d, s, rfl, hs, hhead⟩ := hdir
  have hns : lastIdx (· == '/') (s ++ dots) = none := by
    apply lastIdx_none
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have : c ≠ '/' := fun h => hs (h ▸ hc)
      simpa using this
    · rw [hd c hc]; decide
  have hq : lastIdx (· == '/') (d ++ '/' :: s ++ dots) = some d.length := by
    have : d ++ '/' :: s ++ dots = (d ++ ['/']) ++ (s ++ dots) := by simp
    rw [this, lastIdx_append _ _ hns, lastIdx_last _ '/' (by decide)]
  obtain ⟨s', y, rfl⟩ : ∃ s' y, s = s' ++ [y] := by
    rcases List.eq_nil_or_concat s with h | ⟨s', y, h⟩
    · subst h
      have h2 : d ++ ['/'] = i ++ [x] := by rw [← ht]
      obtain ⟨_, h3⟩ := List.append_inj' h2 rfl
      simp only [List.cons.injEq, and_true] at h3
      rw [← h3] at hx; simp [isW] at hx
    · exact ⟨s', y, by simpa using h⟩
  have hxy : y = x := by
    have h2 : (d ++ '/' :: s') ++ [y] = i ++ [x] := by rw [← ht]; simp
    obtain ⟨_, h3⟩ := List.append_inj' h2 rfl
    simpa using h3
  subst hxy
  have hu : (d ++ '/' :: (s' ++ [y]) ++ dots).drop (d.length + 1) = s' ++ [y] ++ dots := by
    simp [List.drop_append]
  have hdn : lastIdx isW dots = none := lastIdx_none isW dots (dots_not_w dots hd)
  unfold dirLen
  rw [hq]
  simp only [hu]
  have hh : ((s' ++ [y] ++ dots).head? == some '.') = false := by
    cases s' with
    | nil => simpa using not_dot_of_w hx
    | cons c s'' => simpa using hhead
  rw [hh, lastIdx_append isW dots hdn, lastIdx_last isW y hx]
  simp

/-- The match at the start of a run is the whole path-like token, less the full stops that
end it. -/
theorem matchLen_pathLike (t dots : Str) (hd : ∀ d ∈ dots, d = '.') (ht : PathLike t) :
    matchLen true (t ++ dots) = some t.length := by
  obtain ⟨⟨i, x, rfl, hx⟩, hkind⟩ := ht
  have hdn : lastIdx isW dots = none := lastIdx_none isW dots (dots_not_w dots hd)
  have hlast : lastIdx isW (i ++ [x] ++ dots) = some i.length := by
    rw [lastIdx_append isW dots hdn, lastIdx_last isW x hx]
  unfold matchLen
  rw [hlast]
  simp only []
  cases hdl : dirLen (i ++ [x] ++ dots) with
  | some n =>
    obtain ⟨m, rfl, hm⟩ := dirLen_some _ n hdl
    rw [hlast] at hm; cases hm
    simp
  | none =>
    simp only []
    rcases hkind with hdir | ⟨s, a, e, he, ha, hne, hw⟩ | hn
    · exact absurd hdl (dirLen_dir _ dots hd i x rfl hx hdir)
    · rw [he, lastExt_ext dots hd a e ha hne hw s]
      simp only []
      have hdrop : (s ++ a :: '.' :: e ++ dots).drop (s.length + 2) = e ++ dots := by
        simp [List.drop_append]
      rw [hdrop, List.takeWhile_append_of_pos hw,
        takeWhile_dots isW (by decide) dots hd]
      simp; omega
    · have hw := knownNames_words _ hn
      have hnd : '.' ∉ i ++ [x] := fun h => not_dot_of_w (hw _ h) rfl
      rw [lastExt_noDot dots hd _ hnd]
      have htw : (i ++ [x] ++ dots).takeWhile isW = i ++ [x] := by
        rw [List.takeWhile_append_of_pos hw, takeWhile_dots isW (by decide) dots hd]; simp
      have hnext : (i ++ [x] ++ dots).getD (i ++ [x]).length ' ' = dots.getD 0 ' ' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      have hn' : (dots.getD 0 ' ' == '/' || dots.getD 0 ' ' == '-') = false := by
        cases dots with
        | nil => decide
        | cons d ds => rw [hd d (by simp)]; simp
      simp only [Bool.not_true, htw, hnext, hn', hn, Bool.false_eq_true, ↓reduceIte,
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

/-- The file at a change's path now. `missing` is a path with no regular file at it, which a
restorable change reads as no `after` (`_as_on_disk`); for a change that is not restorable only a
path that does not exist is `missing`, and a non-file there (a directory) is `unreadable`, since
`file_fingerprint` gives `""` for it. -/
inductive Disk where
  | file (content : Nat) (tooBig : Bool := false)
  | missing
  | unreadable
  deriving DecidableEq, Repr

/-- A side's fingerprint (`fingerprint`, #39): `none` is `""`, not known; `some none` is
`ABSENT`; `some (some x)` the size and SHA-256 of content `x`. The model keeps the content, so
hash collisions are not modelled. -/
abbrev Print := Option (Option Nat)

structure Change where
  path : Str
  before : Option Nat
  after : Option Nat
  restorable : Bool := true
  /-- `len(change.diff())` once re-read from disk. -/
  diffLen : Nat := 1
  /-- `before_print`, `after_print`: kept on a change that is not restorable. -/
  beforePrint : Print := none
  afterPrint : Print := none
  deriving DecidableEq, Repr

/-- `FileChange.original` (`_side_print` of the before side). -/
def Change.original (c : Change) : Print :=
  match c.before with
  | some x => some (some x)
  | none => match c.beforePrint with
    | some x => some x
    | none => if c.restorable then some none else none

/-- `file_fingerprint` of the file on disk: unknown when it cannot be read. -/
@[py_mirror "logic.common.changes.file_fingerprint"]
def diskPrint : Disk → Print
  | .file x _ => some (some x)
  | .missing => some none
  | .unreadable => none

/-- `_longest_backtick_run`: the most backticks in a row anywhere in the text. -/
@[py_mirror "logic.workflows.run_changes._longest_backtick_run"]
def longestBacktickRun (s : List Char) : Nat :=
  (s.foldl (fun (acc : Nat × Nat) c =>
    let run := if c = '`' then acc.2 + 1 else 0
    (max acc.1 run, run)) (0, 0)).1

/-- *n* in lowercase hexadecimal, padded with zeros to *width* digits. -/
def hexPad (n width : Nat) : List Char :=
  let ds := Nat.toDigits 16 n
  List.replicate (width - ds.length) '0' ++ ds

/-- `repr(char)[1:-1]` for a character Python does not print: its escape. -/
def escapeChar (c : Char) : List Char :=
  if c = '\n' then "\\n".toList
  else if c = '\t' then "\\t".toList
  else if c = '\r' then "\\r".toList
  else if c.toNat < 0x100 then "\\x".toList ++ hexPad c.toNat 2
  else if c.toNat < 0x10000 then "\\u".toList ++ hexPad c.toNat 4
  else "\\U".toList ++ hexPad c.toNat 8

/-- `_one_line(path)`: each character `str.isprintable` rejects (*printable*, an oracle: Unicode's
printable classes are Python's) written as its escape. -/
@[py_mirror "logic.workflows.run_changes._one_line"]
def oneLine (printable : Char → Bool) (path : List Char) : List Char :=
  path.flatMap fun c => if printable c then [c] else escapeChar c

/-- `_as_on_disk`: a restorable change re-read from disk; one that is not restorable only learns
the fingerprint of the file now (#39). -/
@[py_mirror "logic.workflows.run_changes._as_on_disk"]
def asOnDisk (disk : Disk) (c : Change) : Change :=
  if !c.restorable then { c with afterPrint := diskPrint disk } else
  match disk with
  | .missing => { c with after := none }
  | .file x big => if big then c else { c with after := some x }
  | .unreadable => c

/-- `_differs`: the file on disk is not what it was before the run. A change that is not
restorable compares fingerprints, and counts as changed when either is unknown. -/
@[py_mirror "logic.workflows.run_changes._differs"]
def differs (c : Change) : Bool :=
  if c.restorable then c.before != c.after
  else !(c.original.isSome && c.original == c.afterPrint)

/-- `_as_on_disk` before #39, untagged: a change that is not restorable was returned as it was. -/
def asOnDiskBefore (disk : Disk) (c : Change) : Change :=
  if !c.restorable then c else
  match disk with
  | .missing => { c with after := none }
  | .file x big => if big then c else { c with after := some x }
  | .unreadable => c

structure DiffSection where
  shown : List (Str × Nat)
  leftOut : List Str
  deriving DecidableEq, Repr

/-- The `run_changes` loop: a block costs its length, plus the newline that joins it to the one
before (#40). A file's content is a number here, so a diff holds no backticks, and the cost of a
fence longer than three (GHSA-7gg8-mr46-3jw5), which only a run of backticks adds, is always 0:
this mirrors the Python for diffs with no run of three or more backticks. -/
def costOf (acc : DiffSection) (c : Change) : Nat :=
  c.diffLen + (if acc.shown.isEmpty then 0 else 1)

def diffBudget : List Change → Nat → DiffSection → DiffSection
  | [], _, acc => acc
  | c :: cs, used, acc =>
    if used + costOf acc c > maxChars then
      diffBudget cs used { acc with leftOut := acc.leftOut ++ [c.path] }
    else diffBudget cs (used + costOf acc c) { acc with shown := acc.shown ++ [(c.path, c.diffLen)] }

/-- The loop before #40, untagged: the joining newlines were not counted. -/
def diffBudgetBefore : List Change → Nat → DiffSection → DiffSection
  | [], _, acc => acc
  | c :: cs, used, acc =>
    if used + c.diffLen > maxChars then
      diffBudgetBefore cs used { acc with leftOut := acc.leftOut ++ [c.path] }
    else diffBudgetBefore cs (used + c.diffLen) { acc with shown := acc.shown ++ [(c.path, c.diffLen)] }

/-- `run_changes`: `none` is an empty section. -/
@[py_mirror "logic.workflows.run_changes.run_changes"]
def runChanges (journal : Option (List (Change × Disk))) : Option DiffSection :=
  match journal with
  | none => none
  | some cs =>
    let current := (cs.map fun (c, d) => asOnDisk d c).filter differs
    if current.isEmpty then none else some (diffBudget current 0 ⟨[], []⟩)

/-- `run_changes` before #40, untagged. -/
def runChangesBefore40 (journal : Option (List (Change × Disk))) : Option DiffSection :=
  match journal with
  | none => none
  | some cs =>
    let current := (cs.map fun (c, d) => asOnDisk d c).filter differs
    if current.isEmpty then none else some (diffBudgetBefore current 0 ⟨[], []⟩)

/-- `run_changes` before #39, untagged: every change that is not restorable was kept. -/
def runChangesBefore (journal : Option (List (Change × Disk))) : Option DiffSection :=
  match journal with
  | none => none
  | some cs =>
    let current := (cs.map fun (c, d) => asOnDiskBefore d c).filter
      fun c => c.before != c.after || !c.restorable
    if current.isEmpty then none else some (diffBudget current 0 ⟨[], []⟩)

/-- The characters between the diff fences: the blocks joined by `"\n"`. -/
def fencedLength (s : DiffSection) : Nat := (s.shown.map (·.2)).sum + (s.shown.length - 1)

/-- A restorable change re-read from disk shows the file as it is now. -/
theorem shows_disk_now (c : Change) (x : Nat) (hc : c.restorable = true) :
    (asOnDisk (.file x) c).after = some x := by simp [asOnDisk, hc]

/-- The #39 witness before the fix, untagged: a file too large to snapshot was recorded as not
restorable, and a non-restorable change was always shown, even when the file on disk was byte
for byte what it was before the run. -/
theorem put_back_large_file_shown_before :
    runChangesBefore (some [(⟨"big.txt".toList, none, none, false, 1, some (some 7),
      some (some 8)⟩, .file 7)]) = some ⟨[("big.txt".toList, 1)], []⟩ := by decide +kernel

/-- The file on disk is what it was before the run. A held `before` is within the snapshot cap,
so a restorable change's file past it (`big`) is never what it was. -/
def putBack (c : Change) (d : Disk) : Prop :=
  if c.restorable then (match d with
    | .file x big => big = false ∧ c.before = some x
    | .missing => c.before = none
    | .unreadable => False)
  else c.original.isSome ∧ diskPrint d = c.original

/-- DR-071.c2: "Reading the disk, not the journal's last write, means a file a command changed
afterwards is shown as it now is. A file put back as it was is not shown." A restorable change
is re-read from the disk, so its after side is the file now; a file put back as it was, past
the snapshot cap or not, does not differ (#39); when every file was put back there is no
section at all; and a change that is not restorable whose file is not known to be as it was is
still shown. -/
@[dr_claim "DR-071.c2"]
theorem put_back_large_file_not_shown :
    (∀ (c : Change) (x : Nat), c.restorable = true → (asOnDisk (.file x) c).after = some x) ∧
    (∀ (c : Change) (d : Disk), putBack c d → differs (asOnDisk d c) = false) ∧
    (∀ cs : List (Change × Disk), (∀ p ∈ cs, putBack p.1 p.2) → runChanges (some cs) = none) ∧
    (∀ (c : Change) (d : Disk), c.restorable = false →
      (c.original = none ∨ diskPrint d ≠ c.original) → differs (asOnDisk d c) = true) := by
  have one : ∀ (c : Change) (d : Disk), putBack c d → differs (asOnDisk d c) = false := by
    intro c d h
    unfold putBack at h
    cases hr : c.restorable
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      have ho : ∀ ap, ({ c with afterPrint := ap } : Change).original = c.original :=
        fun _ => rfl
      have ha : asOnDisk d c = { c with afterPrint := diskPrint d } := by simp [asOnDisk, hr]
      rw [ha]; unfold differs; simp only [ho]; simp [hr, h.1, h.2]
    · simp only [hr, ↓reduceIte] at h
      cases d with
      | file x big => obtain ⟨hb, hx⟩ := h; subst hb; simp [differs, asOnDisk, hr, hx]
      | missing => simp [differs, asOnDisk, hr, h]
      | unreadable => exact h.elim
  refine ⟨fun c x hc => by simp [asOnDisk, hc], one, fun cs h => ?_, fun c d hr hne => ?_⟩
  rotate_left
  · have ho : ∀ ap, ({ c with afterPrint := ap } : Change).original = c.original := fun _ => rfl
    have ha : asOnDisk d c = { c with afterPrint := diskPrint d } := by simp [asOnDisk, hr]
    rw [ha]; unfold differs; simp only [ho]
    rcases hne with h | h
    · simp [hr, h]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      have hb : (c.original == diskPrint d) = false := beq_false_of_ne (Ne.symm h)
      simp [hb]
  simp only [runChanges]
  have : ((cs.map fun (c, d) => asOnDisk d c).filter differs) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    obtain ⟨⟨c', d⟩, hm, rfl⟩ := List.mem_map.mp hc
    simp [one c' d (h _ hm)]
  simp [this]

/-- The same witness now: nothing is shown. -/
theorem put_back_large_file_now :
    runChanges (some [(⟨"big.txt".toList, none, none, false, 1, some (some 7),
      some (some 8)⟩, .file 7)]) = none := by decide +kernel

/-- The #40 witness before the fix, untagged: each block was budgeted alone, but the blocks are
joined by newlines inside the fence, so two 6,000-character diffs gave 12,001. -/
theorem joined_diff_over_budget_before :
    let s := runChangesBefore40
      (some [(⟨"a.txt".toList, none, some 1, true, 6000, none, none⟩, .file 1),
             (⟨"b.txt".toList, none, some 2, true, 6000, none, none⟩, .file 2)])
    s.map fencedLength = some 12001 := by decide +kernel

/-- The loop's invariant: what it has counted is the fenced length so far, never over the cap,
and every change is either shown or named. -/
theorem diffBudget_inv (cs : List Change) (used : Nat) (acc : DiffSection)
    (hu : used = fencedLength acc) (hm : used ≤ maxChars) :
    fencedLength (diffBudget cs used acc) ≤ maxChars ∧
    (diffBudget cs used acc).shown.length + (diffBudget cs used acc).leftOut.length =
      acc.shown.length + acc.leftOut.length + cs.length := by
  induction cs generalizing used acc with
  | nil => exact ⟨hu ▸ hm, by simp [diffBudget]⟩
  | cons c cs ih =>
    by_cases hc : used + costOf acc c > maxChars
    · rw [diffBudget, if_pos hc]
      obtain ⟨h1, h2⟩ := ih used { acc with leftOut := acc.leftOut ++ [c.path] } hu hm
      refine ⟨h1, ?_⟩
      dsimp only at h2 ⊢
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at h2 ⊢
      omega
    · rw [diffBudget, if_neg hc]
      have hu' : used + costOf acc c =
          fencedLength { acc with shown := acc.shown ++ [(c.path, c.diffLen)] } := by
        subst hu
        cases h : acc.shown with
        | nil => simp [fencedLength, costOf, h]
        | cons x xs => simp [fencedLength, costOf, h, List.sum_cons]; omega
      obtain ⟨h1, h2⟩ := ih _ _ hu' (by omega)
      refine ⟨h1, ?_⟩
      dsimp only at h2 ⊢
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at h2 ⊢
      omega

/-- DR-071.c3: "At most 12,000 characters of diff are included; a file whose diff would go over
is named, and Validate reads it itself." The diff between the fences, newlines included, is
never longer than 12,000 characters, and every file that differs is either shown or named; the #40 input now
shows one file and names the other. -/
@[dr_claim "DR-071.c3"]
theorem diff_within_budget :
    (∀ cs s, runChanges (some cs) = some s → fencedLength s ≤ maxChars ∧
      s.shown.length + s.leftOut.length =
        ((cs.map fun (c, d) => asOnDisk d c).filter differs).length) ∧
    (runChanges (some [(⟨"a.txt".toList, none, some 1, true, 6000, none, none⟩, .file 1),
                       (⟨"b.txt".toList, none, some 2, true, 6000, none, none⟩, .file 2)])).map
      (fun s => (fencedLength s, s.leftOut)) = some (6000, ["b.txt".toList]) := by
  refine ⟨fun cs s h => ?_, by decide +kernel⟩
  simp only [runChanges] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := diffBudget_inv _ 0 ⟨[], []⟩ (by simp [fencedLength]) (by simp [maxChars])
    exact ⟨h1, by simpa using h2⟩

/-- DR-071: without a journal there is no section, so Validate's input is as before; with one,
a section exists exactly when some journalled file differs on disk (or could not be snapshot).
Files changed only by a command are not journal entries, so they never appear. -/
@[dr_claim "DR-071.c4"]
theorem no_journal_no_section :
    runChanges none = none ∧
    (∀ cs, (runChanges (some cs)).isSome =
      !((cs.map fun (c, d) => asOnDisk d c).filter differs).isEmpty) := by
  refine ⟨rfl, fun cs => ?_⟩
  simp only [runChanges]
  cases h : ((cs.map fun (c, d) => asOnDisk d c).filter differs).isEmpty <;> simp [h]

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
notifies `note_file_changed` when it changed the file, and otherwise `note_write` through
`on_accept` (#77); both drop the commands kept, which is all this mirror follows. -/
@[py_mirror "logic.common.changes.track_changes" "logic.common.memory.RequestMemory.note_write"]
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
