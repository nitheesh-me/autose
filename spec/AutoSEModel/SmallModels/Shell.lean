/-
The shell confinement check after DR-084: `refuse_escaping_command` and its helpers in
`src/logic/common/tools/shell.py`.

What is modelled exactly:
* `_strip_heredocs`: a line holding `<<TAG` (the regex `<<-?[ \t]*(['"]?)(\w+)\1`, found
  anywhere in the line, quotes included) hides every following line up to a line that is `TAG`
  once stripped;
* `_candidates`, `_refuse_word`, `_resolve`, `_lands_inside` and the two loops of
  `refuse_escaping_command`, over the shell words;
* `os.path.normpath` on an absolute path, as components.

What is abstracted:
* the shell words themselves (`shlex` with `punctuation_chars`) are an input, as is whether
  `$HOME`/`${HOME}` occurs in the command with its here-documents removed (`_HOME_VAR`);
* `Path("/", first).exists()` is the oracle `machine`;
* the file system has no symbolic links, so `_lands_inside`'s `resolve()` is the identity on a
  normalised path (the differential tests run in a fresh directory without links);
* character classes are ASCII (`\w` is `[A-Za-z0-9_]`, `strip()` strips ASCII whitespace).
-/
import AutoSEModel.Trace

namespace AutoSE.SmallModels.Shell

/-- Split on `/`, keeping empty parts (Python's `str.split("/")`). -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let rest := splitSlash cs
    if c = '/' then [] :: rest
    else match rest with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- `os.path.normpath` of an absolute path given as components (from `/`): empty and `.` parts
dropped, `..` pops (and stays at `/`). The result is the components, root first. -/
def normAbs (cs : List (List Char)) : List (List Char) :=
  (cs.foldl (fun acc c =>
    if c = [] ∨ c = ['.'] then acc
    else if c = ['.', '.'] then acc.drop 1
    else c :: acc) []).reverse

/-- `_lands_inside`: the normalised path is the root or below it. No root: never inside. -/
def landsInside (root : Option (List (List Char))) (p : List (List Char)) : Bool :=
  match root with
  | none => false
  | some r => r.isPrefixOf (normAbs p)

/-- `_resolve`: an absolute word is itself; anything else is under `base`. A path is its
components after the leading `/`. -/
def resolve (w : List Char) (base : List (List Char)) : List (List Char) :=
  match w with
  | '/' :: rest => splitSlash rest
  | _ => base ++ splitSlash w

def operators : List String := [";", "&", "&&", "|", "||", "(", ")", "<", ">", ">>", "<<"]

def harmlessDevices : List String :=
  ["/dev/null", "/dev/stdin", "/dev/stdout", "/dev/stderr", "/dev/zero", "/dev/random",
   "/dev/urandom"]

/-- `\w` on ASCII. -/
def isWord (c : Char) : Bool := c.isAlphanum || c = '_'

/-- `_ASSIGNMENT`'s value: `\A-{0,2}[A-Za-z_][\w.-]*=(?P<value>.*)\Z`. -/
def assignmentValue (w : List Char) : Option (List Char) :=
  let dashes := (w.takeWhile (· = '-')).length
  let rest := w.drop dashes
  if dashes > 2 then none else
  match rest with
  | c :: cs =>
    if c.isAlpha || c = '_' then
      let name := cs.takeWhile fun d => isWord d || d = '.' || d = '-'
      match cs.drop name.length with
      | '=' :: v => some v
      | _ => none
    else none
  | [] => none

/-- `_candidates`. -/
def candidates (w : String) : List (List Char) :=
  if w ∈ operators then [] else
  match assignmentValue w.toList with
  | some v => if v = [] then [w.toList] else [w.toList, v]
  | none => [w.toList]

inductive Refusal where
  | home | absolute | parent | cd
  deriving DecidableEq, Repr

def isGlob (c : Char) : Bool := c = '*' || c = '?' || c = '[' || c = '{'

/-- `_could_be_parent(segment)`: `..`, or a segment `parentLike` says the shell could expand
to `..` (an oracle, like `machine`: `.[.]`, `.*`, `.{.,}`; GHSA-h364-hrpq-qcrq). -/
def couldBeParent (parentLike : List Char → Bool) (s : List Char) : Bool :=
  s = ['.', '.'] || parentLike s

/-- `_as_parents(word)`: every segment that could be `..` written as `..`. -/
def asParents (parentLike : List Char → Bool) (w : List Char) : List Char :=
  ['/'].intercalate ((splitSlash w).map fun s => if couldBeParent parentLike s then ['.', '.'] else s)

theorem splitSlash_ne_nil (w : List Char) : splitSlash w ≠ [] := by
  cases w with
  | nil => simp [splitSlash]
  | cons c cs =>
    simp only [splitSlash]
    split
    · simp
    · split <;> simp

theorem intercalate_splitSlash (w : List Char) : ['/'].intercalate (splitSlash w) = w := by
  induction w with
  | nil => simp [splitSlash]
  | cons c cs ih =>
    simp only [splitSlash]
    split
    · rename_i hc
      subst hc
      have hne := splitSlash_ne_nil cs
      obtain ⟨x, xs, hx⟩ : ∃ x xs, splitSlash cs = x :: xs := by
        cases h : splitSlash cs with
        | nil => exact absurd h hne
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [hx] at ih ⊢
      simp [List.intercalate_cons_cons, ih]
    · split
      · rename_i x xs hx
        rw [hx] at ih
        cases xs with
        | nil => simp at ih ⊢; exact ih
        | cons y ys => simp [List.intercalate_cons_cons] at ih ⊢; exact ih
      · rename_i hx; exact absurd hx (splitSlash_ne_nil cs)

/-- With no pattern that could be `..`, `_as_parents` leaves a word as it is. -/
theorem asParents_none (w : List Char) : asParents (fun _ => false) w = w := by
  unfold asParents couldBeParent
  have : ((splitSlash w).map fun s =>
      if (decide (s = ['.', '.']) || false) = true then ['.', '.'] else s) = splitSlash w := by
    conv => rhs; rw [← List.map_id (splitSlash w)]
    apply List.map_congr_left
    intro s _
    by_cases h : s = ['.', '.'] <;> simp [h]
  rw [this, intercalate_splitSlash]

/-- `_refuse_word`. `machine first` is `Path("/", first).exists()`. -/
def refuseWord (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (w : List Char) (parentLike : List Char → Bool := fun _ => false) :
    Option Refusal :=
  if w.head? = some '~' then some .home
  else if String.ofList w ∈ harmlessDevices then none
  else if w.head? = some '/' then
    let first := (w.dropWhile (· = '/')).takeWhile (· ≠ '/')
    let namesMachine := first = [] || first.any isGlob || machine first
    if namesMachine && !landsInside root (resolve w base) then some .absolute else none
  else if (splitSlash w).any (couldBeParent parentLike) &&
      !landsInside root (resolve (asParents parentLike w) base) then
    some .parent
  else none

/-- **DR-084.c16.** A path segment the shell could expand to `..` counts as `..`: a relative
word with such a segment is refused when, read with it as `..`, it lands outside the
workspace (GHSA-h364-hrpq-qcrq). -/
@[dr_claim "DR-084.c16"]
theorem could_be_parent_refused (machine parentLike : List Char → Bool)
    (root : Option (List (List Char))) (base : List (List Char)) (w : List Char)
    (h1 : w.head? ≠ some '~') (h2 : String.ofList w ∉ harmlessDevices) (h3 : w.head? ≠ some '/')
    (hs : (splitSlash w).any (couldBeParent parentLike) = true)
    (hout : landsInside root (resolve (asParents parentLike w) base) = false) :
    refuseWord machine root base w parentLike = some .parent := by
  simp [refuseWord, h1, h2, h3, hs, hout]

/-- The first refusal among a list of candidates. -/
def firstRefusal (f : List Char → Option Refusal) : List (List Char) → Option Refusal
  | [] => none
  | c :: cs => match f c with
    | some r => some r
    | none => firstRefusal f cs

/-- The first loop: every word not right after `cd`, by its candidates. -/
def wordsLoop (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (parentLike : List Char → Bool := fun _ => false) :
    Option String → List String → Option Refusal
  | _, [] => none
  | prev, w :: ws =>
    let here := if prev = some "cd" then none
      else firstRefusal (fun c => refuseWord machine root base c parentLike) (candidates w)
    match here with
    | some r => some r
    | none => wordsLoop machine root base parentLike (some w) ws

/-- The second loop: each `cd` and the word after it. -/
def cdLoop (root : Option (List (List Char))) (base : List (List Char))
    (parentLike : List Char → Bool := fun _ => false) : List String → Option Refusal
  | [] => none
  | w :: ws =>
    if w = "cd" then
      let target := (ws.head?.getD "")
      let target := if target ∈ operators then "" else target
      if target = "" || target = "-" || target = "~" ||
          !landsInside root (resolve (asParents parentLike target.toList) base) then some .cd
      else cdLoop root base parentLike ws
    else cdLoop root base parentLike ws

/-- `refuse_escaping_command(command, root=root, cwd=base)`, given the command's shell words
(`_words`) and whether `_HOME_VAR` matches it with its here-documents removed. `base` is
`cwd or root`; with no root it is `[]`, which no root-less check can pass anyway. -/
@[py_mirror "logic.common.tools.shell.refuse_escaping_command"
  "logic.common.tools.shell._refuse_word" "logic.common.tools.shell._candidates"
  "logic.common.tools.shell._as_parents"
  "logic.common.tools.shell._lands_inside" "logic.common.tools.shell._resolve"]
def refuse (homeVar : Bool) (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (words : List String)
    (parentLike : List Char → Bool := fun _ => false) : Option Refusal :=
  if homeVar then some .home else
  match wordsLoop machine root base parentLike none words with
  | some r => some r
  | none => cdLoop root base parentLike words

/-- `cat .[.]/secret.txt` from the root `/w` is refused once `.[.]` is known to be `..`, and
`cd .[.]` is refused as leaving the workspace; `cat src/.[.]/x` stays inside. -/
example :
    let pl : List Char → Bool := fun s => s = ".[.]".toList
    refuse false (fun _ => false) (some ["w".toList]) ["w".toList] ["cat", ".[.]/secret.txt"] pl =
      some .parent ∧
    refuse false (fun _ => false) (some ["w".toList]) ["w".toList] ["cd", ".[.]"] pl = some .cd ∧
    refuse false (fun _ => false) (some ["w".toList]) ["w".toList] ["cat", "src/.[.]/x"] pl = none := by
  decide +kernel

/-! ## `_strip_heredocs` -/

/-- Match `<<-?[ \t]*(['"]?)(\w+)\1` at the start of `cs` (which begins with `<<`): the tag
and what follows the match. -/
def heredocAt (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | '<' :: '<' :: rest =>
    let tryFrom (r : List Char) : Option (List Char × List Char) :=
      let r := r.dropWhile (fun c => c = ' ' || c = '\t')
      let attempt (q : Option Char) (r : List Char) : Option (List Char × List Char) :=
        let tag := r.takeWhile isWord
        if tag = [] then none else
        let after := r.drop tag.length
        match q with
        | none => some (tag, after)
        | some qc => match after with
          | d :: more => if d = qc then some (tag, more) else none
          | [] => none
      match r with
      | q :: r' => if q = '\'' || q = '"' then
          (match attempt (some q) r' with | some m => some m | none => attempt none r)
        else attempt none r
      | [] => none
    match rest with
    | '-' :: r => (match tryFrom r with | some m => some m | none => tryFrom rest)
    | _ => tryFrom rest
  | _ => none

/-- Every tag `_HEREDOC.finditer` finds in a line, left to right, without overlap. -/
def heredocTags : List Char → Nat → List (List Char)
  | _, 0 => []
  | [], _ => []
  | c :: cs, fuel + 1 =>
    match heredocAt (c :: cs) with
    | some (tag, after) => tag :: heredocTags after fuel
    | none => heredocTags cs fuel

def isAsciiWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n' || c = '\x0b' || c = '\x0c'

def stripWs (l : List Char) : List Char :=
  ((l.dropWhile isAsciiWs).reverse.dropWhile isAsciiWs).reverse

/-- Skip lines up to and including the one that is `tag` once stripped. -/
def skipBody (tag : List Char) : List (List Char) → List (List Char)
  | [] => []
  | l :: ls => if stripWs l = tag then ls else skipBody tag ls

/-- `_strip_heredocs` over the command's lines. -/
@[py_mirror "logic.common.tools.shell._strip_heredocs"]
def stripHeredocs : List (List Char) → Nat → List (List Char)
  | _, 0 => []
  | [], _ => []
  | l :: ls, fuel + 1 =>
    let tags := heredocTags l (l.length + 1)
    let rest := tags.foldl (fun acc t => skipBody t acc) ls
    l :: stripHeredocs rest fuel

end AutoSE.SmallModels.Shell
