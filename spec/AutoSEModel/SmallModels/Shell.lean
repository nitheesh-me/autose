/-
The shell confinement check after DR-084: `refuse_escaping_command` and its helpers in
`src/logic/common/tools/shell.py`.

What is modelled exactly:
* `_strip_heredocs`: a line holding `<<TAG` (the regex `<<-?[ \t]*(['"]?)(\w+)\1`, found
  anywhere in the line, quotes included) hides every following line up to a line that is `TAG`
  once stripped;
* `_candidates` (with `_glued_value`), `_refuse_word`, `_resolve`, `_lands_inside` and the two
  loops of `refuse_escaping_command`, over the shell words;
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

/-- `_candidates` before GHSA-xh7p-7qm4-2rm3: the word and an assignment's value only. -/
def candidatesBefore (w : String) : List (List Char) :=
  if w ∈ operators then [] else
  match assignmentValue w.toList with
  | some v => if v = [] then [w.toList] else [w.toList, v]
  | none => [w.toList]

/-- `_glued_value`: after one dash (not two), the ASCII letters and digits of the options, then
the value, when it starts with `/`, `~` or `.` and is not a delimiter (slashes only after `d`, `F`
or `t`: `cut -d/`). -/
@[py_mirror "logic.common.tools.shell._glued_value"]
def gluedValue (w : List Char) : Option (List Char) :=
  match w with
  | '-' :: rest =>
    if rest.head? = some '-' then none else
    let letters := rest.takeWhile Char.isAlphanum
    let v := rest.drop letters.length
    if letters = [] then none else
    match v with
    | c :: _ =>
      if !(c = '/' || c = '~' || c = '.') then none
      else if v.all (· = '/') && ['d', 'F', 't'].contains (letters.getLast?.getD ' ') then none
      else some v
    | [] => none
  | _ => none

/-- `_candidates`: the word, an assignment's value, and a short option's glued value. -/
def candidates (w : String) : List (List Char) :=
  if w ∈ operators then [] else
  candidatesBefore w ++ (match gluedValue w.toList with | some v => [v] | none => [])

inductive Refusal where
  | home | absolute | parent | cd
  deriving DecidableEq, Repr

def isGlob (c : Char) : Bool := c = '*' || c = '?' || c = '[' || c = '{'

/-- `_refuse_word`. `machine first` is `Path("/", first).exists()`. -/
def refuseWord (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (w : List Char) : Option Refusal :=
  if w.head? = some '~' then some .home
  else if String.ofList w ∈ harmlessDevices then none
  else if w.head? = some '/' then
    let first := (w.dropWhile (· = '/')).takeWhile (· ≠ '/')
    let namesMachine := first = [] || first.any isGlob || machine first
    if namesMachine && !landsInside root (resolve w base) then some .absolute else none
  else if (splitSlash w).contains ['.', '.'] && !landsInside root (resolve w base) then
    some .parent
  else none

/-- The first refusal among a list of candidates. -/
def firstRefusal (f : List Char → Option Refusal) : List (List Char) → Option Refusal
  | [] => none
  | c :: cs => match f c with
    | some r => some r
    | none => firstRefusal f cs

/-- The first loop: every word by its candidates, but the one a `cd` goes to. `skip` says this
word is that one, `start` that it begins a command. With `startOnly` (`_is_cd_target`, after
GHSA-xh7p-7qm4-2rm3's review) only a `cd` that begins a command has a target; without it (before),
the word after any `cd` was skipped. -/
def wordsLoop (cands : String → List (List Char)) (startOnly : Bool) (machine : List Char → Bool)
    (root : Option (List (List Char))) (base : List (List Char)) :
    Bool → Bool → List String → Option Refusal
  | _, _, [] => none
  | skip, start, w :: ws =>
    let here := if skip then none
      else firstRefusal (refuseWord machine root base) (cands w)
    match here with
    | some r => some r
    | none => wordsLoop cands startOnly machine root base (w == "cd" && (start || !startOnly))
        (operators.contains w) ws

/-- The second loop: each `cd` and the word after it. -/
def cdLoop (root : Option (List (List Char))) (base : List (List Char)) :
    List String → Option Refusal
  | [] => none
  | w :: ws =>
    if w = "cd" then
      let target := (ws.head?.getD "")
      let target := if target ∈ operators then "" else target
      if target = "" || target = "-" || target = "~" ||
          !landsInside root (resolve target.toList base) then some .cd
      else cdLoop root base ws
    else cdLoop root base ws

/-- `refuse_escaping_command(command, root=root, cwd=base)`, given the command's shell words
(`_words`) and whether `_HOME_VAR` matches it with its here-documents removed. `base` is
`cwd or root`; with no root it is `[]`, which no root-less check can pass anyway. -/
@[py_mirror "logic.common.tools.shell.refuse_escaping_command"
  "logic.common.tools.shell._refuse_word" "logic.common.tools.shell._candidates"
  "logic.common.tools.shell._is_cd_target"
  "logic.common.tools.shell._lands_inside" "logic.common.tools.shell._resolve"]
def refuse (homeVar : Bool) (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (words : List String) : Option Refusal :=
  if homeVar then some .home else
  match wordsLoop candidates true machine root base false true words with
  | some r => some r
  | none => cdLoop root base words

/-- `refuse_escaping_command` before GHSA-xh7p-7qm4-2rm3, with `candidatesBefore` and the word
after any `cd` skipped. -/
def refuseBefore (homeVar : Bool) (machine : List Char → Bool)
    (root : Option (List (List Char))) (base : List (List Char)) (words : List String) :
    Option Refusal :=
  if homeVar then some .home else
  match wordsLoop candidatesBefore false machine root base false true words with
  | some r => some r
  | none => cdLoop root base words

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
