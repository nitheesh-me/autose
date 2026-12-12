/-
The shell confinement check after DR-084, GHSA-xh7p-7qm4-2rm3 and GHSA-29vr-ww96-qrqg:
`refuse_escaping_command` and its helpers in `src/logic/common/tools/shell.py`.

What is modelled exactly:
* `_split_heredocs` over the command's characters: quotes (`'…'`, `"…"`, `$'…'`), backslashes
  (a backslash-newline keeps the word going), comments and here-strings (`<<<`), each `<<`
  delimiter word with its quotes removed (none for one with `\`, `$` or a backtick), the bodies
  up to the line that is exactly the delimiter (after its tabs for `<<-`), giving up on the syntax of
  `_NESTED_SYNTAX` or on more than `_MAX_HEREDOCS` here-documents; and `_heredoc_program`;
* `_candidates` (with `_glued_value`), `_refuse_inner_text`, `_refuse_word` (with
  `_brace_alternatives`, `_as_parents` and `fnmatch.fnmatchcase` on `..`), `_resolve`,
  `_lands_inside`, `_cd_target`, `_scripts_run_by_a_shell`, the two loops of `_refuse_command`
  over the shell words (`refuse`), and `_refuse_command` itself (`refuseCommand`);
* `os.path.normpath` on an absolute path, as components; `Path(word).name` (`baseName`).

What is abstracted:
* the shell words of a text (`_shell_words`: `_join_continuations`, `_mask_quoted_globs`, then
  `shlex` with `punctuation_chars`) are an oracle `wordsOf`, as is whether `$HOME`/`${HOME}`
  occurs in it (`_HOME_VAR`);
* `Path("/", first).exists()` is the oracle `machine`;
* `_refuse_handed_strings` (string literals of program text that shows a hand-off to a shell,
  checked as commands) is not modelled; the differential tests' text has no such hand-off;
* the file system has no symbolic links, so `_lands_inside`'s `resolve()` is the identity on a
  normalised path (the differential tests run in a fresh directory without links);
* character classes are ASCII (`\w` is `[A-Za-z0-9_]`, `\s` and `strip()` are ASCII
  whitespace); `fnmatch` is modelled for `*`, `?` and bracket classes (`!`, ranges).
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

def operators : List String := [";", "&", "&&", "|", "||", "(", ")", "<", ">", ">>", "<<", "\n"]

/-- `_COMMAND_STARTS`: the operators after which a command starts (not the redirections). -/
def commandStarts : List String := [";", "&", "&&", "|", "||", "(", ")", "\n"]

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

/-- The word and an assignment's value (all `_candidates` read before GHSA-xh7p-7qm4-2rm3). -/
def candidatesEq (w : String) : List (List Char) :=
  if w ∈ operators then [] else
  match assignmentValue w.toList with
  | some v => if v = [] then [w.toList] else [w.toList, v]
  | none => [w.toList]

/-- `_glued_value`: after one dash (not two), the ASCII letters and digits of the options, then
the value, when it starts with `/`, `~` or `.`. -/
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
      if c = '/' || c = '~' || c = '.' then some v else none
    | [] => none
  | _ => none

/-- `_candidates`: the word, an assignment's value, and a short option's glued value. -/
def candidates (w : String) : List (List Char) :=
  if w ∈ operators then [] else
  candidatesEq w ++ (match gluedValue w.toList with | some v => [v] | none => [])

inductive Refusal where
  | home | absolute | parent | cd | nested | braces
  deriving DecidableEq, Repr

def isGlob (c : Char) : Bool := c = '*' || c = '?' || c = '[' || c = '{'

/-! ## `fnmatch.fnmatchcase`, for asking whether a glob part can match `..` -/

/-- After a `[`: the class's text and what follows its `]`, as `fnmatch.translate` finds them
(an `!` and then a `]` right after the `[` belong to the class). `none`: the `[` is literal. -/
def classEnd (ps : List Char) : Option (List Char × List Char) :=
  let k0 := if ps.head? = some '!' then 1 else 0
  let k1 := if (ps.drop k0).head? = some ']' then k0 + 1 else k0
  let tail := ps.drop k1
  let body := tail.takeWhile (· ≠ ']')
  if body.length = tail.length then none
  else some (ps.take (k1 + body.length), tail.drop (body.length + 1))

/-- Whether `c` is in a class's set: single characters and ranges `a-z`. -/
def inSet (c : Char) : List Char → Bool
  | x :: '-' :: y :: rest => (x ≤ c && c ≤ y) || inSet c rest
  | x :: rest => x == c || inSet c rest
  | [] => false

def classHas (content : List Char) (c : Char) : Bool :=
  match content with
  | '!' :: rest => !inSet c rest
  | _ => inSet c content

def globMatch : Nat → List Char → List Char → Bool
  | 0, _, _ => false
  | _ + 1, [], s => s.isEmpty
  | n + 1, '*' :: ps, s =>
    globMatch n ps s || (match s with | [] => false | _ :: t => globMatch n ('*' :: ps) t)
  | n + 1, '?' :: ps, s => match s with | [] => false | _ :: t => globMatch n ps t
  | n + 1, '[' :: ps, s =>
    match classEnd ps with
    | some (cls, rest) => match s with
      | [] => false
      | c :: t => classHas cls c && globMatch n rest t
    | none => match s with
      | c :: t => c == '[' && globMatch n ps t
      | [] => false
  | n + 1, p :: ps, s => match s with
    | c :: t => p == c && globMatch n ps t
    | [] => false

/-- `_may_be_parent`: a glob part not led by `*` or `?` that matches `..`. -/
def mayBeParent (part : List Char) : Bool :=
  part.any isGlob && part.head? ≠ some '*' && part.head? ≠ some '?' &&
    globMatch (part.length + 4) part ['.', '.']

def joinSlash : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: ps => p ++ '/' :: joinSlash ps

/-- `_as_parents`: every glob part that can match `..` (quoted glob characters reach the model
made literal by `_mask_quoted_globs`, inside the `wordsOf` oracle). -/
def asParents (w : List Char) : List Char :=
  if w.any isGlob then joinSlash ((splitSlash w).map fun p => if mayBeParent p then ['.', '.'] else p)
  else w

/-! ## `_brace_alternatives` -/

/-- `_BRACES` matched at a `{`: the list inside and what follows the `}`. -/
def braceAt : List Char → Option (List Char × List Char)
  | '{' :: cs =>
    let run := cs.takeWhile fun c => c ≠ '{' && c ≠ '}'
    match cs.drop run.length with
    | '}' :: rest => if run.contains ',' then some (run, rest) else none
    | _ => none
  | _ => none

/-- `_BRACES.search`: what comes before the match, the list inside it, what follows it. -/
def braceSearch : List Char → Option (List Char × List Char × List Char)
  | [] => none
  | c :: cs => match braceAt (c :: cs) with
    | some (inner, rest) => some ([], inner, rest)
    | none => (braceSearch cs).map fun (p, i, r) => (c :: p, i, r)

/-- `str.split(",")`. -/
def splitComma : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let rest := splitComma cs
    if c = ',' then [] :: rest
    else match rest with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- `_brace_alternatives`: `pending` with its last element first, `done` reversed. -/
def braceAlts : Nat → List (List Char) → List (List Char) → Option (List (List Char))
  | 0, _, _ => none
  | _ + 1, [], done => some done.reverse
  | n + 1, top :: stack, done =>
    match braceSearch top with
    | none =>
      let done := top :: done
      if stack.length + done.length > 64 then none else braceAlts n stack done
    | some (p, inner, s) =>
      let stack := ((splitComma inner).map fun ch => p ++ ch ++ s).reverse ++ stack
      if stack.length + done.length > 64 then none else braceAlts n stack done

/-! ## `_refuse_word` -/

/-- `_refuse_word` after its brace step: the view of the word decides. `machine first` is
`Path("/", first).exists()`. -/
def refuseView (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (w : List Char) : Option Refusal :=
  if w.head? = some '~' then some .home
  else if String.ofList w ∈ harmlessDevices then none
  else
    let view := asParents w
    if w.head? = some '/' then
      let first := (w.dropWhile (· = '/')).takeWhile (· ≠ '/')
      let namesMachine := first = [] || first.any isGlob || machine first
      if namesMachine && !landsInside root (resolve view base) then some .absolute else none
    else if (splitSlash view).contains ['.', '.'] && !landsInside root (resolve view base) then
      some .parent
    else none

/-- The first refusal among a list of candidates. -/
def firstRefusal (f : List Char → Option Refusal) : List (List Char) → Option Refusal
  | [] => none
  | c :: cs => match f c with
    | some r => some r
    | none => firstRefusal f cs

/-- `_refuse_word`: a word with brace lists is refused when one of the words they expand to is,
or when they expand to more than 64. -/
def refuseWord (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (w : List Char) : Option Refusal :=
  if w.head? = some '~' then some .home
  else if String.ofList w ∈ harmlessDevices then none
  else
    let fromBraces : Option Refusal :=
      if w.contains '{' then
        match braceAlts 200 [w] [] with
        | none => some .braces
        | some alts => firstRefusal (refuseView machine root base) (alts.filter (· ≠ w))
      else none
    match fromBraces with
    | some r => some r
    | none => refuseView machine root base w

/-! ## `_refuse_inner_text` -/

/-- The separators of `_INNER_TOKEN` (`[^\s'"`(),;:=<>|&{}\[\]!\\]+`), with ASCII whitespace. -/
def isInnerSep (c : Char) : Bool :=
  [' ', '\t', '\n', '\r', '\x0b', '\x0c', '\'', '"', '`', '(', ')', ',', ';', ':', '=', '<', '>',
   '|', '&', '{', '}', '[', ']', '!', '\\', '$'].contains c

/-- `_INNER_TOKEN.finditer`: each piece with the character before and after it. `prev` is the
last separator seen, `cur` the piece so far, reversed. -/
def pieces (prev : Option Char) (cur : List Char) :
    List Char → List (List Char × Option Char × Option Char)
  | [] => if cur = [] then [] else [(cur.reverse, prev, none)]
  | c :: cs =>
    if isInnerSep c then
      (if cur = [] then [] else [(cur.reverse, prev, some c)]) ++ pieces (some c) [] cs
    else pieces prev (c :: cur) cs

def isQuoteChar : Option Char → Bool
  | some '\'' => true
  | some '"' => true
  | _ => false

/-- `_refuse_inner_text(text, word=word)`. -/
def refuseInner (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (text : List Char) (word : Bool := true) : Option Refusal :=
  go (pieces none [] text)
where
  go : List (List Char × Option Char × Option Char) → Option Refusal
  | [] => none
  | (t, b, a) :: rest =>
    if word && t = text then go rest
    else if t.head? = some '~' then
      if ['~', '/'].isPrefixOf t || (t = ['~'] && isQuoteChar b && isQuoteChar a) then some .home
      else go rest
    else if t.all (· = '/') then go rest
    else match firstRefusal (refuseWord machine root base) (candidates (String.ofList t)) with
      | some r => some r
      | none => go rest

/-! ## The two loops over the words -/

/-- The first loop: every word by its candidates, then its inner pieces; a `cd`'s target too (the
`cd` check judges where a `cd` goes). -/
def wordsLoop (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) : List String → Option Refusal
  | [] => none
  | w :: ws =>
    let here := match firstRefusal (refuseWord machine root base) (candidates w) with
      | some r => some r
      | none => refuseInner machine root base w.toList
    match here with
    | some r => some r
    | none => wordsLoop machine root base ws

/-- `_cd_target`: the word after `cd`'s options (`-P`, `--`), "" for an operator or none. -/
def cdTarget : List String → String
  | [] => ""
  | w :: ws =>
    if w.toList.head? = some '-' && w ≠ "-" then cdTarget ws
    else if w ∈ operators then "" else w

/-- The second loop: each `cd` and where it goes. -/
def cdLoop (root : Option (List (List Char))) (base : List (List Char)) :
    List String → Option Refusal
  | [] => none
  | w :: ws =>
    if w = "cd" then
      let target := cdTarget ws
      if target = "" || target = "-" || target.toList.head? = some '~' ||
          !landsInside root (resolve (asParents target.toList) base) then some .cd
      else cdLoop root base ws
    else cdLoop root base ws

/-- The two loops of `_refuse_command`, given the command's shell words (`_shell_words` of the
command with its here-document bodies taken out) and whether `_HOME_VAR` matches it. `base` is
`cwd or root`; with no root it is `[]`, which no root-less check can pass anyway. -/
@[py_mirror "logic.common.tools.shell._refuse_word" "logic.common.tools.shell._candidates"
  "logic.common.tools.shell._lands_inside" "logic.common.tools.shell._resolve"
  "logic.common.tools.shell._refuse_inner_text" "logic.common.tools.shell._cd_target"
  "logic.common.tools.shell._as_parents" "logic.common.tools.shell._brace_alternatives"]
def refuse (homeVar : Bool) (machine : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (words : List String) : Option Refusal :=
  if homeVar then some .home else
  match wordsLoop machine root base words with
  | some r => some r
  | none => cdLoop root base words

/-! ## `_split_heredocs` -/

def isInfix (m : List Char) : List Char → Bool
  | [] => m.isEmpty
  | c :: cs => m.isPrefixOf (c :: cs) || isInfix m cs

/-- `_NESTED_SYNTAX`. -/
def nestedSyntax : List (List Char) :=
  ["$(".toList, "`".toList, "((".toList, "[[".toList, "${".toList, "$[".toList]

def isAsciiWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n' || c = '\x0b' || c = '\x0c'

def stripWs (l : List Char) : List Char :=
  ((l.dropWhile isAsciiWs).reverse.dropWhile isAsciiWs).reverse

/-- `_delimiter`: the delimiter word's characters with quotes removed, and what follows it.
`none`: a quote that does not close. -/
def delimWord : Nat → List Char → Option (List Char × List Char)
  | 0, cs => some ([], cs)
  | _ + 1, [] => some ([], [])
  | n + 1, c :: cs =>
    if [' ', '\t', '\n', ';', '&', '|', '<', '>', '(', ')'].contains c then some ([], c :: cs)
    else if c = '\\' || c = '$' || c = '`' then none
    else if c = '\'' || c = '"' then
      let inner := cs.takeWhile (· ≠ c)
      if inner.length = cs.length then none
      else if c = '"' && inner.any (fun d => d = '\\' || d = '$' || d = '`') then none
      else (delimWord n (cs.drop (inner.length + 1))).map fun (d, r) => (inner ++ d, r)
    else (delimWord n cs).map fun (w, r) => (c :: w, r)

/-- One body: the lines up to the one that is the delimiter once stripped (after its tabs, for
`<<-`), and what follows that line. -/
def readBody (delim : List Char) (strip : Bool) : Nat → List Char → List (List Char) × List Char
  | 0, cs => ([], cs)
  | _ + 1, [] => ([], [])
  | n + 1, cs =>
    let line := cs.takeWhile (· ≠ '\n')
    let rest := cs.drop (line.length + 1)
    let test := if strip then line.dropWhile (· = '\t') else line
    if test = delim then ([], rest)
    else
      let (ls, r) := readBody delim strip n rest
      (line :: ls, r)

def joinLines : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: ls => l ++ '\n' :: joinLines ls

inductive Quote where
  | none | single | double | ansi
  deriving DecidableEq, Repr

/-- The scan's state: the kept text (reversed) and its length, the here-documents waiting for
the end of the line (delimiter, `<<-`, offset in the kept text), and the bodies found (reversed). -/
structure Scan where
  kept : List Char := []
  len : Nat := 0
  pending : List (List Char × Bool × Nat) := []
  found : List (Nat × List Char) := []

def Scan.push (st : Scan) (cs : List Char) : Scan :=
  { st with kept := cs.reverse ++ st.kept, len := st.len + cs.length }

/-- Read the waiting bodies, in order, after a newline. -/
def readPending : List (List Char × Bool × Nat) → List Char → List (Nat × List Char) →
    List (Nat × List Char) × List Char
  | [], cs, found => (found, cs)
  | (d, strip, off) :: ps, cs, found =>
    let (lines, rest) := readBody d strip (cs.length + 1) cs
    readPending ps rest ((off, joinLines lines) :: found)

/-- `_split_heredocs`'s loop. `prev` is the character before `cs` in the command, `ws` whether a
word starts here. `none`: more than `_MAX_HEREDOCS` (32) here-documents. -/
def scan : Nat → Option Char → Quote → Bool → List Char → Scan → Option Scan
  | 0, _, _, _, _, st => some st
  | _ + 1, _, _, _, [], st => some st
  | n + 1, prev, q, ws, c :: cs, st =>
    match q with
    | .single =>
      scan n (some c) (if c = '\'' then .none else .single) ws cs (st.push [c])
    | .double | .ansi =>
      match c, cs with
      | '\\', d :: more => scan n (some d) q ws more (st.push [c, d])
      | _, _ =>
        let close := if q = .double then '"' else '\''
        scan n (some c) (if c = close then .none else q) ws cs (st.push [c])
    | .none =>
      match c, cs with
      | '\\', d :: more => scan n (some d) .none (ws && d = '\n') more (st.push [c, d])
      | _, _ =>
      if c = '\'' || c = '"' then
        let q' := if c = '"' then Quote.double else if prev = some '$' then .ansi else .single
        scan n (some c) q' false cs (st.push [c])
      else if c = '#' && ws then
        let com := cs.takeWhile (· ≠ '\n')
        scan n (some ((c :: com).getLast?.getD c)) .none ws (cs.drop com.length) (st.push (c :: com))
      else if c = '<' && cs.take 2 = ['<', '<'] then
        scan n (some '<') .none true (cs.drop 2) (st.push ['<', '<', '<'])
      else if c = '<' && cs.head? = some '<' then
        let r0 := cs.drop 1
        let strip := r0.head? == some '-'
        let r1 := if strip then r0.drop 1 else r0
        let r2 := r1.dropWhile fun d => d = ' ' || d = '\t'
        match delimWord (r2.length + 1) r2 with
        | some (d, rest) =>
          if d = [] then scan n (some '<') .none true r0 (st.push ['<', '<'])
          else if st.found.length + st.pending.length ≥ 32 then none
          else
            let consumed := (c :: cs).take ((c :: cs).length - rest.length)
            let st := { st with pending := st.pending ++ [(d, strip, st.len)] }
            scan n (consumed.getLast?) .none false rest (st.push consumed)
        | none => scan n (some '<') .none true r0 (st.push ['<', '<'])
      else if c = '\n' then
        let st := st.push [c]
        let (found, rest) := readPending st.pending cs st.found
        scan n (some '\n') .none true rest { st with pending := [], found := found }
      else
        scan n (some c) .none ([' ', '\t', ';', '&', '|', '(', ')', '<', '>'].contains c) cs
          (st.push [c])

/-- `_split_heredocs` before the programs are named: the kept text and each body with the
offset of its `<<` in that text. -/
def scanHeredocs (command : List Char) : List Char × List (Nat × List Char) :=
  if nestedSyntax.any (isInfix · command) then (command, []) else
  match scan (command.length + 1) none .none true command {} with
  | none => (command, [])
  | some st => (st.kept.reverse, st.found.reverse)

def redirects : List String := [">", ">>", ">|", "&>", "&>>"]

/-- The loop of `_heredoc_program` over the words of the simple command. -/
def programOf : List String → String
  | [] => ""
  | [w] =>
    if w ∈ operators || w ∈ redirects || w.toList.head? = some '<' || w.toList.head? = some '>' ||
      ((assignmentValue w.toList).isSome && w.toList.head? ≠ some '-') then "" else w
  | w :: v :: ws =>
    if w ∈ operators || w ∈ redirects then programOf ws
    else if w.toList.head? = some '<' || w.toList.head? = some '>' ||
      ((assignmentValue w.toList).isSome && w.toList.head? ≠ some '-') then programOf (v :: ws)
    else w
termination_by ws => ws.length

def segSeps : List Char := ['\n', ';', '&', '|', '(', ')']

/-- `_heredoc_program`: the simple command around the `<<` at `off`, read by `wordsOf`. -/
def heredocProgram (wordsOf : List Char → List String) (text : List Char) (off : Nat) : String :=
  let before := text.take off
  let start := before.length - (before.reverse.takeWhile fun c => !segSeps.contains c).length
  let stop := off + ((text.drop off).takeWhile fun c => !segSeps.contains c).length
  programOf (wordsOf ((text.take stop).drop start))

/-- `_split_heredocs`. -/
@[py_mirror "logic.common.tools.shell._split_heredocs" "logic.common.tools.shell._delimiter"
  "logic.common.tools.shell._heredoc_program" "logic.common.tools.shell._strip_heredocs"]
def splitHeredocs (wordsOf : List Char → List String) (command : List Char) :
    List Char × List (String × List Char) :=
  let (text, found) := scanHeredocs command
  (text, found.map fun (off, body) => (heredocProgram wordsOf text off, body))

/-! ## `_refuse_command` -/

/-- `Path(word).name`. -/
def baseName (w : String) : String :=
  String.ofList (((splitSlash w.toList).filter fun p => p ≠ [] && p ≠ ['.']).getLast?.getD [])

def shells : List String :=
  ["sh", "bash", "rbash", "dash", "zsh", "ksh", "ksh93", "mksh", "lksh", "oksh", "pdksh", "posh",
   "yash", "ash", "fish", "csh", "tcsh", "busybox", "nu", "elvish", "xonsh", "pwsh",
   "powershell", "eval", "source"]

def isShell (w : String) : Bool := shells.contains (baseName w)

/-- `_SCRIPT_OPTION`: `-c`, `-ec`, `-xc`. -/
def scriptOption (w : String) : Bool :=
  match w.toList with
  | '-' :: ls => ls.all Char.isAlpha && ls.contains 'c'
  | _ => false

def scriptAfter : List String → Option String
  | a :: b :: rest => if scriptOption a then some b else scriptAfter (b :: rest)
  | _ => none

/-- `_RESERVED_STARTS`. -/
def reservedStarts : List String := ["then", "do", "else", "elif", "if", "while", "until", "!", "{", "time"]

/-- A redirection word, after which its target comes (`2>`, `<`, `>|`). -/
def isRedirection (w : String) : Bool :=
  redirects.contains w || ["<", "<<", "<<<"].contains w ||
    w.toList.getLast? = some '>' || w.toList.getLast? = some '<' ||
    (w ≠ "" && w.toList.all (fun c => c = '<' || c = '>' || c = '&' || c = '|') &&
      (w.toList.contains '<' || w.toList.contains '>'))

/-- `_git_runs_a_shell`: the command runs git or sets one of git's variables; git runs many values
through a shell (`alias.x=!…`, `core.pager`, `GIT_EDITOR`, `submodule foreach`). -/
@[py_mirror "logic.common.tools.shell._git_runs_a_shell"]
def gitRunsAShell (words : List String) : Bool :=
  words.any (fun w => w = "git" || w.endsWith "/git" || w.startsWith "GIT_")

/-- `_runs_a_shell`: a shell among the words, or `.` where a command name goes (after an operator
or reserved word that starts a command, an assignment, `command`, `builtin`, `exec`, a file
descriptor number or a redirection there). `skip`: this word is a redirection's target. -/
@[py_mirror "logic.common.tools.shell._runs_a_shell" "logic.common.tools.shell._is_redirection"]
def runsAShell : Bool → Bool → Bool → List String → Bool
  | _, _, _, [] => false
  | start, skip, wrapped, w :: ws =>
    if isShell w || (w = "." && start) then true
    else if skip then runsAShell start false wrapped ws
    else if start && w ≠ "" && w.toList.all Char.isDigit then runsAShell start false wrapped ws
    else if start && isRedirection w then runsAShell start true wrapped ws
    else if wrapped && w.toList.head? = some '-' then runsAShell start false wrapped ws
    else runsAShell (commandStarts.contains w || reservedStarts.contains w ||
        (start && ["command", "builtin", "exec"].contains w) ||
        (start && (assignmentValue w.toList).isSome && w.toList.head? ≠ some '-')) false
        (start && ["command", "builtin", "exec"].contains w) ws

/-- `_LITERAL_GLOB`. -/
def literalGlob (c : Char) : Char :=
  if c = '*' then '\uE000' else if c = '?' then '\uE001' else if c = '[' then '\uE002'
  else if c = '{' then '\uE003' else c

/-- `_mask_quoted_globs`: glob characters inside quotes or after a backslash made literal. -/
@[py_mirror "logic.common.tools.shell._mask_quoted_globs"]
def maskQuotedGlobs : Option Char → List Char → List Char
  | _, [] => []
  | some q, c :: cs =>
    if c = '\\' && q ≠ '\'' then
      match cs with
      | d :: rest => c :: literalGlob d :: maskQuotedGlobs (some q) rest
      | [] => [literalGlob c]
    else if c = q then c :: maskQuotedGlobs none cs
    else literalGlob c :: maskQuotedGlobs (some q) cs
  | none, c :: cs =>
    if c = '\\' then
      match cs with
      | d :: rest => c :: literalGlob d :: maskQuotedGlobs none rest
      | [] => [c]
    else if c = '\'' || c = '"' then c :: maskQuotedGlobs (some c) cs
    else c :: maskQuotedGlobs none cs

/-- `_unmask`: literal glob characters (`_LITERAL_GLOB`) shown as themselves again. -/
@[py_mirror "logic.common.tools.shell._unmask"]
def unmask (w : String) : String :=
  String.ofList (w.toList.map fun c =>
    if c = '\uE000' then '*' else if c = '\uE001' then '?' else if c = '\uE002' then '['
    else if c = '\uE003' then '{' else c)

/-- The script of one simple command's first shell, unmasked: the inner shell expands what the
outer one quoted. -/
def scriptOf (command : List String) : List String :=
  match command.dropWhile (fun w => !isShell w) with
  | [] => []
  | w :: rest =>
    if baseName w = "eval" then (if rest = [] then [] else [unmask (" ".intercalate rest)])
    else ((scriptAfter rest).map unmask).toList

/-- `_scripts_run_by_a_shell`: the first shell's script in each simple command. -/
@[py_mirror "logic.common.tools.shell._scripts_run_by_a_shell"
  "logic.common.tools.shell._is_shell"]
def scripts (words : List String) : List String :=
  go words.length words
where
  go : Nat → List String → List String
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, ws =>
    let command := ws.takeWhile (· ∉ operators)
    scriptOf command ++ go n (ws.drop (command.length + 1))

def writesItsInput : List String := ["cat", "tee"]

/-- The first `some` among `f x`. -/
def firstSome {α : Type} (f : α → Option Refusal) : List α → Option Refusal
  | [] => none
  | x :: xs => match f x with
    | some r => some r
    | none => firstSome f xs

/-- `_refuse_command(command, root, base, depth)` with `fuel = 5 - depth`: at depth 5 it refuses. -/
@[py_mirror "logic.common.tools.shell.refuse_escaping_command"
  "logic.common.tools.shell._refuse_command"]
def refuseCommand (wordsOf : List Char → List String) (homeVar : List Char → Bool)
    (machine : List Char → Bool) (root : Option (List (List Char))) (base : List (List Char)) :
    Nat → List Char → Option Refusal
  | 0, _ => some .nested
  | n + 1, command =>
    let (text, bodies) := splitHeredocs wordsOf command
    let words := wordsOf text
    match refuse (homeVar text) machine root base words with
    | some r => some r
    | none =>
      match firstSome (fun s => refuseCommand wordsOf homeVar machine root base n s.toList)
          (scripts words) with
      | some r => some r
      | none =>
        let shell := runsAShell true false false words || gitRunsAShell words
        let handed : Option Refusal :=
          if shell then
            firstSome (fun (w : String) =>
                if w ∉ operators && w.toList.any (fun c => [' ', '\t', '\n', ';', '&', '|'].contains c)
                then refuseCommand wordsOf homeVar machine root base n (unmask w).toList else none)
              words
          else none
        match handed with
        | some r => some r
        | none =>
          let piped := words.any (fun w => w = "|" || w = "|&" ||
            (w.toList.getLast? = some '(' && w.toList.all (fun c => c = '<' || c = '>' || c = '(')))
          firstSome (fun (pb : String × List Char) =>
              if shell then refuseCommand wordsOf homeVar machine root base n pb.2
              else if writesItsInput.contains (baseName pb.1) && !piped then none
              else refuseInner machine root base (maskQuotedGlobs none pb.2) false)
            bodies

end AutoSE.SmallModels.Shell
