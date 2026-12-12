/-
Standing allowances for `run_command` (DR-048, amended 2026-12-12 for GHSA-6r79-m84v-487c and
GHSA-h364-hrpq-qcrq): `_contexts`, `_once_reason` and `normalise` in
`src/logic/common/allowances.py`.

A standing yes for a command covers exactly that command, compared after `normalise`. A command
with a shell expansion whose result is not in its text gets no standing yes. Both rest on one
reading of the text: where each character stands (outside quotes, in single or double quotes,
or in a comment). The model works on characters, as the Python does; the tables are copied in
full from the Python.
-/
import AutoSEModel.Trace

namespace AutoSE.Allowance

abbrev Str := List Char

/-- Where a character stands: `""`, `"'"`, `'"'` or `"#"` in `_contexts`. -/
inductive Ctx where
  | plain | squote | dquote | comment
  deriving DecidableEq, Repr, Inhabited

/-- `_WORD_BREAK`: after these, a `#` starts a comment. -/
def wordBreak (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == ';' || c == '&' || c == '|' || c == '(' ||
  c == ')' || c == '<' || c == '>'

/-- The loop of `_contexts`: the context of each character, and the state at the end. `start`
is `at_start`: whether a `#` here would begin a word. -/
def ctxGo : Str → Ctx → Bool → List Ctx × Ctx
  | [], s, _ => ([], s)
  | c :: cs, .plain, start =>
    if c == '\'' then let r := ctxGo cs .squote false; (.squote :: r.1, r.2)
    else if c == '"' then let r := ctxGo cs .dquote false; (.dquote :: r.1, r.2)
    else if c == '#' && start then let r := ctxGo cs .comment false; (.comment :: r.1, r.2)
    else let r := ctxGo cs .plain (wordBreak c); (.plain :: r.1, r.2)
  | c :: cs, .squote, _ =>
    let r := ctxGo cs (if c == '\'' then .plain else .squote) false; (.squote :: r.1, r.2)
  | c :: cs, .dquote, _ =>
    let r := ctxGo cs (if c == '"' then .plain else .dquote) false; (.dquote :: r.1, r.2)
  | c :: cs, .comment, _ =>
    let r := if c == '\n' then ctxGo cs .plain true else ctxGo cs .comment false
    (.comment :: r.1, r.2)

/-- `_contexts(command)`: each character's context, and whether a quote is still open. -/
@[py_mirror "logic.common.allowances._contexts"]
def contexts (s : Str) : List Ctx × Bool :=
  let r := ctxGo s .plain true
  (r.1, r.2 == .squote || r.2 == .dquote)

theorem ctxGo_length (s : Str) (k : Ctx) (b : Bool) : (ctxGo s k b).1.length = s.length := by
  induction s generalizing k b with
  | nil => rfl
  | cons c cs ih =>
    cases k <;> simp only [ctxGo] <;> (try split) <;> (try split) <;> (try split) <;>
      simp [ih]

/-- `_EXPANDS`: what the shell expands outside quotes. -/
def expands : List Char := ['$', '`', '*', '?', '[', '{', '~', '\\', '!']

/-- `_EXPANDS_QUOTED`: what it still expands inside double quotes. -/
def expandsQuoted : List Char := ['$', '`', '\\']

/-- `_BEFORE_PAREN`: these, followed by `(`, expand outside quotes. -/
def beforeParen : List Char := ['<', '>', '@', '+']

/-- `_DOUBLED`: these, doubled outside quotes, start a here-document (`<<`) or arithmetic
(`((`), whose text the shell expands or evaluates. -/
def doubled : List Char := ['<', '(']

/-- Why a command can only be once: it expands `c` (from `_EXPANDS`), it expands `c(…)` (from
`_BEFORE_PAREN`), it holds `cc` (from `_DOUBLED`), or a quote in it is not closed. The Python's
sentence is built from these. -/
inductive Why where
  | expands (c : Char) | paren (c : Char) | doubled (c : Char) | unclosed
  deriving DecidableEq, Repr

/-- The loop of `_once_reason`: the first character that expands, by its context. -/
def onceGo : Str → List Ctx → Option Why
  | c :: cs, k :: ks =>
    if k == .plain && c ∈ expands then some (.expands c)
    else if k == .plain && c ∈ beforeParen && cs.head? == some '(' then some (.paren c)
    else if k == .plain && c ∈ doubled && cs.head? == some c then some (.doubled c)
    else if k == .dquote && c ∈ expandsQuoted then some (.expands c)
    else onceGo cs ks
  | _, _ => none

/-- `_once_reason(command)`: why it can only be allowed one call at a time, or `none`. -/
@[py_mirror "logic.common.allowances._once_reason"]
def onceReason (s : Str) : Option Why :=
  match onceGo s (contexts s).1 with
  | some w => some w
  | none => if (contexts s).2 then some .unclosed else none

/-- `_ENDS`: what `normalise` strips. -/
def isEnd (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'

/-- `_BLANKS`: what `normalise` collapses. -/
def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- `command.strip(_ENDS)`. -/
def stripEnds (s : Str) : Str := ((s.dropWhile isEnd).reverse.dropWhile isEnd).reverse

/-- The loop of `normalise`: `blank` is whether the last character kept was a collapsed run. -/
def collapse : Str → List Ctx → Bool → Str
  | c :: cs, k :: ks, blank =>
    if k == .plain && isBlank c then
      if blank then collapse cs ks true else ' ' :: collapse cs ks true
    else c :: collapse cs ks false
  | _, _, _ => []

/-- `normalise(command)`: the ends stripped; on a single line, each run of spaces and tabs
outside quotes and comments made one space; over several lines, kept as written. -/
@[py_mirror "logic.common.allowances.normalise"]
def normalise (s : Str) : Str :=
  let t := stripEnds s
  if t.contains '\n' then t else collapse t (contexts t).1 false

/-! ### What the reading gives -/

/-- Single-quoted text is literal: nothing in it expands. -/
example : onceReason "echo '$HOME *'".toList = none := by decide +kernel

/-- In double quotes `$`, backticks and `\` still expand; outside quotes the whole list does. -/
example : onceReason "cat \"$HOME\"".toList = some (.expands '$') ∧
    onceReason "cat .[[:punct:]]/secret.txt".toList = some (.expands '[') ∧
    onceReason "cat {../,}secret.txt".toList = some (.expands '{') ∧
    onceReason "cat <(ls)".toList = some (.paren '<') ∧
    onceReason "cd ~".toList = some (.expands '~') ∧
    onceReason "cat <<EOF\n# $(touch m1)\nEOF".toList = some (.doubled '<') ∧
    onceReason "cat <<EOF\nit's $(touch m2) '\nEOF".toList = some (.doubled '<') ∧
    onceReason "(( 0 #$(touch m3) ))".toList = some (.doubled '(') := by decide +kernel

/-- A comment expands nothing, and a quote in it opens nothing; a `#` inside a word is not a
comment. -/
example : onceReason "ls # it's $HOME".toList = none ∧
    onceReason "echo a#$b".toList = some (.expands '$') ∧
    onceReason "ls #'\nrm -rf $PWD/x #'".toList = some (.expands '$') := by decide +kernel

/-- Blanks outside quotes collapse; inside quotes they are kept; over several lines nothing
changes but the ends. -/
example : normalise "  pytest \t -q  ".toList = "pytest -q".toList ∧
    normalise "echo 'a   b'   x".toList = "echo 'a   b' x".toList ∧
    normalise "cat <<EOF\na   b\nEOF\n".toList = "cat <<EOF\na   b\nEOF".toList := by
  decide +kernel

end AutoSE.Allowance
