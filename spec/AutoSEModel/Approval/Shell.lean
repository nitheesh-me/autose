/-
Character-level mirrors of the text handling in `src/logic/common/allowances.py` (DR-048,
DR-050, DR-052) and `background_form` in `src/logic/common/processes.py` (DR-062):

* `_split_chain` (cut at `&&`, `||`, `;`, newlines outside quotes);
* `_SHELL_SYNTAX.search`;
* `_without_output_shaping` (`_READ_ONLY_FILTER` in a loop, then `_DISCARD`);
* `shlex.split` (POSIX mode, no comments), including its two `ValueError`s;
* `background_form`.

`AutoSE.Allowance.patternFrom` (the word level) is reused as is. Regexes are mirrored by
hand-written matchers; each comment says why the matcher equals the regex. Whitespace is the
ASCII part of Python's `\s`/`str.isspace` (the differential tests draw ASCII only).
-/
import AutoSEModel.Allowance

namespace AutoSE.Approval

abbrev Str := List Char

/-- ASCII part of Python's `\s` / `str.isspace()`. -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' ||
  (c.toNat ≥ 0x1c && c.toNat ≤ 0x1f)

def lstrip (s : Str) : Str := s.dropWhile isWs
def rstrip (s : Str) : Str := (s.reverse.dropWhile isWs).reverse
/-- `str.strip()`. -/
def strip (s : Str) : Str := rstrip (lstrip s)

/-! ## `_split_chain` -/

/-- The loop of `_split_chain`: `quote` is the open quote, `cur` the part so far (reversed),
`parts` the finished parts (reversed). -/
def splitGo : Nat → Str → Option Char → Str → List Str → List Str
  | 0, _, _, cur, parts => (cur.reverse :: parts).reverse
  | _ + 1, [], _, cur, parts => (cur.reverse :: parts).reverse
  | n + 1, c :: rest, some q, cur, parts =>
    if c == '\\' && q == '"' then
      match rest with
      | d :: rest' => splitGo n rest' (some q) (d :: c :: cur) parts
      | [] => splitGo n [] (some q) (c :: cur) parts
    else if c == q then splitGo n rest none (c :: cur) parts
    else splitGo n rest (some q) (c :: cur) parts
  | n + 1, c :: rest, none, cur, parts =>
    if c == '\'' || c == '"' then splitGo n rest (some c) (c :: cur) parts
    else if (c == '&' && rest.head? == some '&') || (c == '|' && rest.head? == some '|') then
      splitGo n rest.tail none [] (cur.reverse :: parts)
    else if c == ';' || c == '\n' || c == '\r' then splitGo n rest none [] (cur.reverse :: parts)
    else splitGo n rest none (c :: cur) parts

@[py_mirror "logic.common.allowances._split_chain"]
def splitChain (command : Str) : List Str :=
  ((splitGo (command.length + 1) command none [] []).map strip).filter (· ≠ [])

/-! ## `_SHELL_SYNTAX = [;&|<>`\n\r]|\$[({A-Za-z0-9_@*#?$!'"-]` -/

def syntaxChar (c : Char) : Bool :=
  c == ';' || c == '&' || c == '|' || c == '<' || c == '>' || c == '`' || c == '\n' || c == '\r'

/-- What may follow a `$` the shell expands: a substitution, a name, a positional or special
parameter, or a quote (`$'…'`, `$"…"`) (GHSA-h364-hrpq-qcrq). -/
def expands (c : Char) : Bool :=
  (c.isAlphanum && c.toNat < 128) || "({_@*#?$!'\"-".toList.contains c

def hasSyntax : Str → Bool
  | [] => false
  | c :: rest =>
    syntaxChar c || (c == '$' && (rest.head?.map expands).getD false) ||
      hasSyntax rest

/-! ## `_without_output_shaping` -/

def filterNames : List Str :=
  ["tail".toList, "head".toList, "grep".toList, "egrep".toList, "fgrep".toList, "wc".toList,
   "cat".toList]

/-- The class `[^;&|<>`$()\n\r]` excludes these. -/
def filterBad (c : Char) : Bool :=
  c == ';' || c == '&' || c == '|' || c == '<' || c == '>' || c == '`' || c == '$' ||
  c == '(' || c == ')' || c == '\n' || c == '\r'

/-- What follows the filter's name: `(?:\s+[^bad]*)?\s*$`. Either all whitespace, or a
whitespace character first and, between the maximal leading and trailing whitespace runs, no
bad character (a shorter `\s+` or `\s*` would leave a whitespace char in the middle, which the
class admits unless it is `\n`/`\r`, which must then be in a run anyway). -/
def filterTail (rest : Str) : Bool :=
  rest.all isWs ||
  (match rest with
   | c :: _ => isWs c && (rstrip (lstrip rest)).all (fun c => !filterBad c)
   | [] => false)

/-- `\s*\|\s*(?:tail|…|cat)` then `filterTail`, anchored at both ends. The alternatives start
with distinct letters, so at most one can match. -/
def filterSuffix (s : Str) : Bool :=
  match lstrip s with
  | '|' :: after =>
    let a := lstrip after
    filterNames.any (fun n => n.isPrefixOf a && filterTail (a.drop n.length))
  | _ => false

/-- The leftmost start of a `_READ_ONLY_FILTER` match (the regex ends in `$`, and the text never
ends in whitespace, so a match runs to the end). -/
def firstFilter (s : Str) : Option Nat :=
  (List.range (s.length + 1)).find? (fun i => filterSuffix (s.drop i))

/-- `while True: trimmed = _READ_ONLY_FILTER.sub("", text, count=1); …; text = trimmed.rstrip()`.
Every round that changes `text` shortens it, so its length bounds the loop. -/
def stripFilters : Nat → Str → Str
  | 0, s => s
  | fuel + 1, s =>
    match firstFilter s with
    | none => s
    | some i => if s.take i = s then s else stripFilters fuel (rstrip (s.take i))

/-- Lookahead `(?=\s|$)`. -/
def endsWord (s : Str) : Bool :=
  match s with
  | [] => true
  | c :: _ => isWs c

def devNull : Str := "/dev/null".toList

/-- `>\s*/dev/null(?=\s|$)` after the `>`: its length, or none. -/
def toNull (s : Str) : Option Nat :=
  let w := s.takeWhile isWs
  let r := s.drop w.length
  if devNull.isPrefixOf r && endsWord (r.drop devNull.length) then some (w.length + devNull.length)
  else none

/-- `(?:2>&1|[12]?>\s*/dev/null|&>\s*/dev/null)(?=\s|$)` at the start of `s`: its length. -/
def discardAlt (s : Str) : Option Nat :=
  match s with
  | '2' :: '>' :: '&' :: '1' :: r =>
    if endsWord r then some 4 else (toNull ('&' :: '1' :: r)).map (· + 2)
  -- `[12]>` or `&>`: the optional digit cannot be dropped, since `>` would then have to be
  -- the first character.
  | d :: '>' :: r => if d == '1' || d == '2' || d == '&' then (toNull r).map (· + 2) else none
  | '>' :: r => (toNull r).map (· + 1)
  | _ => none

/-- `\s+` then an alternative. The alternatives start with a non-space, so `\s+` must take the
whole whitespace run. -/
def discardAt (s : Str) : Option Nat :=
  let w := s.takeWhile isWs
  if w = [] then none else (discardAlt (s.drop w.length)).map (w.length + ·)

/-- `_DISCARD.sub("", s)`: every non-overlapping match, left to right. -/
def discardAll : Nat → Str → Str
  | 0, s => s
  | _ + 1, [] => []
  | fuel + 1, c :: cs =>
    match discardAt (c :: cs) with
    | some n => discardAll fuel ((c :: cs).drop n)
    | none => c :: discardAll fuel cs

@[py_mirror "logic.common.allowances._without_output_shaping"]
def withoutOutputShaping (command : Str) : Str :=
  let text := stripFilters (strip command).length (strip command)
  let s := ' ' :: text
  strip (discardAll s.length s)

/-! ## `shlex.split(s)` (POSIX, `whitespace_split=True`, no commenters) -/

def shlexWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

inductive LexState where
  | word | squote | dquote | escWord | escDquote

/-- The token loop. `tok` is reversed; `quoted` is shlex's flag that keeps an empty `''`. -/
def shlexGo : Str → LexState → Str → Bool → List String → Option (List String)
  | [], .word, tok, quoted, acc =>
    some (if tok ≠ [] || quoted then (String.ofList tok.reverse :: acc).reverse else acc.reverse)
  | [], _, _, _, _ => none   -- "No closing quotation" / "No escaped character"
  | c :: rest, .word, tok, quoted, acc =>
    if shlexWs c then
      if tok ≠ [] || quoted then shlexGo rest .word [] false (String.ofList tok.reverse :: acc)
      else shlexGo rest .word [] false acc
    else if c == '\\' then shlexGo rest .escWord tok quoted acc
    else if c == '\'' then shlexGo rest .squote tok quoted acc
    else if c == '"' then shlexGo rest .dquote tok quoted acc
    else shlexGo rest .word (c :: tok) quoted acc
  | c :: rest, .squote, tok, _, acc =>
    if c == '\'' then shlexGo rest .word tok true acc else shlexGo rest .squote (c :: tok) true acc
  | c :: rest, .dquote, tok, _, acc =>
    if c == '"' then shlexGo rest .word tok true acc
    else if c == '\\' then shlexGo rest .escDquote tok true acc
    else shlexGo rest .dquote (c :: tok) true acc
  | c :: rest, .escWord, tok, quoted, acc => shlexGo rest .word (c :: tok) quoted acc
  | c :: rest, .escDquote, tok, quoted, acc =>
    if c != '\\' && c != '"' then shlexGo rest .dquote (c :: '\\' :: tok) quoted acc
    else shlexGo rest .dquote (c :: tok) quoted acc

/-- `shlex.split`; `none` is its `ValueError`. -/
def shlexSplit (s : Str) : Option (List String) := shlexGo s .word [] false []

/-! ## `background_form` -/

def lstripNohup (s : Str) : Str :=
  let t := lstrip s
  match t with
  | 'n' :: 'o' :: 'h' :: 'u' :: 'p' :: c :: r => if isWs c then lstrip (c :: r) else s
  | _ => s

/-- `_TRAILING_AMPERSAND = (?<![&>|\\])&\s*$`: the last non-space character is a `&` not
preceded by `&`, `>`, `|` or `\`. Then `.sub("", …).rstrip()`, `_LEADING_NOHUP.sub(…, count=1)`,
`.strip()`, and `None` for an empty result. -/
@[py_mirror "logic.common.processes.background_form"]
def backgroundForm (command : Str) : Option Str :=
  let t := rstrip command
  match t.reverse with
  | '&' :: before =>
    if (match before with
        | p :: _ => p == '&' || p == '>' || p == '|' || p == '\\'
        | [] => false) then none
    else
      let stripped := strip (lstripNohup (rstrip before.reverse))
      if stripped = [] then none else some stripped
  | _ => none

end AutoSE.Approval
