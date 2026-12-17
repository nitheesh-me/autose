/-
A tool call written as prose (`src/logic/common/toolcalls.py`): `parse_text_tool_call`.

What is modelled exactly, on ASCII text: `_TEXT_CALL.search` (the first `call:name{…}` whose
name is word characters and whose braces close), `_ARGUMENT_SPLIT.split` (a comma, and the
spaces after it, where what follows is a word character, then word characters and spaces, then
`:`), and the `key:value` reading of each part. `\w` and `str.strip` are taken on ASCII, which is
what the differential test draws.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude

namespace AutoSE.Tools.TextCall

/-- `\w` and `\s`, as Python's `re` reads them in a `str` pattern: Unicode. -/
def isWord (c : Char) : Bool := Py.Str.isalnumChar c || c == '_'
def isSpace (c : Char) : Bool := Py.Str.isSpaceChar c

def strip (s : List Char) : List Char := ((s.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- The match of `call:(\w+)\{([^}]*)\}` starting exactly at the head of *s*: its name and the
text between the braces. -/
def matchHere (s : List Char) : Option (List Char × List Char) :=
  if "call:".toList.isPrefixOf s then
    let rest := s.drop 5
    let name := rest.takeWhile isWord
    match rest.drop name.length with
    | '{' :: body =>
      if name.isEmpty then none
      else if body.contains '}' then some (name, body.takeWhile (· != '}')) else none
    | _ => none
  else none

/-- `_TEXT_CALL.search`: the leftmost match. -/
def search : List Char → Option (List Char × List Char)
  | [] => matchHere []
  | c :: cs => match matchHere (c :: cs) with
    | some m => some m
    | none => search cs

/-- The lookahead `(?=\w[\w\s]*:)` at the head of *s*. -/
def keyAhead (s : List Char) : Bool :=
  match s with
  | c :: rest => isWord c && ((rest.dropWhile (fun d => isWord d || isSpace d)).head? == some ':')
  | [] => false

/-- `_ARGUMENT_SPLIT.split`, with *acc* the part being read (reversed); *fuel* steps, one per
character, so `s.length + 1` reads it all. -/
def splitArgsAux : Nat → List Char → List Char → List (List Char)
  | 0, _, acc => [acc.reverse]
  | _, [], acc => [acc.reverse]
  | fuel + 1, ',' :: rest, acc =>
    let after := rest.dropWhile isSpace
    if keyAhead after then acc.reverse :: splitArgsAux fuel after []
    else splitArgsAux fuel rest (',' :: acc)
  | fuel + 1, c :: rest, acc => splitArgsAux fuel rest (c :: acc)

def splitArgs (s : List Char) : List (List Char) := splitArgsAux (s.length + 1) s []

/-- The arguments read from the parts: `key:value` around the first `:` of a stripped part,
skipping a part with no `:` or one at its start; a later key replaces an earlier one, as in a
dict. -/
def readArgs (parts : List (List Char)) : List (List Char × List Char) :=
  parts.foldl (fun acc part =>
    let p := strip part
    match p.idxOf? ':' with
    | some (i + 1) =>
      let key := strip (p.take (i + 1))
      let value := strip (p.drop (i + 2))
      if acc.any (·.1 == key) then acc.map (fun kv => if kv.1 == key then (key, value) else kv)
      else acc ++ [(key, value)]
    | _ => acc) []

/-- `parse_text_tool_call(content, known)`: the tool's name and its arguments, or `none`. -/
@[py_mirror "logic.common.toolcalls.parse_text_tool_call"]
def parse (known : List Char → Bool) (content : List Char) :
    Option (List Char × List (List Char × List Char)) :=
  match search content with
  | none => none
  | some (name, body) =>
    if !known name then none
    else
      let args := readArgs (splitArgs (strip body))
      if args.isEmpty then none else some (name, args)

/-- Only a tool the stage holds is ever recovered (DR-008). -/
theorem parse_only_known (known : List Char → Bool) (content : List Char) (name : List Char)
    (args : List (List Char × List Char)) (h : parse known content = some (name, args)) :
    known name = true := by
  unfold parse at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hk
      dsimp only at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa using hk

end AutoSE.Tools.TextCall
