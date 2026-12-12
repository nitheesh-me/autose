/-
Keys typed while a run works (`src/tui/keys.py`): `strip_escapes`, which drops the terminal's
escape sequences from what was typed ahead, so arrows and function keys are not pasted into the
next prompt.

What is modelled exactly: `_ESCAPE_SEQUENCE.sub("", text)`, the regular expression's three
alternatives tried in order at each position, scanning left to right as `re.sub` does. The
character classes are disjoint (the parameter class is 0x30 to 0x39, `;` (0x3B) and `?` (0x3F);
the intermediate class (space to slash) is 0x20 to 0x2F; the final class is 0x40 to 0x7E), so the greedy loops never backtrack into a match: a CSI sequence either ends at the
first character after its loops, or that alternative fails.

`KeyReader` (cbreak mode, non-blocking reads) is out of scope, listed in `scope/functions.toml`.
-/
import AutoSEModel.Trace

namespace AutoSE.Terminal.Keys

def esc : Char := Char.ofNat 0x1b

/-- `[0-9;?]` -/
def isParam (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || c == ';' || c == '?'
/-- The intermediate class: space to slash. -/
def isInter (c : Char) : Bool := ' ' ≤ c && c ≤ '/'
/-- `[@-~]` -/
def isFinal (c : Char) : Bool := '@' ≤ c && c ≤ '~'
/-- `[@-Z\\-_]`: `@` to `Z`, and `\` to `_`. -/
def isAfterEsc (c : Char) : Bool := ('@' ≤ c && c ≤ 'Z') || ('\\' ≤ c && c ≤ '_')

/-- What follows a CSI sequence's `ESC [`, if the rest of the sequence matches. -/
def csiRest (cs : List Char) : Option (List Char) :=
  match (cs.dropWhile isParam).dropWhile isInter with
  | c :: rest => if isFinal c then some rest else none
  | [] => none

/-- The text after the escape sequence at the head of *cs* (which starts with `ESC`): the first
alternative that matches. The third always does, so this is total. -/
def afterSequence : List Char → List Char
  | _ :: '[' :: rest => match csiRest rest with
    | some after => after
    | none => '[' :: rest
  | _ :: 'O' :: c :: rest => if isFinal c then rest else c :: rest
  | _ :: c :: rest => if isAfterEsc c then rest else c :: rest
  | _ => []

/-- `re.sub`'s scan, with *fuel* steps: each step keeps one character or drops a whole
sequence, so `cs.length` steps reach the end. -/
def stripAux : Nat → List Char → List Char
  | 0, cs => cs
  | _, [] => []
  | fuel + 1, c :: cs =>
    if c = esc then stripAux fuel (afterSequence (c :: cs))
    else c :: stripAux fuel cs

/-- `strip_escapes`. -/
@[py_mirror "tui.keys.strip_escapes"]
def stripEscapes (cs : List Char) : List Char := stripAux cs.length cs

/-- An arrow key (`ESC [ A`) typed in the middle of a word is dropped, the word kept. -/
example : stripEscapes ("ab".toList ++ [esc] ++ "[Acd".toList) = "abcd".toList := by
  decide +kernel

/-- No escape character, nothing dropped. -/
theorem no_escape_kept (cs : List Char) (h : esc ∉ cs) : stripEscapes cs = cs := by
  suffices ∀ n (cs : List Char), esc ∉ cs → stripAux n cs = cs from this _ _ h
  intro n
  induction n with
  | zero => intro cs _; rfl
  | succ n ih =>
    intro cs h
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [List.mem_cons, not_or] at h
      simp [stripAux, Ne.symm h.1, ih cs h.2]

end AutoSE.Terminal.Keys
