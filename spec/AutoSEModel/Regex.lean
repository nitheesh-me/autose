/-
A small backtracking matcher for the subset of Python's `re` that AutoSE's patterns use: character
classes, literals, concatenation, alternation, bounded and unbounded repetition (greedy or lazy),
`\b`, and one-character negative lookbehind and lookahead.

It follows `re`'s search order: an alternation tries its left branch first, a greedy repetition
tries one more round before stopping, a lazy one stops first. So where a pattern can match a span
in more than one way, the span found here is the one `re` finds, which `finditer` depends on.

Where it differs from `re`, none of which today's two patterns or tests reach:
* `foundIgnoringCase` folds the text as `re.IGNORECASE` matches it against a pattern whose
  letters are ASCII lower case (every pattern here): a character's simple lower case
  (`Py.Unicode.lowerMap`, one character; `İ` is `i`, the Kelvin sign `k`), and the extra
  equivalences `sre_compile` adds for those letters (`ı` with `i`, `ſ` with `s`);
* a repetition whose body can match the empty string, with a minimum above 0 (`(?:a|){2}`),
  fails here where `re` matches: a round that consumes nothing is refused.
The differential tests draw ASCII text, plus the non-ASCII characters a pattern names itself.
-/
import PyExtracted.Prelude
namespace AutoSE.Regex

/-- `\w`: Python's is Unicode, a character `str.isalnum` accepts, or `_` (so `café.py` is a
word). -/
def isWord (c : Char) : Bool := Py.Str.isalnumChar c || c == '_'

inductive Re where
  /-- One character in the class. -/
  | cls (p : Char → Bool)
  /-- These characters, in order. -/
  | lit (s : List Char)
  | seq (a b : Re)
  /-- `a|b`: `a` first. -/
  | alt (a b : Re)
  /-- `r{lo,hi}`, or `r{lo,}` when `hi` is `none`; lazy (`?`) when `greedy` is false. -/
  | rep (r : Re) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  /-- `\b`. -/
  | wordB
  /-- `(?<![…])`: the character before is not in the class. -/
  | notBehind (p : Char → Bool)
  /-- `(?![…])`: the character after is not in the class. -/
  | notAhead (p : Char → Bool)

namespace Re

/-- Alternatives, the first tried first. -/
def alts : List Re → Re
  | [] => .cls fun _ => false
  | [r] => r
  | r :: rs => .alt r (alts rs)

/-- Alternatives of literal words. -/
def words (ws : List String) : Re := alts (ws.map fun w => .lit w.toList)

/-- A sequence. -/
def cat : List Re → Re
  | [] => .lit []
  | [r] => r
  | r :: rs => .seq r (cat rs)

def opt (r : Re) : Re := .rep r 0 (some 1) true
def star (r : Re) : Re := .rep r 0 none true
def plus (r : Re) : Re := .rep r 1 none true

def size : Re → Nat
  | .seq a b | .alt a b => a.size + b.size + 1
  | .rep r .. => r.size + 1
  | .lit s => s.length + 1
  | _ => 1

end Re

def at? (s : Array Char) (i : Nat) : Option Char := s[i]?

/-- Is there a word boundary before index `i`? -/
def boundary (s : Array Char) (i : Nat) : Bool :=
  let before := if i == 0 then false else (at? s (i - 1)).any isWord
  let after := (at? s i).any isWord
  before != after

/-- Match `r` at `i`, then hand the end to `k`; the first end `k` accepts, in `re`'s order. -/
def m : Nat → Re → Array Char → Nat → (Nat → Option Nat) → Option Nat
  | 0, _, _, _, _ => none
  | _ + 1, .cls p, s, i, k => if (at? s i).any p then k (i + 1) else none
  | _ + 1, .lit l, s, i, k =>
    if (s.extract i (i + l.length)).toList == l then k (i + l.length) else none
  | f + 1, .seq a b, s, i, k => m f a s i fun j => m f b s j k
  | f + 1, .alt a b, s, i, k =>
    match m f a s i k with
    | some e => some e
    | none => m f b s i k
  | f + 1, .rep r lo hi greedy, s, i, k =>
    let more : Unit → Option Nat := fun _ =>
      if hi == some 0 then none
      else m f r s i fun j =>
        if j == i then none else m f (.rep r (lo - 1) (hi.map (· - 1)) greedy) s j k
    let stop : Unit → Option Nat := fun _ => if lo == 0 then k i else none
    if greedy then
      match more () with
      | some e => some e
      | none => stop ()
    else
      match stop () with
      | some e => some e
      | none => more ()
  | _ + 1, .wordB, s, i, k => if boundary s i then k i else none
  | _ + 1, .notBehind p, s, i, k =>
    if i != 0 && (at? s (i - 1)).any p then none else k i
  | _ + 1, .notAhead p, s, i, k => if (at? s i).any p then none else k i

/-- Enough fuel for any path through `r` over `s`. -/
def fuel (r : Re) (s : Array Char) : Nat := 2 * (s.size + 2) * (r.size + 2)

/-- `re.match(r, s, pos)`: the end of the match at `i`. -/
def matchAt (r : Re) (s : Array Char) (i : Nat) : Option Nat := m (fuel r s) r s i some

/-- The first match starting at or after `i`, as `(start, end)`, trying `n` starts. -/
def searchAux (r : Re) (s : Array Char) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | n + 1, i => match matchAt r s i with
    | some e => some (i, e)
    | none => searchAux r s n (i + 1)

/-- `re.search`. -/
def search (r : Re) (s : Array Char) (i : Nat := 0) : Option (Nat × Nat) :=
  searchAux r s (s.size + 1 - i) i

/-- `re.finditer`, spans in order: each search starts where the last match ended (one later
after an empty match). -/
def findAllAux (r : Re) (s : Array Char) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => match search r s i with
    | some (a, b) => (a, b) :: findAllAux r s n (if b == a then b + 1 else b)
    | none => []

def findAll (r : Re) (s : Array Char) : List (Nat × Nat) := findAllAux r s (s.size + 1) 0

/-- `re.search(r, text) is not None`. -/
def found (r : Re) (text : String) : Bool := (search r text.toList.toArray).isSome

/-- A character as `re.IGNORECASE` compares it with an ASCII lower-case letter: its simple lower
case (CPython's `_sre.unicode_tolower`), with `sre_compile`'s fixes `ı ~ i` and `ſ ~ s`. -/
def caseFold (c : Char) : Char :=
  if c = 'İ' ∨ c = 'ı' then 'i' else if c = 'ſ' then 's' else
  match (Py.Str.mapChar Py.Unicode.lowerMap c).toList with
  | [d] => d
  | _ => c

/-- `re.search(r, text, re.IGNORECASE) is not None`, for a pattern written in lower case. -/
def foundIgnoringCase (r : Re) (text : String) : Bool :=
  (search r (text.toList.map caseFold).toArray).isSome

example : found (.cat [.wordB, .words ["ab", "abc"], .wordB]) "x abc" = true := by decide +kernel
example : found (.cat [.wordB, .words ["ab"], .wordB]) "abc" = false := by decide +kernel

end AutoSE.Regex
