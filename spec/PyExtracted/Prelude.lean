/-
The runtime that `scripts/pyextract` translates Python into: Python's values, exceptions and the
builtins the AutoSE sources use, each written once here so the generated code stays a direct
transcription of the Python.

Every translated function returns `Py.M α`. A Python `raise` is `throw`. Every exception carries
its class name and its MRO, so an `except` clause tests membership by name. The `Option` layer under the `ExceptT` exists
only so that `partial_fixpoint` can define recursive functions and `while` loops: `none` means "does
not terminate" and never shows up for terminating Python code.

What is modelled faithfully and what is not is listed in `spec/EXTRACTION.md`. The differential
tests (`tests/model/test_extracted.py`) check each builtin against CPython on random inputs.
-/
import Lean
import PyExtracted.Unicode

namespace Py

open Lean

mutual
/-- A Python value whose type the translation does not fix: `Any`, a union of builtins, or an
object from outside `src/` (`handle`), or an object of a mutable class on the heap (`ref`). -/
inductive Value where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | float (f : Float)
  | str (s : String)
  /-- A `bytes` object: its octets. -/
  | bytes (bs : List UInt8)
  | list (xs : List Value)
  | tuple (xs : List Value)
  | dict (es : List (Value × Value))
  /-- An object from outside `src/` (a `Path`, a `Console`, a process result, a callback),
  known only by its class and identity. -/
  | handle (cls : String) (id : Nat)
  /-- An object of a mutable `src/` class: an address in `World.heap`. -/
  | ref (cls : String) (addr : Nat)
  /-- A value of a `src/` record class (a frozen dataclass, a NamedTuple), field by field. -/
  | record (cls : String) (fields : List (String × Value))
  /-- A member of a `src/` enum. -/
  | enumv (cls member : String)
  /-- An exception object, as a value (`except E as e`, a parameter typed with an exception class). -/
  | exc (e : Exc)
  deriving Inhabited, Repr

/-- A Python exception, raised or held as a value: its class, the class's MRO by name, and `str(exc)`. -/
structure Exc where
  cls : String
  mro : List String
  msg : String
  /-- Its arguments (`e.args`), when known: what `E(a, b)` was given. `none` where only the message
  is (an exception the model raises with a message of its own making). -/
  args : Option (List Value) := none
  /-- The exception object on the heap (its class's full name and address), for a `src/` exception
  class with its own `__init__`. -/
  obj : Option (String × Nat) := none
  /-- How many generator bodies this exception is passing back through as they are closed (a `for`
  loop left by it: GeneratorExit at each one's yield, Builtins.lean). While it is, no `except`
  clause matches it; their `finally` blocks run. 0 for every exception raised as usual. -/
  closing : Nat := 0
  deriving Inhabited, Repr
end

/-- A call out of the translated code, as made: what was called and with what. -/
structure Call where
  name : String
  args : List Value
  deriving Inhabited, Repr

/-- The outside world's answer to a call, replayed in order. -/
inductive Answer where
  | ret (v : Value)
  | raise (e : Exc)
  deriving Inhabited, Repr

/-- A heap object: its class and its attributes. -/
structure Obj where
  cls : String
  attrs : List (String × Value)
  deriving Inhabited, Repr

/-- Everything a translated function can affect or observe beyond its arguments. -/
structure World where
  /-- Answers for the external calls still to come. -/
  oracle : List Answer := []
  /-- The external calls made so far. -/
  trace : Array Call := #[]
  heap : Array Obj := #[]
  /-- Fresh tokens, and the `with` blocks whose `__exit__` has already run (on an exception). -/
  tokens : Nat := 0
  exited : List Nat := []
  /-- Module constants computed at import by outside calls: inputs, as Python made them. -/
  globals : List (String × Value) := []
  /-- An `Any` was cast to a type it does not have (Python, which does not check, would go on). -/
  castFailed : Bool := false
  /-- What the first flagged step was (its message), for the tests' report. -/
  castWhat : String := ""
  deriving Inhabited

/-- `Option` stands only for non-termination, so a finaliser has nothing to do there. -/
instance : MonadFinally Option where
  tryFinally' x h := match x with
    | some a => (h (some a)).map (a, ·)
    | none => none

/-- Exceptions over world state: a `raise` keeps the calls made and heap writes done before it,
as Python does. The `Option` at the bottom is for `partial_fixpoint` only. -/
abbrev M := ExceptT Exc (StateT World Option)

/-- Run a translated computation from a world. -/
def run {α} (m : M α) (w : World) : Option (Except Exc α × World) := (m.run).run w

instance {ε α} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- `isinstance(exc, cls)` by name. -/
def Exc.isa (e : Exc) (cls : String) : Bool := e.closing == 0 && e.mro.contains cls

def raise {α} (cls : String) (mro : List String) (msg : String) (args : Option (List Value) := none) : M α :=
  throw { cls := cls, mro := mro, msg := msg, args := args }

def builtinMro : String → List String
  | "ValueError" => ["ValueError", "Exception", "BaseException"]
  | "TypeError" => ["TypeError", "Exception", "BaseException"]
  | "KeyError" => ["KeyError", "LookupError", "Exception", "BaseException"]
  | "IndexError" => ["IndexError", "LookupError", "Exception", "BaseException"]
  | "ZeroDivisionError" => ["ZeroDivisionError", "ArithmeticError", "Exception", "BaseException"]
  | "AssertionError" => ["AssertionError", "Exception", "BaseException"]
  | "StopIteration" => ["StopIteration", "Exception", "BaseException"]
  | "RuntimeError" => ["RuntimeError", "Exception", "BaseException"]
  | "UnicodeEncodeError" => ["UnicodeEncodeError", "UnicodeError", "ValueError", "Exception", "BaseException"]
  | "UnicodeDecodeError" => ["UnicodeDecodeError", "UnicodeError", "ValueError", "Exception", "BaseException"]
  | c => [c, "Exception", "BaseException"]

def builtinRaise {α} (cls : String) (msg : String := "") : M α := raise cls (builtinMro cls) msg

/-- A module constant made at import by outside calls. -/
def readGlobal (name : String) : M Value := do
  match (← get).globals.find? (·.1 == name) with
  | some (_, v) => pure v
  | none => throw { cls := "RuntimeError", mro := ["RuntimeError", "Exception", "BaseException"],
                    msg := s!"global {name} not given" }
/-- `getattr(module, name, default)`: the global as given, or the default when the running
interpreter's module has no such attribute (the tests then give none). -/
def readGlobalOr (name : String) (d : Value) : M Value := do
  match (← get).globals.find? (·.1 == name) with
  | some (_, v) => pure v
  | none => pure d
/-- A module global changed (`_PROVIDERS[key] = provider`): its new value, for every later read. -/
def writeGlobal (name : String) (v : Value) : M Unit := do
  let w ← get
  let gs := if w.globals.any (·.1 == name) then
      w.globals.map fun (n, x) => if n == name then (n, v) else (n, x)
    else w.globals ++ [(name, v)]
  set { w with globals := gs }

def token : M Nat := do
  let w ← get
  set { w with tokens := w.tokens + 1 }
  pure w.tokens

def markExited (t : Nat) : M Unit := modify fun w => { w with exited := t :: w.exited }
def exitedQ (t : Nat) : M Bool := do pure ((← get).exited.contains t)

/-- A call out of the translated code: logged, then answered from the oracle. -/
def ext (name : String) (args : List Value) : M Value := do
  let w ← get
  set { w with trace := w.trace.push ⟨name, args⟩ }
  match w.oracle with
  | [] => throw { cls := "OracleExhausted", mro := ["OracleExhausted"], msg := name }
  | a :: rest =>
    modify fun w => { w with oracle := rest }
    match a with
    | .ret v => pure v
    | .raise e => throw e

/-! ### Truthiness -/

class Truthy (α : Type) where
  truthy : α → Bool

export Truthy (truthy)

instance : Truthy Bool := ⟨id⟩
instance : Truthy Int := ⟨(· != 0)⟩
instance : Truthy Nat := ⟨(· != 0)⟩
instance : Truthy String := ⟨(· != "")⟩
instance : Truthy Unit := ⟨fun _ => false⟩
instance {α} : Truthy (List α) := ⟨(!·.isEmpty)⟩
instance {α} [Truthy α] : Truthy (Option α) := ⟨fun | some a => truthy a | none => false⟩
instance {α β} : Truthy (α × β) := ⟨fun _ => true⟩

/-- An object with no `__bool__`/`__len__`: always true. -/
class Opaque (α : Type) : Prop
instance (priority := low) {α} [Opaque α] : Truthy α := ⟨fun _ => true⟩

/-- `a or b` with `a : Optional[T]`, `b : T`. -/
def optOr {α} [Truthy α] (a : Option α) (b : α) : α :=
  match a with
  | some v => if truthy v then v else b
  | none => b

/-- mypy narrowed an `Optional[T]` to `T`. -/
def narrow {α} [Inhabited α] : Option α → α
  | some v => v
  | none => default

/-! ### Dictionaries: insertion-ordered association lists, as Python 3.7+ dicts are. -/

structure Dict (κ ν : Type) where
  entries : List (κ × ν)
  deriving Repr, DecidableEq, Inhabited, BEq

namespace Dict
variable {κ ν : Type} [BEq κ]

def empty : Dict κ ν := ⟨[]⟩

def get? (d : Dict κ ν) (k : κ) : Option ν := (d.entries.find? (·.1 == k)).map (·.2)

def contains (d : Dict κ ν) (k : κ) : Bool := d.entries.any (·.1 == k)

/-- `d[k] = v`: overwrite in place, or append. -/
def set (d : Dict κ ν) (k : κ) (v : ν) : Dict κ ν :=
  if d.contains k then ⟨d.entries.map fun e => if e.1 == k then (k, v) else e⟩
  else ⟨d.entries ++ [(k, v)]⟩

/-- `{k1: v1, ...}`: a later duplicate keeps the first position, takes the last value. -/
def ofList (es : List (κ × ν)) : Dict κ ν := es.foldl (fun d e => d.set e.1 e.2) empty

def getItem (d : Dict κ ν) (k : κ) (repr : String := "") : M ν :=
  match d.get? k with
  | some v => pure v
  | none => builtinRaise "KeyError" repr

def getD (d : Dict κ ν) (k : κ) (dflt : ν) : ν := (d.get? k).getD dflt

def keys (d : Dict κ ν) : List κ := d.entries.map (·.1)
def values (d : Dict κ ν) : List ν := d.entries.map (·.2)
def items (d : Dict κ ν) : List (κ × ν) := d.entries
def len (d : Dict κ ν) : Int := d.entries.length

def erase (d : Dict κ ν) (k : κ) : Dict κ ν := ⟨d.entries.filter (!·.1 == k)⟩

/-- `d.pop(k, default)`. -/
def pop (d : Dict κ ν) (k : κ) (dflt : ν) : ν × Dict κ ν := (d.getD k dflt, d.erase k)

def update (d e : Dict κ ν) : Dict κ ν := e.entries.foldl (fun d p => d.set p.1 p.2) d

end Dict

instance {κ ν} : Truthy (Dict κ ν) := ⟨(!·.entries.isEmpty)⟩

instance {κ ν} [ToJson κ] [ToJson ν] : ToJson (Dict κ ν) := ⟨fun d => toJson d.entries⟩
instance {κ ν} [FromJson κ] [FromJson ν] : FromJson (Dict κ ν) :=
  ⟨fun j => do let es : List (κ × ν) ← fromJson? j; pure ⟨es⟩⟩

instance : ToJson Unit := ⟨fun _ => Json.null⟩
instance : FromJson Unit := ⟨fun _ => pure ()⟩

/-! ### Floats: IEEE binary64, as CPython's. -/

instance : Truthy Float := ⟨(· != 0)⟩

/-- Floats cross the JSON boundary as their exact IEEE bits (Lean's own `ToJson Float` rounds). -/
instance (priority := high) : ToJson Float := ⟨fun x => Json.mkObj [("f64", toJson x.toBits.toNat)]⟩
instance (priority := high) : FromJson Float :=
  ⟨fun j => do let n : Nat ← j.getObjValAs? Nat "f64"; pure (Float.ofBits n.toUInt64)⟩

def fdiv (a b : Float) : M Float :=
  if b == 0 then builtinRaise "ZeroDivisionError" "float division by zero" else pure (a / b)

def ffloordiv (a b : Float) : M Float :=
  if b == 0 then builtinRaise "ZeroDivisionError" "float floor division by zero" else pure (a / b).floor

/-- `a % b` for floats: the result takes the sign of `b`, as Python's does. -/
def fmod (a b : Float) : M Float :=
  if b == 0 then builtinRaise "ZeroDivisionError" "float modulo" else
    let r := a - b * (a / b).floor
    pure r

/-- Python's `min`/`max` on two numbers: the first argument wins ties and NaN comparisons. -/
def fmin (a b : Float) : Float := if b < a then b else a
def fmax (a b : Float) : Float := if b > a then b else a

/-- `int(x)` for a float: truncation toward zero. -/
def floatToInt (x : Float) : M Int :=
  if x.isNaN then builtinRaise "ValueError" "cannot convert float NaN to integer"
  else if x.isInf then builtinRaise "OverflowError" "cannot convert float infinity to integer"
  else
    -- Exactly, as CPython does: |x| = m · 2^e with m in [0.5, 1); m · 2^53 is an integer.
    let (m, e) := (Float.abs x).frExp
    let mant : Nat := (m.scaleB 53).toUInt64.toNat
    let sh : Int := e - 53
    let n : Nat := if sh ≥ 0 then mant * 2 ^ sh.toNat else mant / 2 ^ (-sh).toNat
    pure (if x < 0 then -(n : Int) else n)

/-! ### `repr(float)`: CPython's shortest round-trip form -/

/-- The exact value of a finite `|x|`, as `num / den`. -/
def floatExact (x : Float) : Nat × Nat :=
  let (m, e) := (Float.abs x).frExp
  let mant : Nat := (m.scaleB 53).toUInt64.toNat
  let sh : Int := e - 53
  if sh ≥ 0 then (mant * 2 ^ sh.toNat, 1) else (mant, 2 ^ (-sh).toNat)

/-- `n / d` to the nearest integer, ties to even. -/
def divRoundEven (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d then q + 1 else if 2 * r < d then q else if q % 2 == 0 then q else q + 1

/-- The decimal point's position `k` for `0 < n / d`: `10 ^ (k - 1) ≤ n / d < 10 ^ k`. -/
def decPoint (n d : Nat) : Int :=
  if n ≥ d then (toString (n / d)).length
  else go 0 400
where
  go (j : Nat) : Nat → Int
    | 0 => -(j : Int)
    | fuel + 1 => if n * 10 ^ (j + 1) ≥ d then -(j : Int) else go (j + 1) fuel

/-- The shortest decimal digits that read back as `x` (finite, positive), with the decimal
point's position: `x = 0.d₁d₂… × 10 ^ point`. Among the shortest, the nearest to `x`. -/
def shortestDigits (x : Float) : String × Int :=
  let (n, d) := floatExact x
  let k := decPoint n d
  let rec go (p : Nat) : Nat → String × Int
    | 0 => ("0", 0)
    | fuel + 1 =>
      let sh : Int := (p : Int) - k
      -- x · 10^sh = num / den exactly; the p-digit candidates are its floor and ceiling.
      let (num, den) := if sh ≥ 0 then (n * 10 ^ sh.toNat, d) else (n, d * 10 ^ (-sh).toNat)
      let lo := num / den
      let hi := if num % den == 0 then lo else lo + 1
      let back (q : Nat) : Bool :=
        let (q, k') := if q == 10 ^ p then (10 ^ (p - 1), k + 1) else (q, k)
        let ex : Int := k' - (p : Int)
        Float.ofScientific q (ex < 0) ex.natAbs == x
      -- The nearer of the two that reads back as x (a float next to a power of two has a
      -- narrower gap below it, so the nearer one may not); ties to even.
      let dLo := num - lo * den
      let dHi := hi * den - num
      let pick : Option Nat :=
        match back lo, back hi with
        | true, true => some (if dLo < dHi then lo else if dHi < dLo then hi else if lo % 2 == 0 then lo else hi)
        | true, false => some lo
        | false, true => some hi
        | false, false => none
      match pick with
      | some q =>
        let (q, k') := if q == 10 ^ p then (10 ^ (p - 1), k + 1) else (q, k)
        (String.ofList ((toString q).toList.reverse.dropWhile (· == '0')).reverse, k')
      | none =>
        if p ≥ 17 then
          let q := divRoundEven num den
          let (q, k') := if q == 10 ^ p then (10 ^ (p - 1), k + 1) else (q, k)
          (String.ofList ((toString q).toList.reverse.dropWhile (· == '0')).reverse, k')
        else go (p + 1) fuel
  go 1 17

/-- `repr(x)` (and `str(x)`) for a float, as CPython writes it. -/
def floatRepr (x : Float) : String :=
  if x.isNaN then "nan"
  else if x.isInf then (if x > 0 then "inf" else "-inf")
  else if x == 0 then (if 1 / x < 0 then "-0.0" else "0.0")
  else
    let sign := if x < 0 then "-" else ""
    let (ds, dp) := shortestDigits x.abs
    let cs := ds.toList
    let n := cs.length
    let zeros (k : Nat) := String.ofList (List.replicate k '0')
    if dp > 16 || dp ≤ -4 then
      let e := dp - 1
      let mant := if n == 1 then ds else String.ofList (cs.take 1) ++ "." ++ String.ofList (cs.drop 1)
      let es := toString e.natAbs
      sign ++ mant ++ "e" ++ (if e < 0 then "-" else "+") ++ (if es.length < 2 then "0" ++ es else es)
    else if dp ≤ 0 then sign ++ "0." ++ zeros dp.natAbs ++ ds
    else if dp.toNat < n then sign ++ String.ofList (cs.take dp.toNat) ++ "." ++ String.ofList (cs.drop dp.toNat)
    else sign ++ ds ++ zeros (dp.toNat - n) ++ ".0"

/-- `round(x)`: to the nearest integer, ties to even. -/
def roundHalfEven (x : Float) : M Int := do
  let f := x.floor
  let d := x - f
  let fi ← floatToInt f
  if d < 0.5 then pure fi
  else if d > 0.5 then pure (fi + 1)
  else pure (if fi % 2 == 0 then fi else fi + 1)

/-- `round(x, nd)` for a float: CPython's `double_round`, the exact value rounded half-even at `nd`
decimal places, read back as the nearest float; the sign kept (`-0.0`). -/
def roundDigits (x : Float) (nd : Int) : M Float :=
  if x.isNaN || x.isInf || x == 0 || nd > 323 then pure x
  else if nd < -308 then pure (if x < 0 then -0.0 else 0.0)
  else
    let (n, d) := floatExact x
    let r : Float := if nd ≥ 0 then Float.ofScientific (divRoundEven (n * 10 ^ nd.toNat) d) true nd.toNat
      else Float.ofScientific (divRoundEven n (d * 10 ^ (-nd).toNat)) false (-nd).toNat
    if r.isInf then builtinRaise "OverflowError" "rounded value too large to represent"
    else pure (if x < 0 then -r else r)

/-! ### Integers: Python floors. -/

def floordiv (a b : Int) : M Int :=
  if b == 0 then builtinRaise "ZeroDivisionError" "integer division or modulo by zero"
  else pure (Int.fdiv a b)

def mod (a b : Int) : M Int :=
  if b == 0 then builtinRaise "ZeroDivisionError" "integer modulo by zero"
  else pure (Int.fmod a b)

/-- Python's sequence index: negative counts from the end. -/
def normIndex (len i : Int) : Option Nat :=
  let j := if i < 0 then i + len else i
  if 0 ≤ j ∧ j < len then some j.toNat else none

/-- Python's slice bounds for a positive step. -/
def sliceBounds (len : Int) (lo hi : Option Int) : Nat × Nat :=
  let clamp (x : Int) : Int := if x < 0 then max 0 (x + len) else min x len
  let a := clamp (lo.getD 0)
  let b := clamp (hi.getD len)
  (a.toNat, (max a b).toNat)

namespace List
variable {α : Type}

def getItem (xs : _root_.List α) (i : Int) : M α :=
  match normIndex xs.length i with
  | some j => match xs[j]? with
    | some v => pure v
    | none => builtinRaise "IndexError" "list index out of range"
  | none => builtinRaise "IndexError" "list index out of range"

def slice (xs : _root_.List α) (lo hi : Option Int) : _root_.List α :=
  let (a, b) := sliceBounds xs.length lo hi
  (xs.drop a).take (b - a)

/-- `xs[lo:hi] = v`: the slice (as `xs[lo:hi]` bounds it) replaced by `v`'s items. -/
def setSlice (xs : _root_.List α) (lo hi : Option Int) (v : _root_.List α) : _root_.List α :=
  let (a, b) := sliceBounds xs.length lo hi
  xs.take a ++ v ++ xs.drop b

def len (xs : _root_.List α) : Int := xs.length

def contains [BEq α] (xs : _root_.List α) (x : α) : Bool := xs.contains x

def enumerate (xs : _root_.List α) (start : Int := 0) : _root_.List (Int × α) :=
  (xs.zipIdx).map fun (a, i) => (start + i, a)

def index [BEq α] (xs : _root_.List α) (x : α) : M Int :=
  match xs.idxOf? x with
  | some i => pure i
  | none => builtinRaise "ValueError" "is not in list"

end List

def range (a b : Int) : List Int :=
  if a < b then (_root_.List.range (b - a).toNat).map (fun i : Nat => a + (i : Int)) else []

def sum (xs : List Int) : Int := xs.foldl (· + ·) 0

def min? {α} [Min α] : List α → M α
  | [] => builtinRaise "ValueError" "min() iterable argument is empty"
  | x :: xs => pure (xs.foldl min x)

def max? {α} [Max α] : List α → M α
  | [] => builtinRaise "ValueError" "max() iterable argument is empty"
  | x :: xs => pure (xs.foldl max x)

/-- `min(xs)` of floats: an item replaces the one kept only when less than it (so a NaN first stays). -/
def fmin? : List Float → M Float
  | [] => builtinRaise "ValueError" "min() iterable argument is empty"
  | x :: xs => pure (xs.foldl fmin x)

/-- `max(xs)` of floats: an item replaces the one kept only when greater than it. -/
def fmax? : List Float → M Float
  | [] => builtinRaise "ValueError" "max() iterable argument is empty"
  | x :: xs => pure (xs.foldl fmax x)

/-- A call's `**kwargs`: its keyword arguments and `**` spreads, in order. A key given twice, or
naming a parameter the call already filled, is Python's `TypeError`. -/
def kwMerge {ν} (filled : List String) (parts : List (Dict String ν)) : M (Dict String ν) := do
  let mut out : Dict String ν := Dict.empty
  for p in parts do
    for (k, v) in p.entries do
      if out.contains k || filled.contains k then
        builtinRaise "TypeError" s!"got multiple values for keyword argument '{k}'"
      out := out.set k v
  return out

/-- `zip(a, b, strict=True)`: `ValueError` when the lengths differ. -/
def zipStrict {α β} (a : List α) (b : List β) : M (List (α × β)) :=
  if a.length == b.length then pure (a.zip b)
  else builtinRaise "ValueError" s!"zip() argument 2 is {if b.length < a.length then "shorter" else "longer"} than argument 1"

/-- `sorted(xs)`: stable, ascending. -/
def sorted {α} [Ord α] (xs : List α) : List α := xs.mergeSort (fun a b => compare a b != .gt)

def sortedBy {α β} [Ord β] (key : α → β) (xs : List α) : List α :=
  xs.mergeSort (fun a b => compare (key a) (key b) != .gt)

/-- First-seen order, as `dict.fromkeys` and set-membership dedup in the sources do. -/
def dedup {α} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ### Strings. Unicode-aware where the sources' inputs reach; see `spec/EXTRACTION.md`. -/

namespace Str

/-- `str.isspace` for one character (Python's `Py_UNICODE_ISSPACE`). -/
def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' ||
  c == '\x1c' || c == '\x1d' || c == '\x1e' || c == '\x1f' || c == '\x85' || c == '\xa0' ||
  c == ' ' || (' ' ≤ c && c ≤ ' ') || c == ' ' || c == ' ' ||
  c == ' ' || c == ' ' || c == '　'

def strip (s : String) : String :=
  String.ofList ((s.toList.dropWhile isSpaceChar).reverse.dropWhile isSpaceChar).reverse

def lstrip (s : String) : String := String.ofList (s.toList.dropWhile isSpaceChar)

def rstrip (s : String) : String := String.ofList (s.toList.reverse.dropWhile isSpaceChar).reverse

def stripChars (s chars : String) : String :=
  let p := fun c => chars.toList.contains c
  String.ofList ((s.toList.dropWhile p).reverse.dropWhile p).reverse

def lstripChars (s chars : String) : String :=
  String.ofList (s.toList.dropWhile fun c => chars.toList.contains c)

def rstripChars (s chars : String) : String :=
  String.ofList (s.toList.reverse.dropWhile fun c => chars.toList.contains c).reverse

/-- Binary search in sorted, disjoint code point ranges. -/
def inRanges (rs : Array (UInt32 × UInt32)) (c : Char) : Bool :=
  let v := c.val
  let rec go (lo hi fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      if lo ≥ hi then false else
      let mid := (lo + hi) / 2
      let (a, b) := rs[mid]!
      if v < a then go lo mid fuel else if v > b then go (mid + 1) hi fuel else true
  go 0 rs.size 64

/-- One character's case mapping (possibly several characters, as `'ß'.upper()` is). -/
def mapChar (m : Array (UInt32 × String)) (c : Char) : String :=
  let v := c.val
  let rec go (lo hi fuel : Nat) : String :=
    match fuel with
    | 0 => String.singleton c
    | fuel + 1 =>
      if lo ≥ hi then String.singleton c else
      let mid := (lo + hi) / 2
      let (a, r) := m[mid]!
      if v < a then go lo mid fuel else if v > a then go (mid + 1) hi fuel else r
  go 0 m.size 64

def isCased (c : Char) : Bool := inRanges Unicode.casedRanges c
def isCaseIgnorable (c : Char) : Bool := inRanges Unicode.caseIgnorableRanges c

/-- CPython's `handle_capital_sigma`: `Σ` between `before` (reversed) and `after` lowers to the
final `ς` when, past case-ignorable characters, a cased one comes before it and none after. -/
def finalSigma (before after : List Char) : Bool :=
  let b := before.dropWhile isCaseIgnorable
  let a := after.dropWhile isCaseIgnorable
  (match b with | c :: _ => isCased c | [] => false) && (match a with | c :: _ => !isCased c | [] => true)

/-- `c` lowered where it stands (`before` reversed, `after`): the full mapping, `Σ` by context. -/
def lowerAt (before : List Char) (c : Char) (after : List Char) : String :=
  if c.val == 0x3A3 then (if finalSigma before after then "ς" else "σ") else mapChar Unicode.lowerMap c

/-- `str.lower`/`str.upper` with CPython's full case mapping (`Py.Unicode`), `Σ`'s final form
by its context as `lower_ucs4` decides it. -/
def lower (s : String) : String :=
  let rec go (before : List Char) : List Char → List String
    | [] => []
    | c :: rest => lowerAt before c rest :: go (c :: before) rest
  String.join (go [] s.toList)

/-- `str.title`: after a cased character lowered (`Σ` by context), else title-cased (CPython's
`do_title`, full mappings). -/
def title (s : String) : String :=
  let rec go (before : List Char) (prevCased : Bool) : List Char → List String
    | [] => []
    | c :: rest =>
      (if prevCased then lowerAt before c rest else mapChar Unicode.titleMap c) :: go (c :: before) (isCased c) rest
  String.join (go [] false s.toList)
def upper (s : String) : String := String.join (s.toList.map (mapChar Unicode.upperMap))
/-- `str.casefold`: CPython's full case folding (`'ß'` folds to `"ss"`). -/
def casefold (s : String) : String := String.join (s.toList.map (mapChar Unicode.foldMap))

def startswith (s p : String) : Bool := s.toList.take p.length == p.toList
def endswith (s p : String) : Bool := s.toList.reverse.take p.length == p.toList.reverse
def startswithAny (s : String) (ps : List String) : Bool := ps.any (startswith s)
def endswithAny (s : String) (ps : List String) : Bool := ps.any (endswith s)
/-- `s.startswith(p, start)` / `s.endswith(p, start)`: tested on `s[start:]`, except that a start
past the end is False even for an empty `p` (CPython's rule). -/
def fromStart (s : String) (start : Int) : Option String :=
  let n : Int := s.length
  let a := if start < 0 then max 0 (start + n) else start
  if a > n then none else some (String.ofList (s.toList.drop a.toNat))
def startswithFrom (s p : String) (start : Int) : Bool := ((fromStart s start).map (startswith · p)).getD false
def endswithFrom (s p : String) (start : Int) : Bool := ((fromStart s start).map (endswith · p)).getD false

def isPrefixOfList : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => a == b && isPrefixOfList as bs

/-- `p in s`. -/
def contains (s p : String) : Bool :=
  let rec go : List Char → Bool
    | [] => p.isEmpty
    | l@(_ :: rest) => isPrefixOfList p.toList l || go rest
  go s.toList

/-- `s.find(p)`, in code points. -/
def find (s p : String) : Int :=
  let rec go (i : Nat) : List Char → Int
    | [] => if p.isEmpty then i else -1
    | l@(_ :: rest) => if isPrefixOfList p.toList l then i else go (i + 1) rest
  go 0 s.toList

def splitOnList (sep : List Char) (cs : List Char) : List (List Char) :=
  let rec go (fuel : Nat) (cur : List Char) : List Char → List (List Char)
    | [] => [cur.reverse]
    | l@(c :: rest) =>
      match fuel with
      | 0 => [cur.reverse ++ l]
      | fuel + 1 =>
        if isPrefixOfList sep l then cur.reverse :: go fuel [] (l.drop sep.length)
        else go fuel (c :: cur) rest
  go (cs.length + 1) [] cs

/-- `s.split(sep)` with an explicit, non-empty separator. -/
def split (s sep : String) : M (List String) :=
  if sep.isEmpty then builtinRaise "ValueError" "empty separator"
  else pure ((splitOnList sep.toList s.toList).map String.ofList)

/-- `s.split()`: runs of whitespace, no empty strings. -/
def splitWs (s : String) : List String :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | c :: rest =>
      if isSpaceChar c then (if cur.isEmpty then go [] rest else cur.reverse :: go [] rest)
      else go (c :: cur) rest
  (go [] s.toList).map String.ofList

/-- `sep.join(xs)`, stated over character lists so proofs can unfold it. -/
def join (sep : String) (xs : List String) : String :=
  String.ofList (sep.toList.intercalate (xs.map String.toList))

/-- `s.replace(old, new)`. An empty `old` matches before every character and at the end, as in
CPython: `"ab".replace("", "-")` is `"-a-b-"`. -/
def replace (s old new : String) : String :=
  if old.isEmpty then new ++ String.join (s.toList.map fun c => c.toString ++ new)
  else new.intercalate ((splitOnList old.toList s.toList).map String.ofList)

def len (s : String) : Int := s.length

def removeprefix (s p : String) : String :=
  if startswith s p then String.ofList (s.toList.drop p.length) else s

def removesuffix (s p : String) : String :=
  if !p.isEmpty && endswith s p then String.ofList (s.toList.take (s.length - p.length)) else s

def getItem (s : String) (i : Int) : M String :=
  match normIndex s.length i with
  | some j => pure (String.singleton (s.toList.getD j ' '))
  | none => builtinRaise "IndexError" "string index out of range"

def slice (s : String) (lo hi : Option Int) : String :=
  let (a, b) := sliceBounds s.length lo hi
  String.ofList ((s.toList.drop a).take (b - a))

/-! The character classes are stated over `s.toList`, so proofs can unfold them character by
character. -/

def isalnumChar (c : Char) : Bool :=
  inRanges Unicode.alphaRanges c || inRanges Unicode.decimalRanges c ||
    inRanges Unicode.digitRanges c || inRanges Unicode.numericRanges c

def isdigit (s : String) : Bool := !s.isEmpty && s.toList.all (inRanges Unicode.digitRanges)
def isdecimal (s : String) : Bool := !s.isEmpty && s.toList.all (inRanges Unicode.decimalRanges)
def isnumeric (s : String) : Bool := !s.isEmpty && s.toList.all (inRanges Unicode.numericRanges)
def isalpha (s : String) : Bool := !s.isEmpty && s.toList.all (inRanges Unicode.alphaRanges)
def isalnum (s : String) : Bool := !s.isEmpty && s.toList.all isalnumChar
def isprintable (s : String) : Bool := s.toList.all (inRanges Unicode.printableRanges)
/-- `str.isupper`: some cased character, and no lowercase one. -/
def isupper (s : String) : Bool :=
  s.toList.any (inRanges Unicode.upperRanges) && !s.toList.any (inRanges Unicode.lowerRanges)
def islower (s : String) : Bool :=
  s.toList.any (inRanges Unicode.lowerRanges) && !s.toList.any (inRanges Unicode.upperRanges)
def isspace (s : String) : Bool := !s.isEmpty && s.toList.all isSpaceChar

def mul (s : String) (n : Int) : String := String.join (List.replicate n.toNat s)

/-- The line boundaries `str.splitlines` splits at (CPython's `Py_UNICODE_ISLINEBREAK`): `\n`,
`\r` (and `\r\n` as one), `\v`, `\f`, the separators `\x1c` `\x1d` `\x1e`, NEL `\x85`, and
U+2028 / U+2029. -/
def isLineBreak (c : Char) : Bool :=
  c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' || c == '\x1c' || c == '\x1d' || c == '\x1e' ||
    c == '\x85' || c == '\u2028' || c == '\u2029'

def splitlines (s : String) : List String :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | '\r' :: '\n' :: rest => cur.reverse :: go [] rest
    | c :: rest => if isLineBreak c then cur.reverse :: go [] rest else go (c :: cur) rest
  (go [] s.toList).map String.ofList

def partition (s sep : String) : String × String × String :=
  let i := find s sep
  if i < 0 then (s, "", "") else
    let n := i.toNat
    (String.ofList (s.toList.take n), sep, String.ofList (s.toList.drop (n + sep.length)))

def count (s p : String) : Int := ((splitOnList p.toList s.toList).length : Int) - 1

/-- CPython's `ADJUST_INDICES` for `find`/`rfind`/`count`'s `start`, `end`: each negative one
counted from the end, then clamped (an end past the length to the length, a start below 0 to 0). -/
def adjustIndices (n : Int) (start stop : Option Int) : Int × Int :=
  let b := match stop with
    | none => n
    | some e => if e > n then n else if e < 0 then max 0 (e + n) else e
  let a := match start with
    | none => 0
    | some x => if x < 0 then max 0 (x + n) else x
  (a, b)

/-- The characters of `s` from `a` to `b` (both in range, `a ≤ b`). -/
def slab (s : String) (a b : Int) : String := String.ofList ((s.toList.take b.toNat).drop a.toNat)

/-- `s.find(p, start, end)`: in `s[start:end]`, as an index of `s`; -1 when the window is shorter
than `p` (so an empty `p` is not found past the end). -/
def findIn (s p : String) (start stop : Option Int) : Int :=
  let (a, b) := adjustIndices s.length start stop
  if b - a < p.length then -1 else
  let r := find (slab s a b) p
  if r < 0 then -1 else r + a

/-- `s.count(p, start, end)`: non-overlapping, in `s[start:end]`; 0 when the window is shorter. -/
def countIn (s p : String) (start stop : Option Int) : Int :=
  let (a, b) := adjustIndices s.length start stop
  if b - a < p.length then 0 else count (slab s a b) p

/-- `repr(s)` for a `str`. -/
def repr (s : String) : String :=
  let q := if s.toList.contains '\'' && !s.toList.contains '"' then '"' else '\''
  let esc (c : Char) : String :=
    if c == q then "\\" ++ String.singleton c
    else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
    else if !inRanges Unicode.printableRanges c then
      let hex (w : Nat) : String :=
        let d := Nat.toDigits 16 c.toNat
        String.ofList (List.replicate (w - d.length) '0' ++ d)
      if c.toNat < 0x100 then "\\x" ++ hex 2
      else if c.toNat < 0x10000 then "\\u" ++ hex 4
      else "\\U" ++ hex 8
    else String.singleton c
  String.singleton q ++ String.join (s.toList.map esc) ++ String.singleton q

end Str

/-- `str(x)` for the types the sources format. -/
class PyStr (α : Type) where
  str : α → String

instance : PyStr String := ⟨id⟩
instance : PyStr Int := ⟨toString⟩
instance : PyStr Bool := ⟨fun b => if b then "True" else "False"⟩
instance : PyStr Unit := ⟨fun _ => "None"⟩
instance {α} [PyStr α] : PyStr (Option α) := ⟨fun | some a => PyStr.str a | none => "None"⟩

/-- `int(s)`: optional sign, ASCII digits, surrounding whitespace and single underscores
between digits. -/
def parseInt (s : String) : M Int :=
  let t := (Str.strip s).toList
  let (neg, ds) := match t with
    | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
  let ok := !ds.isEmpty && ds.head? != some '_' && ds.getLast? != some '_' &&
    ds.all (fun c => c.isDigit || c == '_') &&
    !(Str.contains (String.ofList ds) "__")
  if ok then
    let n := (ds.filter Char.isDigit).foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0
    pure (if neg then -(n : Int) else n)
  else builtinRaise "ValueError" s!"invalid literal for int() with base 10: {Str.repr s}"

/-- A decimal digit's value: ASCII, or any Unicode decimal digit (CPython reads those too); the
Unicode ones come in runs of ten from a zero. -/
def decimalValue? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else
    let v := c.val
    match Unicode.decimalRanges.toList.find? (fun (a, b) => a ≤ v && v ≤ b) with
    | some (a, _) => some ((v - a).toNat % 10)
    | none => none

/-- Digits with single underscores between them (`1_000`): their values, or none if malformed. -/
def underscoredDigits (cs : List Char) : Option (List Nat) :=
  if cs.head? == some '_' || cs.getLast? == some '_' then none else
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | '_' :: '_' :: _ => none
    | '_' :: rest => go rest
    | c :: rest => match decimalValue? c, go rest with
      | some d, some ds => some (d :: ds)
      | _, _ => none
  go cs

/-- `float(s)` for a str: CPython's grammar (sign, `inf`/`infinity`/`nan` in any case, digits with
single underscores, a fraction, an exponent), surrounding whitespace ignored; the nearest double. -/
def parseFloat (s : String) : M Float := do
  let bad {α} : M α := builtinRaise "ValueError" s!"could not convert string to float: {Str.repr s}"
  let t := (Str.strip s).toList
  let (neg, r) := match t with
    | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
  let sgn (x : Float) : Float := if neg then -x else x
  let low := String.ofList (r.map Char.toLower)
  if low == "inf" || low == "infinity" then return sgn (1.0 / 0.0)
  if low == "nan" then return sgn (0.0 / 0.0)
  let isMant (c : Char) : Bool := (decimalValue? c).isSome || c == '_'
  let (ip, r) := r.span isMant
  let (fp, r) := match r with
    | '.' :: rest => rest.span isMant
    | _ => ([], r)
  let (ep, r) : Option (Bool × List Char) × List Char := match r with
    | e :: rest =>
      if e == 'e' || e == 'E' then
        match rest with
        | '-' :: ds => (some (true, ds.takeWhile isMant), ds.dropWhile isMant)
        | '+' :: ds => (some (false, ds.takeWhile isMant), ds.dropWhile isMant)
        | ds => (some (false, ds.takeWhile isMant), ds.dropWhile isMant)
      else (none, e :: rest)
    | [] => (none, [])
  if !r.isEmpty || (ip.isEmpty && fp.isEmpty) then bad
  let some ids := underscoredDigits ip | bad
  let some fds := underscoredDigits fp | bad
  if ids.isEmpty && fds.isEmpty then bad
  let ex : Int ← match ep with
    | none => pure 0
    | some (eneg, ds) => match underscoredDigits ds with
      | some (d :: dd) => let n : Nat := (d :: dd).foldl (fun a x => a * 10 + x) 0; pure (if eneg then -(n : Int) else n)
      | _ => bad
  let m := (ids ++ fds).foldl (fun a x => a * 10 + x) 0
  if m == 0 then return sgn 0.0
  let e : Int := ex - fds.length
  let digits : Int := (toString m).length
  if e + digits > 310 then return sgn (1.0 / 0.0)
  if e + digits < -345 then return sgn 0.0
  return sgn (if e ≥ 0 then Float.ofScientific m false e.toNat else Float.ofScientific m true (-e).toNat)

end Py

/-! ### `Any`: a dynamic value, for the JSON-shaped payloads the sources type as `Any`. -/

namespace Py

open Lean

/-! ### bytes -/

/-- `repr(b)` for bytes, as CPython writes it: `b'…'`, `"` quotes when only `'` appears. -/
def bytesRepr (bs : List UInt8) : String :=
  let sq := bs.contains 39 && !bs.contains 34
  let q : Char := if sq then '"' else '\''
  let hex (n : Nat) : Char := "0123456789abcdef".toList[n]!
  let one (b : UInt8) : String :=
    let n := b.toNat
    if n == q.toNat || n == 92 then "\\" ++ (Char.ofNat n).toString
    else if n == 9 then "\\t" else if n == 10 then "\\n" else if n == 13 then "\\r"
    else if n < 32 || n ≥ 127 then "\\x" ++ (hex (n / 16)).toString ++ (hex (n % 16)).toString
    else (Char.ofNat n).toString
  "b" ++ q.toString ++ String.join (bs.map one) ++ q.toString

/-- Lowercase hex, two digits an octet (the tests' JSON form). -/
def hexOf (bs : List UInt8) : String :=
  let hex (n : Nat) : Char := "0123456789abcdef".toList[n]!
  String.ofList (bs.flatMap fun b => [hex (b.toNat / 16), hex (b.toNat % 16)])

def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def ofHex? (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: r => do
      let x ← hexDigit? a
      let y ← hexDigit? b
      pure ((x * 16 + y).toUInt8 :: (← go r))
    | [_] => none
  go s.toList

namespace Value

def typeName : Value → String
  | none => "NoneType" | bool _ => "bool" | int _ => "int" | float _ => "float" | str _ => "str"
  | bytes _ => "bytes"
  | list _ => "list" | tuple _ => "tuple" | dict _ => "dict"
  | handle cls _ => cls | ref cls _ => cls | record cls _ => cls | enumv cls _ => cls
  | exc e => e.cls

/-- `type(v).__name__`: a class's own name, without its module (or enclosing classes). -/
def className (v : Value) : String :=
  match v with
  | exc e => (e.cls.splitOn ".").getLast!
  | v => (v.typeName.splitOn ".").getLast!

/-- `type(v)`: the class object of v's class, by its qualified name. -/
def typeOf (v : Value) : Value :=
  let q := match v with
    | ref c _ | record c _ | handle c _ | enumv c _ => c
    | exc e => e.cls
    | v => "builtins." ++ v.typeName
  record "builtins.type" [("__qualname__", str q)]

/-- `callable(v)`: functions, methods and classes; outside objects; objects of the `src/` classes
with `__call__` (`withCall`). -/
def isCallable (v : Value) (withCall : List String) : Bool :=
  match v with
  | record "builtins.function" _ | record "builtins.method" _ | record "builtins.type" _ => true
  | handle _ _ => true
  | ref c _ | record c _ => withCall.contains c
  | _ => false

/-- A str subclass's object (`NothingStarted`): its text. -/
def tagged? : Value → Option String
  | record _ fs => match fs.lookup "__str__" with | some (str s) => some s | _ => Option.none
  | _ => Option.none

/-- `isinstance(v, cls)` for the builtin classes a `Value` can be (`bool` is an `int`). -/
def isa (v : Value) (cls : String) : Bool :=
  match v with
  | exc e => e.mro.contains cls || cls == "object"
  | record _ _ => v.typeName == cls || cls == "object" || (cls == "str" && v.tagged?.isSome)
  -- (a list, dict or set on the heap is of its builtin class)
  | ref c _ => c == cls || c == "builtins." ++ cls || cls == "object"
  | _ => v.typeName == cls || (cls == "int" && v.typeName == "bool") || cls == "object"

def isNone : Value → Bool
  | none => true
  | _ => false

def num? : Value → Option (Sum Int Float)
  | bool b => some (.inl (if b then 1 else 0)) | int i => some (.inl i) | float f => some (.inr f)
  | _ => Option.none

/-- Python's `==`: numbers compare by value across `bool`, `int` and `float`. -/
partial def pyEq : Value → Value → Bool
  | none, none => true
  | str a, str b => a == b
  -- A str subclass's object equals the same text (str's own `__eq__`).
  | a@(record _ _), str b => a.tagged? == some b
  | str a, b@(record _ _) => b.tagged? == some a
  | bytes a, bytes b => a == b
  | list as, list bs => as.length == bs.length && (as.zip bs).all fun (a, b) => pyEq a b
  | tuple as, tuple bs => as.length == bs.length && (as.zip bs).all fun (a, b) => pyEq a b
  | dict as, dict bs => as.length == bs.length && as.all fun (k, v) =>
      match bs.find? (fun (k', _) => pyEq k k') with
      | some (_, v') => pyEq v v'
      | Option.none => false
  | handle c i, handle d j => c == d && i == j
  | ref c i, ref d j => c == d && i == j
  | a@(record c fs), b@(record d gs) => (a.tagged?.isSome && a.tagged? == b.tagged?) ||
      c == d && fs.length == gs.length &&
      (fs.zip gs).all fun ((k, v), (k', v')) => k == k' && pyEq v v'
  | enumv c m, enumv d n => c == d && m == n
  -- Exception objects: the same class, message and object (identity, where there is one).
  | exc a, exc b => a.cls == b.cls && a.msg == b.msg && a.obj == b.obj
  | a, b =>
    match a.num?, b.num? with
    | some (.inl x), some (.inl y) => x == y
    | some x, some y => x.elim Float.ofInt id == y.elim Float.ofInt id
    | _, _ => false

instance : BEq Value := ⟨pyEq⟩

mutual
/-- Python's ordering where it has one: numbers across `bool`, `int` and `float`, strings by code
point, tuples and lists lexicographically (skipping equal items, as Python does); `none` where
Python's `<` raises `TypeError`. -/
partial def pyCmp? : Value → Value → Option Ordering
  | str a, str b => some (compare a b)
  | bytes a, bytes b => some (compareOfLessAndEq (a.map UInt8.toNat) (b.map UInt8.toNat))
  | tuple as, tuple bs => pyCmpLex as bs
  | list as, list bs => pyCmpLex as bs
  | a, b =>
    match a.num?, b.num? with
    | some (.inl x), some (.inl y) => some (compare x y)
    | some x, some y =>
      let fx := x.elim Float.ofInt id
      let fy := y.elim Float.ofInt id
      some (if fx < fy then .lt else if fy < fx then .gt else .eq)
    | _, _ => Option.none

partial def pyCmpLex : List Value → List Value → Option Ordering
  | [], [] => some .eq
  | [], _ => some .lt
  | _, [] => some .gt
  | a :: as, b :: bs => if pyEq a b then pyCmpLex as bs else pyCmp? a b
end

/-- Two numbers ordered exactly, as CPython orders an int and a float (no rounding of the int);
`none` when a NaN is involved (every ordering test is then False). -/
def numOrder : Sum Int Float → Sum Int Float → Option Ordering
  | .inl x, .inl y => some (compare x y)
  | x, y =>
    let isNaN : Sum Int Float → Bool := fun v => match v with | .inr f => f.isNaN | _ => false
    if isNaN x || isNaN y then Option.none else
    -- ±inf against anything else; then both finite, as exact signed fractions.
    let infSign : Sum Int Float → Int := fun v => match v with
      | .inr f => if f.isInf then (if f > 0 then 1 else -1) else 0
      | _ => 0
    let (sx, sy) := (infSign x, infSign y)
    if sx != 0 || sy != 0 then some (compare sx sy) else
    let frac : Sum Int Float → Int × Nat := fun v => match v with
      | .inl i => (i, 1)
      | .inr f => let (n, d) := floatExact f; (if f < 0 then -(n : Int) else n, d)
    let (a, b) := frac x
    let (c, d) := frac y
    some (compare (a * d) (c * b))

/-- `a op b` for `<`, `<=`, `>`, `>=` on values: numbers exactly, strings and bytes by code
point, lists and tuples from their first unequal items; anything else CPython's TypeError. -/
partial def cmpOp (op : String) (a b : Value) : M Bool := do
  let byOrd (o : Ordering) : Bool := match op with
    | "<" => o == .lt | "<=" => o != .gt | ">" => o == .gt | _ => o != .lt
  let fail {α} : M α :=
    builtinRaise "TypeError" s!"'{op}' not supported between instances of '{a.typeName}' and '{b.typeName}'"
  let seq (xs ys : List Value) : M Bool :=
    match (List.zip xs ys).find? (fun (x, y) => !pyEq x y) with
    | some (x, y) => cmpOp op x y
    | Option.none => pure (byOrd (compare xs.length ys.length))
  match a, b with
  | .str x, .str y => pure (byOrd (compare x y))
  | .bytes x, .bytes y => pure (byOrd (compareOfLessAndEq (x.map UInt8.toNat) (y.map UInt8.toNat)))
  | .list xs, .list ys => seq xs ys
  | .tuple xs, .tuple ys => seq xs ys
  | _, _ =>
    match a.num?, b.num? with
    | some x, some y => pure ((numOrder x y).map byOrd |>.getD false)
    | _, _ => fail

/-- `min(a, b, …)` / `max(…)` of values: the first item kept, replaced by a later one only when
strictly less (greater), as CPython's `min_max` does. -/
def extreme (which : String) : List Value → M Value
  | [] => builtinRaise "ValueError" s!"{which}() arg is an empty sequence"
  | x :: rest => rest.foldlM (fun best y => do
      if ← cmpOp (if which == "max" then ">" else "<") y best then pure y else pure best) x

def truthy : Value → Bool
  | none => false | bool b => b | int i => i != 0 | float f => f != 0 | str s => s != ""
  | bytes bs => !bs.isEmpty
  | list xs => !xs.isEmpty | tuple xs => !xs.isEmpty | dict es => !es.isEmpty
  | v@(record _ _) => match v.tagged? with | some s => s != "" | Option.none => true
  | handle _ _ | ref _ _ | enumv _ _ | exc _ => true

/-- `repr(v)`, as CPython writes these builtin values. -/
partial def pyRepr : Value → String
  | none => "None" | bool b => if b then "True" else "False" | int i => toString i
  | float f => floatRepr f
  | str s => Str.repr s
  | bytes bs => bytesRepr bs
  | list xs => "[" ++ ", ".intercalate (xs.map pyRepr) ++ "]"
  | tuple [x] => "(" ++ pyRepr x ++ ",)"
  | tuple xs => "(" ++ ", ".intercalate (xs.map pyRepr) ++ ")"
  | dict es => "{" ++ ", ".intercalate (es.map fun (k, v) => pyRepr k ++ ": " ++ pyRepr v) ++ "}"
  | handle cls id => s!"<{cls} #{id}>"
  | ref cls a => s!"<{cls} @{a}>"
  | record cls fs => match fs.lookup "__str__" with
    | some (str s) => Str.repr s  -- a str subclass's object: as its text
    | _ => cls ++ "(" ++ ", ".intercalate (fs.map fun (k, v) => k ++ "=" ++ pyRepr v) ++ ")"
  | enumv cls m => s!"<{cls}.{m}>"
  | exc e => e.cls ++ "(" ++ (match e.args with
      | some xs => ", ".intercalate (xs.map pyRepr)
      -- (only its message known: as the one argument it would be; `__repr__` flags this one)
      | Option.none => if e.msg.isEmpty then "" else Str.repr e.msg) ++ ")"

/-- `str(v)`. -/
def pyStr : Value → String
  | str s => s
  | v@(record _ _) => match v.tagged? with | some s => s | Option.none => pyRepr v
  | v => pyRepr v

def typeError {α} (what : String) (v : Value) : M α :=
  builtinRaise "TypeError" s!"{what}: '{v.typeName}'"

/-- A failed `Any` cast: noted in the world, then `TypeError`. -/
def castError {α} (what : String) (v : Value) : M α := do
  modify fun w => { w with castFailed := true,
                           castWhat := if w.castFailed then w.castWhat else s!"{what}: '{v.typeName}'" }
  v.typeError what

/-- A dynamic value used as an outside object: it must be one (no other is modelled there). -/
def asOutside (v : Value) : M Value :=
  match v with
  | handle _ _ => pure v
  | record "builtins.module" _ => pure v  -- (a module is an outside object too: `termios`)
  | v => castError "a value used as an outside object" v

/-- A dynamic value used as an object of a src/ class (one of `classes`: the class and its
subclasses), as mypy assumed it is: any other value is outside the model (a failed cast). -/
def asObject (v : Value) (classes : List String) : M Value :=
  match v with
  | ref c _ => if classes.contains c then pure v else castError "expected another class's object, got" v
  | _ => castError "expected a src/ object, got" v

/-- A block mypy finds unreachable on the platform the model is of (`if sys.platform == "win32":`):
its names have no types there, so it is not translated. Reached (another platform's
`sys.platform` given), the run is outside the model: noted as a failed cast, then an error. -/
def platformDead {α} : M α := do
  modify fun w => { w with castFailed := true,
                           castWhat := if w.castFailed then w.castWhat else "a block unreachable on this platform" }
  builtinRaise "SystemError" "a block unreachable on this platform"

def getItem (v k : Value) : M Value :=
  match v, k with
  | dict es, _ => match es.find? (fun (k', _) => pyEq k k') with
    | some (_, x) => pure x
    | Option.none => builtinRaise "KeyError" (pyRepr k)
  | list xs, int i | tuple xs, int i => List.getItem xs i
  | list xs, bool b | tuple xs, bool b => List.getItem xs (if b then 1 else 0)
  | str s, int i => do pure (str (← Str.getItem s i))
  -- An object's own `__getitem__` (an outside mapping, a NamedTuple): not modelled here.
  | handle _ _, _ | ref _ _, _ | record _ _, _ => castError "indexing this object is not modelled" v
  | _, _ => typeError "object is not subscriptable" v

/-- `d.get(k, default)`: dicts only. -/
def get (v k dflt : Value) : M Value :=
  match v with
  | dict es => pure ((es.find? (fun (k', _) => pyEq k k')).map (·.2) |>.getD dflt)
  | _ => builtinRaise "AttributeError" s!"'{v.typeName}' object has no attribute 'get'"

def len : Value → M Int
  | str s => pure s.length | list xs | tuple xs => pure xs.length | dict es => pure es.length
  | v => typeError "object has no len()" v

/-- `iter(v)`, eagerly. -/
def iter : Value → M (List Value)
  | str s => pure (s.toList.map fun c => str (String.singleton c))
  | list xs | tuple xs => pure xs
  | dict es => pure (es.map (·.1))
  | v => typeError "object is not iterable" v

/-- Whether Python can hash the value: lists and dicts (and a tuple holding one) cannot. -/
def hashable : Value → Bool
  | list _ | dict _ => false
  | tuple xs => xs.attach.all fun ⟨x, _⟩ => hashable x
  | _ => true

/-- CPython's TypeError for a key a dict or set cannot hold (`hash(x)` fails). -/
def hashCheck (x : Value) : M Unit :=
  if hashable x then pure () else typeError "unhashable type" x

def contains (container x : Value) : M Bool :=
  match container, x with
  | str s, str p => pure (Str.contains s p)
  | str _, _ => typeError "'in <string>' requires string as left operand" x
  | dict es, _ => do hashCheck x; pure (es.any fun (k, _) => pyEq k x)
  | list xs, _ | tuple xs, _ => pure (xs.any (pyEq · x))
  | v, _ => typeError "argument of type is not iterable" v

def keys : Value → M (List Value)
  | dict es => pure (es.map (·.1))
  | v => builtinRaise "AttributeError" s!"'{v.typeName}' object has no attribute 'keys'"
def values : Value → M (List Value)
  | dict es => pure (es.map (·.2))
  | v => builtinRaise "AttributeError" s!"'{v.typeName}' object has no attribute 'values'"
def items : Value → M (List (Value × Value))
  | dict es => pure es
  | v => builtinRaise "AttributeError" s!"'{v.typeName}' object has no attribute 'items'"

end Value

instance : Truthy Value := ⟨Value.truthy⟩

/-- `None` as `none`, anything else as `some`. -/
def Value.toOption : Value → Option Value
  | .none => Option.none  -- a bare `none` here would be `Value.none`, coerced to `some`
  | v => some v

/-- `str(v)`: an outside object answers through its `__str__`. -/
def Value.strM : Value → M String
  | .handle cls id => do
    match ← ext (cls ++ ".__str__") [.handle cls id] with
    | .str s => pure s
    | v => v.typeError "__str__ returned non-string"
  | v => pure v.pyStr
instance : PyStr Value := ⟨Value.pyStr⟩

/-- A typed value flowing into `Any`. -/
class ToValue (α : Type) where
  toValue : α → Value

/-- An `Any` used where mypy expects a type. Python does not check; a value of the wrong kind
fails at its first use. Here it fails at once, with `TypeError`. -/
class FromValue (α : Type) where
  fromValue : Value → M α

export ToValue (toValue)
export FromValue (fromValue)

instance : ToValue Value := ⟨id⟩
instance : FromValue Value := ⟨pure⟩
instance : ToValue String := ⟨.str⟩
instance : ToValue Int := ⟨.int⟩
instance : ToValue Bool := ⟨.bool⟩
instance : ToValue Float := ⟨.float⟩
instance : ToValue Unit := ⟨fun _ => .none⟩
instance {α} [ToValue α] : ToValue (Option α) := ⟨fun | some a => toValue a | none => .none⟩
instance {α} [ToValue α] : ToValue (List α) := ⟨fun xs => .list (xs.map toValue)⟩
instance {κ ν} [ToValue κ] [ToValue ν] : ToValue (Dict κ ν) :=
  ⟨fun d => .dict (d.entries.map fun (k, v) => (toValue k, toValue v))⟩
/-- A Python tuple: `(a, (b, c))` in Lean is the flat `(a, b, c)` it stands for. -/
class ToValueTuple (α : Type) where
  items : α → List Value

instance (priority := low) {α} [ToValue α] : ToValueTuple α := ⟨fun a => [toValue a]⟩
instance {α β} [ToValue α] [ToValueTuple β] : ToValueTuple (α × β) := ⟨fun (a, b) => toValue a :: ToValueTuple.items b⟩
instance {α β} [ToValue α] [ToValueTuple β] : ToValue (α × β) := ⟨fun p => .tuple (ToValueTuple.items p)⟩

instance : FromValue String := ⟨fun
  | .str s => pure s
  | v => match v.tagged? with | some s => pure s | Option.none => v.castError "expected str, got"⟩
instance : FromValue Int := ⟨fun | .int i => pure i | .bool b => pure (if b then 1 else 0)
                                  | v => v.castError "expected int, got"⟩
instance : FromValue Bool := ⟨fun | .bool b => pure b | v => v.castError "expected bool, got"⟩
instance : FromValue Float := ⟨fun | .float f => pure f | .int i => pure (Float.ofInt i)
                                    | v => v.castError "expected float, got"⟩
instance : FromValue Unit := ⟨fun | .none => pure () | v => v.castError "expected None, got"⟩
instance {α} [FromValue α] : FromValue (Option α) :=
  ⟨fun | .none => pure none | v => some <$> fromValue v⟩
instance {α} [FromValue α] : FromValue (List α) :=
  ⟨fun | .list xs | .tuple xs => xs.mapM fromValue | v => v.castError "expected list, got"⟩
instance {α β} [FromValue α] [FromValue β] : FromValue (α × β) :=
  ⟨fun | .tuple [a, b] | .list [a, b] => do pure (← fromValue a, ← fromValue b)
       | .tuple (a :: rest) | .list (a :: rest) => do pure (← fromValue a, ← fromValue (.tuple rest))
       | v => v.castError "expected a tuple, got"⟩

instance {κ ν} [FromValue κ] [FromValue ν] : FromValue (Dict κ ν) :=
  ⟨fun | .dict es => do pure ⟨← es.mapM fun (k, v) => do pure (← fromValue k, ← fromValue v)⟩
       | v => v.castError "expected dict, got"⟩

/-- A Python `bytes` whose type is known: its octets. -/
structure Bytes where
  data : List UInt8
  deriving BEq, DecidableEq, Inhabited, Repr

/-- An exception as a dynamic value: the heap object it is, when it has one (a `src/` class with
fields of its own); else itself. -/
instance : ToValue Exc := ⟨fun e => match e.obj with | some (c, a) => .ref c a | none => .exc e⟩
/-- A heap object read back as an exception value needs its class's MRO, which the object does not
carry: not modelled, flagged. -/
instance : FromValue Exc := ⟨fun | .exc e => pure e | v => v.castError "expected an exception, got"⟩

instance : ToValue Bytes := ⟨fun b => .bytes b.data⟩
instance : FromValue Bytes := ⟨fun | .bytes bs => pure ⟨bs⟩ | v => v.castError "expected bytes, got"⟩
instance : ToJson Bytes := ⟨fun b => Json.mkObj [("bytes", Json.str (hexOf b.data))]⟩
instance : FromJson Bytes := ⟨fun j => do
  let h ← j.getObjValAs? String "bytes"
  match ofHex? h with
  | some bs => pure ⟨bs⟩
  | none => throw "bad bytes hex"⟩
instance : Truthy Bytes := ⟨(!·.data.isEmpty)⟩
instance : PyStr Bytes := ⟨fun b => bytesRepr b.data⟩
instance : Append Bytes := ⟨fun a b => ⟨a.data ++ b.data⟩⟩

/-- Tagged JSON, so the tests can tell a list from a tuple and an int from a float. -/
partial def Value.toJson : Value → Json
  | .none => Json.null | .bool b => b | .int i => i | .float f => Lean.toJson f | .str s => s
  | .bytes bs => Json.mkObj [("bytes", Json.str (hexOf bs))]
  | .list xs => Json.mkObj [("list", Json.arr (xs.map Value.toJson).toArray)]
  | .tuple xs => Json.mkObj [("tuple", Json.arr (xs.map Value.toJson).toArray)]
  | .dict es => Json.mkObj [("dict", Json.arr (es.map fun (k, v) =>
      Json.arr #[k.toJson, v.toJson]).toArray)]
  | .handle cls id => Json.mkObj [("handle", Json.arr #[cls, id])]
  | .ref cls a => Json.mkObj [("ref", Json.arr #[cls, a])]
  | .record cls fs => Json.mkObj [("record", Json.arr #[cls, Json.arr (fs.map fun (k, v) =>
      Json.arr #[k, v.toJson]).toArray])]
  | .enumv cls m => Json.mkObj [("enum", Json.arr #[cls, m])]
  | .exc e => Json.mkObj [("exc", Json.arr #[e.cls, Json.arr (e.mro.map Json.str).toArray, e.msg,
      (match e.obj with
       | some (c, a) => Json.mkObj [("ref", Json.arr #[c, a])]
       | Option.none => Json.null),
      (match e.args with
       | some xs => Json.arr (xs.map Value.toJson).toArray
       | Option.none => Json.null)])]

partial def Value.fromJson? (j : Json) : Except String Value :=
  match j with
  | .null => pure .none
  | .bool b => pure (.bool b)
  | .num n => if n.exponent == 0 then pure (.int n.mantissa) else throw "non-integer number"
  | .str s => pure (.str s)
  | .arr _ => throw "untagged array"
  | .obj _ => do
    if let .ok bits := j.getObjValAs? Nat "f64" then return .float (Float.ofBits bits.toUInt64)
    if let .ok h := j.getObjValAs? String "bytes" then
      match ofHex? h with
      | some bs => return .bytes bs
      | Option.none => throw "bad bytes hex"
    if let .ok xs := j.getObjValAs? (Array Json) "list" then
      return .list (← xs.toList.mapM Value.fromJson?)
    if let .ok xs := j.getObjValAs? (Array Json) "tuple" then
      return .tuple (← xs.toList.mapM Value.fromJson?)
    if let .ok h := j.getObjValAs? (Array Json) "handle" then
      return .handle (← (h.getD 0 .null).getStr?) (← (h.getD 1 .null).getNat?)
    if let .ok h := j.getObjValAs? (Array Json) "ref" then
      return .ref (← (h.getD 0 .null).getStr?) (← (h.getD 1 .null).getNat?)
    if let .ok xs := j.getObjValAs? (Array Json) "exc" then
      let obj ← match xs.getD 3 .null with
        | .null => pure Option.none
        | r => do
          let h ← r.getObjValAs? (Array Json) "ref"
          pure (some (← (h.getD 0 .null).getStr?, ← (h.getD 1 .null).getNat?))
      let args ← match xs.getD 4 .null with
        | .null => pure Option.none
        | a => do pure (some (← (← a.getArr?).toList.mapM Value.fromJson?))
      return .exc { cls := ← (xs.getD 0 .null).getStr?,
                    mro := ← (← (xs.getD 1 .null).getArr?).toList.mapM (·.getStr?),
                    msg := ← (xs.getD 2 .null).getStr?, obj, args }
    if let .ok h := j.getObjValAs? (Array Json) "enum" then
      return .enumv (← (h.getD 0 .null).getStr?) (← (h.getD 1 .null).getStr?)
    if let .ok h := j.getObjValAs? (Array Json) "record" then
      let fs ← (h.getD 1 .null).getArr?
      return .record (← (h.getD 0 .null).getStr?) (← fs.toList.mapM fun f => do
        let f ← f.getArr?
        pure (← (f.getD 0 .null).getStr?, ← Value.fromJson? (f.getD 1 .null)))
    if let .ok es := j.getObjValAs? (Array (Array Json)) "dict" then
      return .dict (← es.toList.mapM fun e => do
        pure (← Value.fromJson? (e.getD 0 .null), ← Value.fromJson? (e.getD 1 .null)))
    throw "unknown tagged value"

instance : ToJson Value := ⟨Value.toJson⟩
instance : FromJson Value := ⟨Value.fromJson?⟩

/-- An exception as JSON: `{"exc": [cls, mro, str(e), obj, args]}`, the object a heap reference or
null, the arguments a list or null (unknown). -/
instance : ToJson Exc := ⟨fun e => Value.toJson (.exc e)⟩
instance : FromJson Exc := ⟨fun j => do
  match ← Value.fromJson? j with
  | .exc e => pure e
  | _ => throw "not an exception"⟩

end Py

namespace Py

open Lean

/-- `{"ret": v}` or `{"raise": [cls, mro, msg]}`, as the tests record the outside world's answers. -/
instance : FromJson Answer := ⟨fun j => do
  if let .ok v := j.getObjVal? "ret" then return .ret (← fromJson? v)
  let r ← j.getObjValAs? (Array Json) "raise"
  let args ← match r.getD 3 .null with
    | .null => pure none
    | a => do pure (some (← (← a.getArr?).toList.mapM Value.fromJson?))
  return .raise { cls := ← (r.getD 0 .null).getStr?, mro := ← fromJson? (r.getD 1 .null),
                  msg := ← (r.getD 2 .null).getStr?, args }⟩

instance : ToJson Call := ⟨fun c => Json.arr #[c.name, Json.arr (c.args.map toJson).toArray]⟩

end Py

/-! ### The heap: objects of mutable `src/` classes. -/

namespace Py

open Lean

/-- `object.__new__(cls)`: a fresh object with no attributes yet. -/
def alloc (cls : String) : M Value := do
  let w ← get
  set { w with heap := w.heap.push ⟨cls, []⟩ }
  pure (.ref cls w.heap.size)

def noAttribute {α} (cls attr : String) : M α :=
  builtinRaise "AttributeError" s!"'{cls}' object has no attribute '{attr}'"

/-- `obj.attr`. -/
def getAttr (r : Value) (attr : String) : M Value := do
  match r with
  | .ref cls a =>
    match (← get).heap[a]? with
    | some o => match o.attrs.find? (·.1 == attr) with
      | some (_, v) => pure v
      | Option.none => noAttribute cls attr
    | Option.none => builtinRaise "RuntimeError" "dangling reference"
  | v => noAttribute v.typeName attr

/-- `obj.attr`, falling back to the class attribute `dflt` when the object has none. -/
def getAttrOr (r : Value) (attr : String) (dflt : Value) : M Value :=
  tryCatch (getAttr r attr) fun e => if e.cls == "AttributeError" then pure dflt else throw e

/-- `obj.attr = v`. -/
def setAttr (r : Value) (attr : String) (v : Value) : M Unit := do
  match r with
  | .ref cls a =>
    let w ← get
    match w.heap[a]? with
    | some o =>
      let attrs := if o.attrs.any (·.1 == attr) then o.attrs.map fun p => if p.1 == attr then (attr, v) else p
        else o.attrs ++ [(attr, v)]
      set { w with heap := w.heap.set! a { o with attrs := attrs } }
    | Option.none => builtinRaise "RuntimeError" "dangling reference"
  | v => builtinRaise "AttributeError" s!"'{v.typeName}' object attribute '{attr}' is read-only"

/-- A field of a `record` value. -/
def fieldOf {α} [FromValue α] (cls : String) (fs : List (String × Value)) (k : String) : M α :=
  match fs.find? (·.1 == k) with
  | some (_, v) => fromValue v
  | Option.none => noAttribute cls k

instance : ToJson Obj := ⟨fun o => Json.arr #[o.cls, Json.arr (o.attrs.map fun (k, v) =>
  Json.arr #[k, toJson v]).toArray]⟩
instance : FromJson Obj := ⟨fun j => do
  let a ← j.getArr?
  let attrs ← (a.getD 1 .null).getArr?
  pure ⟨← (a.getD 0 .null).getStr?, ← attrs.toList.mapM fun p => do
    let p ← p.getArr?
    pure (← (p.getD 0 .null).getStr?, ← fromJson? (p.getD 1 .null))⟩⟩

end Py

/-! ### Exception objects -/

namespace Py

/-- `str(e)` as `BaseException.__str__` writes it from `e.args`. -/
def excMessage (o : Value) : M String := do
  match ← getAttrOr o "args" (.tuple []) with
  | .tuple [] => pure ""
  | .tuple [x] => x.strM
  | v => pure v.pyRepr

/-- An exception object built on the heap, as an exception value: its message, its arguments and
the object. -/
def excOfObj (cls : String) (mro : List String) (o : Value) : M Exc := do
  let msg ← excMessage o
  let args := match ← getAttrOr o "args" (.tuple []) with | .tuple xs => some xs | _ => none
  match o with
  | .ref c a => pure { cls := cls, mro := mro, msg := msg, args := args, obj := some (c, a) }
  | _ => pure { cls := cls, mro := mro, msg := msg, args := args }

/-- `raise e` for an exception object built on the heap. -/
def raiseObj {α} (cls : String) (mro : List String) (o : Value) : M α := do
  let msg ← excMessage o
  match o with
  | .ref c a => throw { cls := cls, mro := mro, msg := msg, obj := some (c, a) }
  | _ => throw { cls := cls, mro := mro, msg := msg }

/-- `e.attr` on a caught exception. -/
def Exc.attr (e : Exc) (a : String) : M Value :=
  match e.obj with
  | some (c, addr) => getAttr (.ref c addr) a
  | none =>
    -- `args`, and SystemExit's `code` (no argument: None; one: it; more: the tuple), from the
    -- arguments when they are known. Anything else (an OSError's `errno`), and any of these when
    -- only the message is, is not modelled: flagged, never refused.
    match a, e.args with
    | "args", some xs => pure (.tuple xs)
    | "code", some xs =>
      if e.mro.contains "SystemExit" then
        pure (match xs with | [] => .none | [x] => x | xs => .tuple xs)
      else Value.castError s!"the attribute {a} of a {e.cls} is not modelled" (.exc e)
    -- `URLError(reason)` keeps its argument as `reason`.
    | "reason", some (x :: _) =>
      if e.mro.any (fun m => m == "URLError" || m.endsWith ".URLError") then pure x
      else Value.castError s!"the attribute {a} of a {e.cls} is not modelled" (.exc e)
    -- `OSError(errno, strerror[, filename])`: with two or more arguments, those three.
    | "errno", some xs | "strerror", some xs | "filename", some xs =>
      if e.mro.any (fun m => m == "OSError" || m.endsWith ".OSError") then
        let i := if a == "errno" then 0 else if a == "strerror" then 1 else 2
        pure (if xs.length ≥ 2 then xs.getD i .none else .none)
      else Value.castError s!"the attribute {a} of a {e.cls} is not modelled" (.exc e)
    | _, _ => Value.castError s!"the attribute {a} of a {e.cls} is not modelled" (.exc e)


/-- `getattr(v, name)` with the name computed: a record's field, a heap object's attribute;
CPython's AttributeError otherwise (an outside object's, by a name known only now: flagged). -/
def Value.getAttrNamed (v : Value) (name : String) : M Value :=
  match v with
  | .record _ fs => match fs.lookup name with
    | some x => pure x
    | Option.none => builtinRaise "AttributeError" s!"'{v.className}' object has no attribute '{name}'"
  | .ref _ _ => getAttr v name
  | .handle _ _ => Value.castError "an outside object's attribute by a computed name" v
  | v => builtinRaise "AttributeError" s!"'{v.className}' object has no attribute '{name}'"

/-- An outside exception's attribute, for an exception value. -/
def Value.excAttr (v : Value) (a : String) : M Value :=
  match v with
  | .exc e => e.attr a
  -- (an outside exception object the outside world made, `HTTPError`: its attribute, an outside read)
  | .handle cls _ => ext (cls ++ "." ++ a) [v]
  | v => Value.castError s!"the attribute {a} of a value taken as an exception" v

/-- `x < y` as CPython's sort asks it (`PyObject_RichCompare`): an outside object's own `__lt__`,
or the right one's reflected `__gt__`, an outside call; any other pair by Python's order. -/
def sortLt (a b : Value) : M Bool :=
  match a, b with
  | .handle cls _, _ => do return (← ext (cls ++ ".__lt__") [a, b]).truthy
  | _, .handle cls _ => do return (← ext (cls ++ ".__gt__") [b, a]).truthy
  | _, _ => match Value.pyCmp? a b with
    | some o => pure (o == .lt)
    | none => builtinRaise "TypeError" s!"'<' not supported between instances of '{a.typeName}' and '{b.typeName}'"

/-- CPython 3.11's `list.sort` on fewer than 64 keys, comparison for comparison (every `<` it asks
is an outside call when an outside object is in it): the run at the front (`count_run`, a strictly
descending one reversed), then binary insertion of the rest (`binarysort`). The positions sorted. -/
partial def cpythonSort (ks : Array Value) : M (Array Nat) := do
  let n := ks.size
  let mut idx : Array Nat := Array.range n
  if n < 2 then return idx
  if n ≥ 64 then
    return (← Value.castError "sorting 64 or more outside objects (CPython's merges)" (.int n))
  let k := fun (i : Nat) => ks[i]!
  -- count_run
  let mut run := 2
  -- (each comparison only while the run can go on: a `←` in a `while` condition would be made
  -- before the bound is checked)
  if ← sortLt (k 1) (k 0) then
    while run < n do
      if ← sortLt (k run) (k (run - 1)) then run := run + 1 else break
    idx := (idx.extract 0 run).reverse ++ idx.extract run n
  else
    while run < n do
      if ← sortLt (k run) (k (run - 1)) then break else run := run + 1
  -- binarysort
  for start in [run:n] do
    let pivot := idx[start]!
    let mut l := 0
    let mut r := start
    while l < r do
      let p := l + (r - l) / 2
      if ← sortLt (k pivot) (k idx[p]!) then r := p else l := p + 1
    idx := ((idx.extract 0 l).push pivot) ++ (idx.extract l start) ++ idx.extract (start + 1) n
  return idx

/-- `sorted(xs, key=key, reverse=reverse)` and `xs.sort(...)`: each key computed once, in order;
a stable sort (descending when `reverse`, equal keys keeping their order, as Python's does);
`TypeError` when two neighbouring keys have no order. With an outside object among the keys, every
comparison is the outside call CPython makes, in its order (cpythonSort; `reverse` sorts the
reversed list, then reverses it back, as CPython does). -/
def sortByKey {α} (key : α → M Value) (reverse : Bool) (xs : List α) : M (List α) := do
  let ks ← xs.mapM key
  if ks.any (fun v => match v with | .handle _ _ => true | _ => false) then
    let pairs := if reverse then (xs.zip ks).reverse else xs.zip ks
    let order ← cpythonSort (pairs.map (·.2)).toArray
    let sorted := order.toList.filterMap fun i => (pairs[i]?).map (·.1)
    return if reverse then sorted.reverse else sorted
  let cmp := fun (a b : α × Value) => (Value.pyCmp? a.2 b.2).getD .eq
  let out := (xs.zip ks).mergeSort fun a b => if reverse then cmp a b != .lt else cmp a b != .gt
  for (a, b) in out.zip out.tail do
    if (Value.pyCmp? a.2 b.2).isNone then
      builtinRaise "TypeError" "'<' not supported between these keys"
  return out.map (·.1)

/-- `min(xs, key=key)` / `max(xs, key=key)`: the first item with the least (greatest) key. -/
def extremeByKey {α} (key : α → M Value) (isMax : Bool) : List α → M α
  | [] => builtinRaise "ValueError" s!"{if isMax then "max" else "min"}() iterable argument is empty"
  | x :: rest => do
    let mut best := x
    let mut bk ← key x
    for y in rest do
      let k ← key y
      match Value.pyCmp? k bk with
      | some o =>
        if (isMax && o == .gt) || (!isMax && o == .lt) then
          best := y
          bk := k
      | Option.none => builtinRaise "TypeError" "'<' not supported between these keys"
    return best


/-! ### Calls: Python's argument binding (Language Reference §6.3.4) -/

/-- How a formal parameter takes arguments. -/
inductive ParamKind where
  | posOnly | posOrKw | varPos | kwOnly | varKw
  deriving BEq, DecidableEq, Inhabited, Repr

/-- A formal parameter: name, kind, and its default (evaluated where the function is defined). -/
structure Param where
  name : String
  kind : ParamKind
  dflt : Option Value := none
  deriving Inhabited

/-- Bind a call's positional values and keyword arguments (in call order, `*` and `**` already
spread) to `params`, as CPython does: positional values fill the positional parameters, the rest
go to `*args` (a tuple) or are a `TypeError`; each keyword fills the parameter of its name (not a
positional-only one), a second value for one is a `TypeError`, an unknown name goes to `**kwargs`
(a dict, in call order) or is a `TypeError`; an unfilled parameter takes its default, else it is a
`TypeError`. The result has one value per parameter. -/
def bindArgs (fname : String) (params : List Param) (pos : List Value) (kws : List (String × Value)) :
    M (List Value) := do
  let ps := params.toArray
  let mut slots : Array (Option Value) := Array.replicate ps.size none
  let posIdx := (List.range ps.size).filter fun i =>
    (ps[i]!).kind == .posOnly || (ps[i]!).kind == .posOrKw
  let varPos := (List.range ps.size).find? fun i => (ps[i]!).kind == .varPos
  let varKw := (List.range ps.size).find? fun i => (ps[i]!).kind == .varKw
  for (v, j) in pos.zip (List.range pos.length) do
    if j < posIdx.length then
      slots := slots.set! (posIdx.getD j 0) (some v)
  let extra := pos.drop posIdx.length
  match varPos with
  | some i => slots := slots.set! i (some (.tuple extra))
  | none =>
    if !extra.isEmpty then
      builtinRaise "TypeError"
        s!"{fname}() takes {posIdx.length} positional arguments but {pos.length} were given"
  let mut more : List (Value × Value) := []
  for (k, v) in kws do
    match (List.range ps.size).find? fun i =>
        (ps[i]!).name == k && ((ps[i]!).kind == .posOrKw || (ps[i]!).kind == .kwOnly) with
    | some i =>
      if (slots[i]!).isSome then
        builtinRaise "TypeError" s!"{fname}() got multiple values for argument '{k}'"
      slots := slots.set! i (some v)
    | none =>
      if varKw.isSome then
        if more.any (fun (k', _) => k' == .str k) then
          builtinRaise "TypeError" s!"{fname}() got multiple values for keyword argument '{k}'"
        more := more ++ [(.str k, v)]
      else
        builtinRaise "TypeError" s!"{fname}() got an unexpected keyword argument '{k}'"
  if let some i := varKw then
    slots := slots.set! i (some (.dict more))
  let mut out : List Value := []
  for i in List.range ps.size do
    match slots[i]! with
    | some v => out := out ++ [v]
    | none =>
      match (ps[i]!).dflt with
      | some d => out := out ++ [d]
      | none =>
        let what := if (ps[i]!).kind == .kwOnly then "keyword-only" else "positional"
        builtinRaise "TypeError" s!"{fname}() missing 1 required {what} argument: '{(ps[i]!).name}'"
  return out


/-! ### Containers on the heap

A list, dict or set that a function mutates through a parameter, or that a caller passes to such
a parameter, is an object with identity, as every Python container is: `box` puts its contents on
the heap under `__items__`, and the operations below are Python's methods on it, raising what
Python raises. Containers nothing shares stay plain values. -/

/-- A container on the heap, holding `v`. -/
def box (cls : String) (v : Value) : M Value := do
  let r ← alloc cls
  setAttr r "__items__" v
  pure r

/-- A closure cell (CPython's `cell`): a variable a nested function reads that is assigned again
after the function is made, or that the nested function assigns (`nonlocal`). Both see one value. -/
def newCell (v : Value) : M Value := do
  let r ← alloc "builtins.cell"
  setAttr r "cell_contents" v
  pure r

def cellGet (r : Value) : M Value := getAttr r "cell_contents"

def cellSet (r v : Value) : M Unit := setAttr r "cell_contents" v

/-- A container's contents: read through the heap if it lives there. -/
def contents (v : Value) : M Value :=
  match v with
  | .ref cls _ =>
    if cls == "builtins.list" || cls == "builtins.dict" || cls == "builtins.set" then getAttr v "__items__"
    else pure v
  | _ => pure v

/-- Replace a heap container's contents. -/
def setContents (r v : Value) : M Unit := setAttr r "__items__" v

/-- A heap container's class: list, dict or set. -/
def isContainerCls (cls : String) : Bool :=
  cls == "builtins.list" || cls == "builtins.dict" || cls == "builtins.set"

/-- The shape of a container type, level by level: which levels are lists, sets and dicts (each
its own object), tuples (values, their items shaped), optional; anything else is a leaf. -/
inductive Shape where
  | leaf
  | list (s : Shape)
  | set (s : Shape)
  | dict (s : Shape)
  | tupleOf (s : Shape)
  | tuple (ss : List Shape)
  | opt (s : Shape)
  deriving Inhabited, Repr

/-- A value as fresh heap containers of `s`'s shape, every list, set and dict its own object: what
evaluating a Python expression that builds them makes. -/
partial def boxAs : Shape → Value → M Value
  | .list s, .list xs => do box "builtins.list" (.list (← xs.mapM (boxAs s)))
  | .set s, .list xs => do box "builtins.set" (.list (← xs.mapM (boxAs s)))
  | .dict s, .dict es => do box "builtins.dict" (.dict (← es.mapM fun (k, v) => do pure (k, ← boxAs s v)))
  | .tupleOf s, .tuple xs => do pure (.tuple (← xs.mapM (boxAs s)))
  | .tuple ss, .tuple xs =>
    if ss.length == xs.length then do pure (.tuple (← (ss.zip xs).mapM fun (s, x) => boxAs s x))
    else pure (.tuple xs)
  | .opt _, .none => pure .none
  | .opt s, v => boxAs s v
  | _, v => pure v

/-- A value with every list and dict in it (at any depth) its own heap object: Python's objects
for a container whose nested containers are reached and changed through other names. -/
partial def boxDeep : Value → M Value
  | .list xs => do box "builtins.list" (.list (← xs.mapM boxDeep))
  | .dict es => do box "builtins.dict" (.dict (← es.mapM fun (k, v) => do pure (k, ← boxDeep v)))
  | .tuple xs => do pure (.tuple (← xs.mapM boxDeep))
  | v => pure v

/-- `copy.deepcopy(v)` of a value: its containers copied at every level (as plain values; heap
ones read out). An object inside (a src/ object, an outside one) is not copied here (flagged). -/
partial def Value.deepCopy (v : Value) : M Value := do
  match v with
  | .ref c _ =>
    if isContainerCls c then Value.deepCopy (← getAttr v "__items__")
    else Value.castError "a deep copy of an object" v
  | .handle _ _ | .record _ _ => Value.castError "a deep copy of an object" v
  | .list xs => pure (.list (← xs.mapM Value.deepCopy))
  | .tuple xs => pure (.tuple (← xs.mapM Value.deepCopy))
  | .dict es => pure (.dict (← es.mapM fun (k, x) => do pure (k, ← Value.deepCopy x)))
  | v => pure v

/-- `copy.copy(v)`: a container's top level copied (its items the same); a value as it is. An
object's copy is not modelled (flagged). -/
def Value.shallowCopy (v : Value) : M Value := do
  match v with
  | .ref c _ =>
    if isContainerCls c then do box c (← getAttr v "__items__")
    else Value.castError "a copy of an object" v
  | .handle _ _ | .record _ _ => Value.castError "a copy of an object" v
  | v => pure v

/-- A dynamic value taken as a reference to a heap container (`node = child`): it must be one; a
container held by value here has no identity to share (flagged as not modelled). -/
def Value.asRef (v : Value) : M Value :=
  match v with
  | .ref c _ => if isContainerCls c then pure v else Value.castError "a container reference expected, got" v
  | .none => pure v
  | v => Value.castError "a reference to a container held by value" v

/-- A deep snapshot, at most `n` levels down: every heap container read out as the plain value it
holds now. Deeper nesting (or a container holding itself) is flagged as not modelled. -/
def derefN : Nat → Value → M Value
  | 0, v => Value.castError "containers nested deeper than modelled" v
  | n + 1, v@(.ref cls _) => if isContainerCls cls then do derefN n (← getAttr v "__items__") else pure v
  | n + 1, .list xs => do pure (.list (← xs.mapM (derefN n)))
  | n + 1, .tuple xs => do pure (.tuple (← xs.mapM (derefN n)))
  | n + 1, .dict es => do pure (.dict (← es.mapM fun (k, v) => do pure (k, ← derefN n v)))
  | _ + 1, v => pure v

/-- A deep snapshot: every heap container read out as the plain value it holds now. -/
def deref (v : Value) : M Value := derefN 64 v

/-- `obj.attr` as the container object it is — for an alias (`x = obj.items`) or an in-place
change (`obj.items.append(x)`): boxed on the heap, in place, the first time it is shared, so every
holder sees one object from then on, as in Python. -/
def fieldRef (o : Value) (attr : String) (s : Shape) : M Value := do
  let v ← getAttr o attr
  match v with
  | .ref _ _ | .none => pure v
  | v => do
    let r ← boxAs s v
    setAttr o attr r
    pure r

def normIdx (n i : Int) : Option Nat :=
  let j := if i < 0 then i + n else i
  if 0 ≤ j && j < n then some j.toNat else Option.none

/-- `c[k] = v`: a dict's key set (in place if present, else at the end); a list's index replaced. -/
def cSetItem (r k v : Value) : M Unit := do
  match ← contents r with
  | .dict es =>
    let es' := if es.any (fun (k', _) => Value.pyEq k k') then es.map fun (k', x) => if Value.pyEq k k' then (k', v) else (k', x)
      else es ++ [(k, v)]
    setContents r (.dict es')
  | .list xs =>
    match k with
    | .int i | .bool _ =>
      let i := match k with | .bool b => if b then 1 else 0 | .int i => i | _ => 0
      match normIdx xs.length i with
      | some j => setContents r (.list (xs.set j v))
      | Option.none => builtinRaise "IndexError" "list assignment index out of range"
    | _ => builtinRaise "TypeError" "list indices must be integers or slices"
  | c => Value.typeError "object does not support item assignment" c

/-- `c[k] = x` on a dynamic value held by value (nothing else refers to it): the container with
the item set — a dict's key replaced in place or added last, a list's index (IndexError out of
range); CPython's TypeErrors otherwise. -/
def Value.withItem (c k x : Value) : M Value :=
  match c, k with
  | .dict es, _ => do
    Value.hashCheck k
    if es.any (fun (k', _) => Value.pyEq k k') then
      pure (Value.dict (es.map fun (k', y) => if Value.pyEq k k' then (k', x) else (k', y)))
    else pure (Value.dict (es ++ [(k, x)]))
  | .list xs, .int i => match normIdx xs.length i with
    | some j => pure (Value.list (xs.set j x))
    | Option.none => builtinRaise "IndexError" "list assignment index out of range"
  | .list _, _ => builtinRaise "TypeError" s!"list indices must be integers or slices, not {k.typeName}"
  | .handle _ _, _ | .ref _ _, _ | .record _ _, _ => Value.castError "item assignment on this object is not modelled" c
  | _, _ => builtinRaise "TypeError" s!"'{c.typeName}' object does not support item assignment"

/-- `del c[k]` on a dynamic value held by value: the container without the item. -/
def Value.withoutItem (c k : Value) : M Value :=
  match c, k with
  | .dict es, _ => do
    Value.hashCheck k
    if es.any (fun (k', _) => Value.pyEq k k') then pure (Value.dict (es.filter fun (k', _) => !Value.pyEq k k'))
    else builtinRaise "KeyError" (Value.pyRepr k)
  | .list xs, .int i => match normIdx xs.length i with
    | some j => pure (Value.list (xs.eraseIdx j))
    | Option.none => builtinRaise "IndexError" "list assignment index out of range"
  | .handle _ _, _ | .ref _ _, _ | .record _ _, _ => Value.castError "item deletion on this object is not modelled" c
  | _, _ => builtinRaise "TypeError" s!"'{c.typeName}' object doesn't support item deletion"

/-- `bisect.insort(a, x, key=key)` on a list on the heap: CPython's `bisect_right` over the keys
(`key(x)` once, then `key(a[mid])` at each probe, `<` deciding), then `x` inserted there. -/
def bisectInsort (r x : Value) (key : Option (Value → M Value)) : M Unit := do
  let xs ← match ← contents r with
    | .list xs => pure xs
    | c => Value.typeError "object is not a list" c
  let kx ← match key with | some k => k x | Option.none => pure x
  let mut lo := 0
  let mut hi := xs.length
  for _ in List.range (xs.length + 1) do
    if lo < hi then
      let mid := (lo + hi) / 2
      let km ← match key with | some k => k (xs.getD mid .none) | Option.none => pure (xs.getD mid .none)
      if ← Value.cmpOp "<" kx km then hi := mid else lo := mid + 1
  setContents r (.list (xs.take lo ++ [x] ++ xs.drop lo))

/-- `c[lo:hi] = items` on a list on the heap: the slice replaced, in place. -/
def cSetSlice (r : Value) (lo hi : Option Int) (items : _root_.List Value) : M Unit := do
  match ← contents r with
  | .list xs => setContents r (.list (List.setSlice xs lo hi items))
  | c => Value.typeError "object does not support slice assignment" c

/-- `del c[k]`. -/
def cDelItem (r k : Value) : M Unit := do
  match ← contents r with
  | .dict es =>
    if es.any (fun (k', _) => Value.pyEq k k') then setContents r (.dict (es.filter fun (k', _) => !Value.pyEq k k'))
    else builtinRaise "KeyError" (Value.pyRepr k)
  | .list xs =>
    match k with
    | .int i => match normIdx xs.length i with
      | some j => setContents r (.list (xs.eraseIdx j))
      | Option.none => builtinRaise "IndexError" "list assignment index out of range"
    | _ => builtinRaise "TypeError" "list indices must be integers or slices"
  | c => Value.typeError "object does not support item deletion" c

/-- `c.append(x)`. -/
def cAppend (r x : Value) : M Unit := do
  match ← contents r with
  | .list xs => setContents r (.list (xs ++ [x]))
  | c => Value.typeError "object has no attribute 'append'" c

/-- `c.extend(xs)` and `c += xs` on a list. -/
def cExtend (r : Value) (ys : List Value) : M Unit := do
  match ← contents r with
  | .list xs => setContents r (.list (xs ++ ys))
  | c => Value.typeError "object has no attribute 'extend'" c

/-- A list's items (a value read from a heap list's contents). -/
def Value.listItems (v : Value) : M (List Value) :=
  match v with
  | .list xs | .tuple xs => pure xs
  | v => Value.castError "expected a list, got" v

/-- `c[i].m(...)` on a heap list's item held by value: the item (CPython's IndexError when there is
none), changed by `f`, put back. -/
def cUpdateAt (r : Value) (i : Int) (f : Value → M Value) : M Unit := do
  match ← contents r with
  | .list xs =>
    match normIdx xs.length i with
    | some j => match xs[j]? with
      | some x => do
        let y ← f x
        -- (re-read: `f` may itself have changed the list)
        match ← contents r with
        | .list ys => setContents r (.list (ys.set j y))
        | c => Value.typeError "object is not subscriptable" c
      | Option.none => builtinRaise "IndexError" "list index out of range"
    | Option.none => builtinRaise "IndexError" "list index out of range"
  | c => Value.typeError "object is not subscriptable" c

/-- `c.insert(i, x)`: clamped to the ends, as Python does. -/
def cInsert (r : Value) (i : Int) (x : Value) : M Unit := do
  match ← contents r with
  | .list xs =>
    let n : Int := xs.length
    let j := if i < 0 then max 0 (i + n) else min i n
    setContents r (.list (xs.insertIdx j.toNat x))
  | c => Value.typeError "object has no attribute 'insert'" c

/-- `c.pop()` / `c.pop(i)` on a list; `c.pop(k)` / `c.pop(k, d)` on a dict. -/
def cPop (r : Value) (k : Option Value) (dflt : Option Value := Option.none) : M Value := do
  match ← contents r with
  | .list xs =>
    let i := match k with | some (.int i) => i | _ => -1
    if xs.isEmpty then builtinRaise "IndexError" "pop from empty list" else
    match normIdx xs.length i with
    | some j => setContents r (.list (xs.eraseIdx j)); pure (xs.getD j .none)
    | Option.none => builtinRaise "IndexError" "pop index out of range"
  | .dict es =>
    let key := k.getD .none
    match es.find? (fun (k', _) => Value.pyEq key k') with
    | some (_, v) => setContents r (.dict (es.filter fun (k', _) => !Value.pyEq key k')); pure v
    | Option.none => match dflt with
      | some d => pure d
      | Option.none => builtinRaise "KeyError" (Value.pyRepr key)
  | c => Value.typeError "object has no attribute 'pop'" c

/-- `c.remove(x)`: the first equal item; `ValueError` when there is none. -/
def cRemove (r x : Value) : M Unit := do
  match ← contents r with
  | .list xs =>
    match xs.findIdx? (Value.pyEq · x) with
    | some j => setContents r (.list (xs.eraseIdx j))
    | Option.none => builtinRaise "ValueError" "list.remove(x): x not in list"
  | c => Value.typeError "object has no attribute 'remove'" c

/-- `c.clear()`. -/
def cClear (r : Value) : M Unit := do
  match ← contents r with
  | .list _ => setContents r (.list [])
  | .dict _ => setContents r (.dict [])
  | c => Value.typeError "object has no attribute 'clear'" c

/-- `c.update(other)` on a dict: each key set in turn. -/
def cUpdate (r other : Value) : M Unit := do
  -- (a dict on the heap too: what it holds now)
  match ← contents other with
  | .dict es => for (k, v) in es do cSetItem r k v
  | o => Value.typeError "update needs a mapping" o

/-- `c.setdefault(k, d)`: the value at `k`, set to `d` first when absent. -/
def cSetDefault (r k d : Value) : M Value := do
  match ← contents r with
  | .dict es => match es.find? (fun (k', _) => Value.pyEq k k') with
    | some (_, v) => pure v
    | Option.none => cSetItem r k d; pure d
  | c => Value.typeError "object has no attribute 'setdefault'" c

/-- `c[k]` as the container object it holds — for an alias (`x = c[k]`, then `x` changed in
place): boxed on the heap, in place, the first time it is shared, as `fieldRef` does for fields. -/
def cItemRef (r k : Value) (s : Shape) : M Value := do
  let v ← match ← contents r with
    | .dict es => match es.find? (fun (k', _) => Value.pyEq k k') with
      | some (_, v) => pure v
      | Option.none => builtinRaise "KeyError" (Value.pyRepr k)
    | .list xs => match k with
      | .int i => match normIdx xs.length i with
        | some j => pure (xs[j]!)
        | Option.none => builtinRaise "IndexError" "list index out of range"
      | _ => builtinRaise "TypeError" "list indices must be integers or slices"
    | c => Value.typeError "object is not subscriptable" c
  match v with
  | .ref _ _ | .none => pure v
  | v => do
    let b ← boxAs s v
    cSetItem r k b
    pure b

/-- `c.setdefault(k, d)` as the container object it holds or puts there (an alias). -/
def cSetDefaultRef (r k d : Value) (s : Shape) : M Value := do
  let _ ← cSetDefault r k d
  cItemRef r k s

/-- `s.add(x)` on a set (kept as a list in first-insertion order). -/
def cAdd (r x : Value) : M Unit := do
  match ← contents r with
  | .list xs => if xs.any (Value.pyEq · x) then pure () else setContents r (.list (xs ++ [x]))
  | c => Value.typeError "object has no attribute 'add'" c

/-- `s.discard(x)` on a set. -/
def cDiscard (r x : Value) : M Unit := do
  match ← contents r with
  | .list xs => setContents r (.list (xs.filter (!Value.pyEq · x)))
  | c => Value.typeError "object has no attribute 'discard'" c


/-- `range(start, stop, step)` as the values a `for` over it takes, in order; `ValueError` for a
zero step, as CPython raises. (`range(stop)` and `range(start, stop)` are the pure `Py.range`.) -/
def rangeStep (start stop step : Int) : M (List Int) :=
  if step == 0 then builtinRaise "ValueError" "range() arg 3 must not be zero"
  else
    let n : Int := if step > 0 then (stop - start + step - 1) / step else (start - stop - step - 1) / (-step)
    pure ((_root_.List.range n.toNat).map fun (i : Nat) => start + step * (i : Int))


/-- `@functools.lru_cache(maxsize)`: the cache (module state, oldest first) answers arguments it
holds — the entry then becomes the newest — and otherwise the body runs and its result is added,
the oldest dropped past `maxsize`. A call that raises adds nothing, as with `lru_cache`. The tests
start each example with the cache empty (`cache_clear()`). -/
def memo {α} [ToValue α] [FromValue α] (name : String) (maxsize : Option Nat) (key : Value)
    (compute : M α) : M α := do
  Value.hashCheck key  -- the arguments are the cache key: CPython's TypeError when one is unhashable
  let entries := fun (c : Value) => match c with | .list xs => xs | _ => []
  let hit := fun (e : Value) => match e with | .tuple [k, _] => Value.pyEq k key | _ => false
  let es := entries (← readGlobalOr name (.list []))
  match es.find? hit with
  | some (.tuple [_, v]) =>
    writeGlobal name (.list (es.filter (!hit ·) ++ [.tuple [key, v]]))
    fromValue v
  | _ =>
    let r ← compute
    let es := entries (← readGlobalOr name (.list [])) ++ [.tuple [key, toValue r]]
    let es := match maxsize with
      | some n => es.drop (es.length - n)
      | none => es
    writeGlobal name (.list es)
    pure r

end Py
