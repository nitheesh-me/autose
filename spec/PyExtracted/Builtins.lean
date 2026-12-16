import PyExtracted.Prelude
import PyExtracted.Object

/-!
# Builtins: iterators and loops

Python's iterator protocol, as CPython has it, for the iterables `src/` uses: `iter(x)` makes an
iterator object on the heap, `next(it)` advances it and raises `StopIteration` at the end (or gives
the default). A list iterator holds its list and an index, so over a container on the heap
(`Py.box`) it reads the list live and sees changes the loop body makes, as CPython's does.
`enumerate`, `zip` and `reversed` are iterator objects too, and an outside object's iterator
answers through the oracle (`__iter__`, `__next__`).

Loops go through the protocol as `ForIn M` instances whose `forIn` is a `partial_fixpoint`, so the
generated code keeps `for … do` with `break`, `continue` and `return`, and proofs can see into every
step (unlike Lean's opaque `repeat`): `for x in Py.PyIter.mk it do …` is a Python `for`, and
`for _ in Py.forever do …` a `while`.

Hand-written, like `Prelude.lean`; `tests/model/test_extracted.py` checks it through the code that
uses it.
-/

namespace Py

private def seqItems : Value → Option (List Value)
  | .list xs | .tuple xs => some xs
  | .str s => some (s.toList.map fun c => .str (String.singleton c))
  | .dict es => some (es.map (·.1))
  | _ => none

/-- `iter(x)`. -/
def iter (v : Value) : M Value := do
  match v with
  | .handle cls _ => ext (cls ++ ".__iter__") [v]
  | .ref cls _ =>
    if cls == "builtins.seq_iterator" || cls == "builtins.enumerate" || cls == "builtins.zip" ||
        cls == "builtins.reversed" then pure v  -- an iterator is its own iterator
    else
      match seqItems (← contents v) with
      | some _ => do
        let it ← alloc "builtins.seq_iterator"
        setAttr it "seq" v
        setAttr it "i" (.int 0)
        pure it
      | none => builtinRaise "TypeError" s!"'{v.typeName}' object is not iterable"
  | _ =>
    match seqItems v with
    | some _ => do
      let it ← alloc "builtins.seq_iterator"
      setAttr it "seq" v
      setAttr it "i" (.int 0)
      pure it
    | none => builtinRaise "TypeError" s!"'{v.typeName}' object is not iterable"

/-- The next item of an iterator, or `none` when it is exhausted. -/
partial def nextOpt (it : Value) : M (Option Value) := do
  match it with
  | .handle cls _ =>
    tryCatch (do pure (some (← ext (cls ++ ".__next__") [it])))
      fun e => if e.isa "StopIteration" then pure Option.none else throw e
  | .ref "builtins.seq_iterator" _ =>
    let items := (seqItems (← contents (← getAttr it "seq"))).getD []
    let i : Int := match ← getAttr it "i" with | .int i => i | _ => 0
    if i < (items.length : Int) then
      setAttr it "i" (.int (i + 1))
      pure (items[i.toNat]?)
    else pure Option.none
  | .ref "builtins.reversed" _ =>
    let items := (seqItems (← contents (← getAttr it "seq"))).getD []
    let i : Int := match ← getAttr it "i" with | .int i => i | _ => -1
    if 0 ≤ i && i < (items.length : Int) then
      setAttr it "i" (.int (i - 1))
      pure (items[i.toNat]?)
    else pure Option.none
  | .ref "builtins.enumerate" _ =>
    match ← nextOpt (← getAttr it "it") with
    | some x =>
      let n ← getAttr it "n"
      let k := match n with | .int k => k | _ => 0
      setAttr it "n" (.int (k + 1))
      pure (some (.tuple [n, x]))
    | Option.none => pure Option.none
  | .ref "builtins.zip" _ =>
    let its := match ← getAttr it "its" with | .list xs => xs | _ => []
    let mut out : List Value := []
    for j in its do
      match ← nextOpt j with
      | some x => out := out ++ [x]
      | Option.none => return Option.none  -- the shortest input ends it
    pure (if its.isEmpty then Option.none else some (.tuple out))
  | v => builtinRaise "TypeError" s!"'{v.typeName}' object is not an iterator"

/-- `next(it)` (raising `StopIteration` at the end) and `next(it, default)`. -/
def next (it : Value) (dflt : Option Value := Option.none) : M Value := do
  match ← nextOpt it, dflt with
  | some x, _ => pure x
  | Option.none, some d => pure d
  | Option.none, Option.none => builtinRaise "StopIteration"

/-- `enumerate(xs, start)`. -/
def enumerate (xs : Value) (start : Int := 0) : M Value := do
  let r ← alloc "builtins.enumerate"
  setAttr r "it" (← iter xs)
  setAttr r "n" (.int start)
  pure r

/-- `zip(a, b, …)` (not `strict`; see `Py.zipStrict`). -/
def zip (xs : List Value) : M Value := do
  let its ← xs.mapM iter
  let r ← alloc "builtins.zip"
  setAttr r "its" (.list its)
  pure r

/-- `reversed(seq)`: a sequence (a list, tuple, str, or dict's keys) from its end. -/
def reversed (seq : Value) : M Value := do
  match seqItems (← contents seq) with
  | some items =>
    let r ← alloc "builtins.reversed"
    setAttr r "seq" seq
    setAttr r "i" (.int ((items.length : Int) - 1))
    pure r
  | none => builtinRaise "TypeError" s!"'{seq.typeName}' object is not reversible"

/-- `xs.pop(i)` (`i` defaulting to -1) on a list held by value (in an attribute): the item and
the rest; CPython's `IndexError`s, as `Py.cPop` has them for a list on the heap. -/
def List.popAt {α : Type} [Inhabited α] (xs : List α) (k : Option Int) : M (α × List α) :=
  if xs.isEmpty then builtinRaise "IndexError" "pop from empty list" else
  match normIdx xs.length (k.getD (-1)) with
  | some j => pure (xs.getD j default, xs.eraseIdx j)
  | Option.none => builtinRaise "IndexError" "pop index out of range"

/-! ## `is`

Identity, for the values that have one: `None`, `True`/`False` and enum members are singletons; a
heap object is its address, an outside object its handle. Two values that differ are never the same
object. Two equal numbers, strings or containers may or may not be (CPython caches small ints and
interns some strings): the model does not decide that, and says so (castError), rather than guess. -/

/-- `a is b` when the model can tell. -/
def Value.identical? : Value → Value → Option Bool
  | .none, .none => some true
  | .bool a, .bool b => some (a == b)
  | .ref _ a, .ref _ b => some (a == b)
  | .handle c i, .handle d j => some (c == d && i == j)
  | .enumv c a, .enumv d b => some (c == d && a == b)
  -- Classes as values are singletons, by qualified name.
  | .record "builtins.type" a, .record "builtins.type" b => some (a == b)
  -- A module's `object()` sentinel: itself only.
  | .record "builtins.object" a, .record "builtins.object" b => some (a == b)
  | .record "builtins.object" _, _ | _, .record "builtins.object" _ => some false
  -- A singleton or an object against anything else: never the same object (`True is 1` is False).
  | .none, _ | _, .none | .bool _, _ | _, .bool _ | .ref _ _, _ | _, .ref _ _
  | .handle _ _, _ | _, .handle _ _ | .enumv _ _, _ | _, .enumv _ _ => some false
  | a, b => if Value.pyEq a b then Option.none else some false

/-- `a is b`. -/
def isIdentical (a b : Value) : M Bool :=
  match Value.identical? a b with
  | some r => pure r
  | Option.none => Value.castError "the identity of two equal values" a

/-- `del xs[lo:hi]`: everything outside the slice (Python's clamping, as `List.slice`). -/
def List.delSlice {α : Type} (xs : List α) (lo hi : Option Int) : List α :=
  let (a, b) := sliceBounds xs.length lo hi
  xs.take a ++ xs.drop b

/-- `del xs[i]`: CPython's IndexError out of range. -/
def List.delAt {α : Type} (xs : List α) (i : Int) : M (List α) :=
  match normIdx xs.length i with
  | some j => pure (xs.eraseIdx j)
  | Option.none => builtinRaise "IndexError" "list assignment index out of range"

/-- The binding of a dataclass constructor's `**mapping`, once every argument is evaluated: a key
that is no field (`free`: the fields the call leaves open) or that the call also names is CPython's
TypeError, and so is a required field that neither the call nor the mapping gives. -/
def kwCheck (free named required : List String) (d : Dict String Value) : M Unit := do
  for (k, _) in d.entries do
    if named.contains k then
      builtinRaise "TypeError" s!"__init__() got multiple values for argument '{k}'"
    if !free.contains k then
      builtinRaise "TypeError" s!"__init__() got an unexpected keyword argument '{k}'"
  for r in required do
    if (d.get? r).isNone then
      builtinRaise "TypeError" s!"__init__() missing 1 required argument: '{r}'"

/-- `f.is_integer()`: finite and equal to its floor (CPython: inf and nan are not integers). -/
def Float.isInteger (f : Float) : Bool := !f.isNaN && !f.isInf && f.floor == f

/-- `s.partition(sep)`: CPython's ValueError for an empty separator. -/
def Str.partitionM (s sep : String) : M (String × String × String) :=
  if sep.isEmpty then builtinRaise "ValueError" "empty separator" else pure (Str.partition s sep)

/-- `s.rpartition(sep)`: at the last occurrence — the first in the reversed string, reversed back;
`("", "", s)` when there is none; CPython's ValueError for an empty separator. -/
def Str.rpartitionM (s sep : String) : M (String × String × String) :=
  if sep.isEmpty then builtinRaise "ValueError" "empty separator" else
    let rev (x : String) : String := String.ofList x.toList.reverse
    let (a, b, c) := Str.partition (rev s) (rev sep)
    pure (if b.isEmpty then ("", "", s) else (rev c, sep, rev a))

/-- `s.isascii()`: every character below 128 (true for ""). -/
def Str.isascii (s : String) : Bool := s.toList.all (·.toNat < 128)

/-- `float(i)` for an int: CPython's OverflowError when it is too large for a float. -/
def intToFloat (i : Int) : M Float :=
  let f := Float.ofInt i
  if f.isInf then builtinRaise "OverflowError" "int too large to convert to float" else pure f

/-- `float(x)` for a dynamic value: numbers as CPython converts them; a string's parse is not
modelled (flagged, not guessed); None and containers are its TypeError. -/
def Value.toFloat : Value → M Float
  | .float f => pure f
  | .int i => intToFloat i
  | .bool b => pure (if b then 1.0 else 0.0)
  | .str s => Value.castError "float() of a string is not modelled" (.str s)
  | v@(.none) | v@(.list _) | v@(.tuple _) | v@(.dict _) =>
    builtinRaise "TypeError" s!"float() argument must be a string or a real number, not '{v.typeName}'"
  | v => Value.castError "float() of an object" v

/-- `int(x)` for a dynamic value: an int is itself, a bool 0 or 1, a float truncated toward zero
(CPython's ValueError for nan, OverflowError for an infinity), a str parsed as `int(s)` does; None
and containers are CPython's TypeError; an outside object's `__int__` is not modelled. -/
def Value.toInt : Value → M Int
  | .int i => pure i
  | .bool b => pure (if b then 1 else 0)
  | .float f => floatToInt f
  | .str s => parseInt s
  | v@(.none) | v@(.list _) | v@(.tuple _) | v@(.dict _) =>
    builtinRaise "TypeError" s!"int() argument must be a string, a bytes-like object or a real number, not '{v.typeName}'"
  | v => Value.castError "int() of an object" v

/-! ## any and all over a generator

`any(e for x in xs if c)` stops at the first true element and `all(…)` at the first false one: the
elements after it are never computed, so their effects (and exceptions) never happen. -/

/-- `any` over `xs`, `p` deciding each element in turn; stops at the first `true`. -/
def anyM {α : Type} : List α → (α → M Bool) → M Bool
  | [], _ => pure false
  | x :: r, p => do if ← p x then pure true else anyM r p

/-- `all` over `xs`, `p` deciding each element in turn; stops at the first `false`. -/
def allM {α : Type} : List α → (α → M Bool) → M Bool
  | [], _ => pure true
  | x :: r, p => do if ← p x then allM r p else pure false

/-- `any` decides at the first true element: what follows it is never run. -/
theorem anyM_stops {α : Type} (x : α) (r : List α) (p : α → M Bool) (h : p x = pure true) :
    anyM (x :: r) p = pure true := by
  simp [anyM, h]

/-- `all` decides at the first false element: what follows it is never run. -/
theorem allM_stops {α : Type} (x : α) (r : List α) (p : α → M Bool) (h : p x = pure false) :
    allM (x :: r) p = pure false := by
  simp [allM, h]

/-- With no effects in the elements, `any` over a generator is `List.any` (stopping changes nothing). -/
@[simp] theorem anyM_pure {α : Type} (xs : List α) (f : α → Bool) :
    anyM xs (fun x => pure (f x)) = pure (xs.any f) := by
  induction xs with
  | nil => rfl
  | cons x r ih => cases h : f x <;> simp [anyM, h, ih]

/-- With no effects in the elements, `all` over a generator is `List.all`. -/
@[simp] theorem allM_pure {α : Type} (xs : List α) (f : α → Bool) :
    allM xs (fun x => pure (f x)) = pure (xs.all f) := by
  induction xs with
  | nil => rfl
  | cons x r ih => cases h : f x <;> simp [allM, h, ih]

/-- A bool as a value is truthy exactly when it is `True`. -/
@[simp] theorem truthy_toValue_bool (b : Bool) : truthy (toValue b) = b := by
  cases b <;> rfl

/-! ## Generators (spec/CORE.md, Iteration and generators)

A generator is what iterating it does: run its body, each `yield v` handing `v` to the consumer
(`k v state`), which says whether to go on. Calling a generator function builds one and runs
nothing. -/

/-- A generator of `α`s: its body, given the consumer of each item and the consumer's state. -/
structure Gen (α : Type) where
  run : {β : Type} → (α → β → M (ForInStep β)) → β → M β

/-- A generator whose call evaluates `m` (an argument with effects) first, when it is iterated. -/
def Gen.after {γ α : Type} (m : M γ) (g : γ → Gen α) : Gen α :=
  ⟨fun k b => do let c ← m; (g c).run k b⟩

/-- The consumer's exceptions, passing back through the generator body as `for` closes it
(`GeneratorExit` at the yield): no `except` clause in the body matches them, its `finally` blocks
run. -/
def closingThrough {α β : Type} (k : α → β → M (ForInStep β)) : α → β → M (ForInStep β) :=
  fun a b => tryCatch (k a b) fun e => throw { e with closing := e.closing + 1 }

/-- Past the generator: the consumer's exception goes on as it was. -/
def reopened {β : Type} (m : M β) : M β :=
  tryCatch m fun e => throw (if e.closing > 0 then { e with closing := e.closing - 1 } else e)

/-- `for x in g`: the body is the consumer; leaving it early (`break`, `return`, an exception)
closes the generator at its yield. -/
instance {α : Type} : ForIn M (Gen α) α where
  forIn g b f := reopened (g.run (closingThrough f) b)

/-- How a generator's run ended: its consumer stopped it (left its loop), or its body finished,
with the value it returned (`return v` in a generator: `StopIteration.value`). -/
inductive GenEnd (β ρ : Type) where
  | stopped (b : β)
  | finished (b : β) (r : ρ)

/-- A generator of `α`s that returns a `ρ` when it finishes (`Generator[α, None, ρ]`). -/
structure GenR (α ρ : Type) where
  run : {β : Type} → (α → β → M (ForInStep β)) → β → M (GenEnd β ρ)

/-- (A local's starting value before it is assigned: never iterated.) -/
instance {α ρ : Type} : Inhabited (GenR α ρ) := ⟨⟨fun _ b => pure (.stopped b)⟩⟩
instance {α : Type} : Inhabited (Gen α) := ⟨⟨fun _ b => pure b⟩⟩

/-- A generator whose call evaluates `m` (an argument with effects) first, when it is iterated. -/
def GenR.after {γ α ρ : Type} (m : M γ) (g : γ → GenR α ρ) : GenR α ρ :=
  ⟨fun k b => do let c ← m; (g c).run k b⟩

/-- The items alone (its return value dropped), as `for` and `list()` see it. -/
def GenR.toGen {α ρ : Type} (g : GenR α ρ) : Gen α :=
  ⟨fun k b => do
    match ← g.run k b with
    | .stopped b => pure b
    | .finished b _ => pure b⟩

instance {α ρ : Type} : ForIn M (GenR α ρ) α where
  forIn g b f := forIn g.toGen b f

/-- Run to its end: the items, in order, and the value it returned. -/
def GenR.toListR {α ρ : Type} (g : GenR α ρ) : M (List α × ρ) := do
  match ← g.run (fun a acc => pure (.yield (acc ++ [a]))) [] with
  | .finished xs r => pure (xs, r)
  | .stopped _ => builtinRaise "RuntimeError" "a generator stopped by a consumer that never stops"

/-- `next(g)` until `StopIteration`, its `value`: every item taken, then what the body returned. -/
def GenR.drain {α ρ : Type} (g : GenR α ρ) : M ρ := do
  match ← g.run (fun _ (u : Unit) => pure (.yield u)) () with
  | .finished _ r => pure r
  | .stopped _ => builtinRaise "RuntimeError" "a generator stopped by a consumer that never stops"

/-- How a `with` body ended: fell through, returned a value, or left by `break` / `continue`. -/
inductive Flow (ρ : Type) where
  | next | ret (v : ρ) | brk | cont
  deriving Inhabited

/-- `with cm() as x: body` for an `@contextmanager` generator: the generator runs to its yield, the
body is the consumer of that one item (an exception in it is raised in the generator at the yield,
which `finally` blocks see), then the generator runs on to its end. No yield, or a second one, is
contextlib's RuntimeError. -/
def withGen {α σ : Type} (g : Gen α) (body : α → M σ) : M σ := do
  let r ← g.run (fun a (acc : Option σ) => do
      match acc with
      | some _ => builtinRaise "RuntimeError" "generator didn't stop"
      | Option.none => pure (.yield (some (← body a)))) Option.none
  match r with
  | some v => pure v
  | Option.none => builtinRaise "RuntimeError" "generator didn't yield"

/-- `list(g)`: every item, in order. -/
def Gen.toList {α : Type} (g : Gen α) : M (List α) :=
  g.run (fun a acc => pure (.yield (acc ++ [a]))) []

/-! ## range

A range is lazy, as Python's is: `for i in range(a, b, c)` takes one value at a time and builds
nothing, so a loop that leaves early (or fails on its first step) over a huge range costs one step,
not the range's length. -/

/-- `range(start, stop, step)`. -/
structure Range where
  start : Int
  stop : Int
  step : Int

/-- `range(...)`, with CPython's `ValueError` for a zero step. -/
def rangeOf (start stop step : Int) : M Range :=
  if step == 0 then builtinRaise "ValueError" "range() arg 3 must not be zero"
  else pure ⟨start, stop, step⟩

/-- The loop over a range from `i`: one value, then the rest. -/
def rangeLoop {β : Type} (r : Range) (i : Int) (f : Int → β → M (ForInStep β)) (b : β) : M β :=
  if (r.step > 0 && i < r.stop) || (r.step < 0 && i > r.stop) then do
    match ← f i b with
    | .done b' => pure b'
    | .yield b' => rangeLoop r (i + r.step) f b'
  else pure b
partial_fixpoint

instance : ForIn M Range Int where
  forIn r b f := rangeLoop r r.start f b

/-! ## Integer operators, two's complement as CPython has them (`¬x = -x-1`) -/

def iand : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (m ^^^ (m &&& n))      -- m & ~n
  | .negSucc m, .ofNat n => .ofNat (n ^^^ (n &&& m))
  | .negSucc m, .negSucc n => .negSucc (m ||| n)          -- ~m & ~n = ~(m | n)

def ior : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (n ^^^ (n &&& m))    -- m | ~n = ~(n & ~m)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ (m &&& n))
  | .negSucc m, .negSucc n => .negSucc (m &&& n)          -- ~m | ~n = ~(m & n)

def ixor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)            -- m ^ ~n = ~(m ^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-- `a << k`; a negative count is CPython's ValueError. -/
def ishl (a k : Int) : M Int :=
  if k < 0 then builtinRaise "ValueError" "negative shift count" else pure (a * 2 ^ k.toNat)

/-- `a >> k`, rounding toward negative infinity; a negative count is CPython's ValueError. -/
def ishr (a k : Int) : M Int :=
  if k < 0 then builtinRaise "ValueError" "negative shift count" else pure (Int.fdiv a (2 ^ k.toNat))

/-- `a ** b` for ints: exact for b ≥ 0; a negative exponent gives a float in CPython, which an int
result cannot hold (flagged as the model's cast, not guessed). -/
def ipow (a b : Int) : M Int :=
  if b < 0 then Value.castError "int ** negative int is a float" (.int b) else pure (a ^ b.toNat)

/-- A number as CPython's arithmetic reads it (a bool is an int). -/
private def numOf : Value → Option (Int ⊕ Float)
  | .int i => some (.inl i) | .bool b => some (.inl (if b then 1 else 0)) | .float f => some (.inr f)
  | _ => Option.none

private def asFloat : Int ⊕ Float → Float
  | .inl i => Float.ofInt i | .inr f => f

/-- `a op b` (`+`, `-`, `*`) on dynamic values, as CPython's numbers, strings, lists and tuples do it;
CPython's TypeError for anything else. -/
def Value.arith (op : String) (a b : Value) : M Value :=
  match numOf a, numOf b with
  | some (.inl x), some (.inl y) =>
    if op == "+" then pure (.int (x + y)) else if op == "-" then pure (.int (x - y))
    else if op == "*" then pure (.int (x * y)) else bad
  | some x, some y =>
    let (fx, fy) := (asFloat x, asFloat y)
    if op == "+" then pure (.float (fx + fy)) else if op == "-" then pure (.float (fx - fy))
    else if op == "*" then pure (.float (fx * fy)) else bad
  | _, _ =>
    match op, a, b with
    | "+", .str x, .str y => pure (.str (x ++ y))
    | "+", .list x, .list y => pure (.list (x ++ y))
    | "+", .tuple x, .tuple y => pure (.tuple (x ++ y))
    | "*", .str x, .int n | "*", .int n, .str x => pure (.str (Str.mul x n))
    | "*", .list x, .int n | "*", .int n, .list x => pure (.list (List.flatten (List.replicate n.toNat x)))
    | _, _, _ => bad
where
  bad : M Value := builtinRaise "TypeError"
    s!"unsupported operand type(s) for {op}: '{a.typeName}' and '{b.typeName}'"

/-- `a op b` for dynamic values, as CPython dispatches it: an outside object's `__op__` (the left
operand's) or `__rop__` (the right one's), as an outside call; numbers, strings and sequences as
CPython computes them; anything else CPython's TypeError. (`%` on a string, printf-style
formatting, is not modelled.) -/
def Value.binop (op : String) (a b : Value) : M Value := do
  let dunder := match op with
    | "+" => "add" | "-" => "sub" | "*" => "mul" | "/" => "truediv" | "//" => "floordiv"
    | "%" => "mod" | "|" => "or" | "&" => "and" | "^" => "xor" | _ => "?"
  match a, b with
  | .handle cls _, _ => ext (cls ++ ".__" ++ dunder ++ "__") [a, b]
  | _, .handle cls _ => ext (cls ++ ".__r" ++ dunder ++ "__") [b, a]
  | .str _, _ => if op == "%" then Value.castError "printf-style formatting" a else Value.arith op a b
  | _, _ =>
    if op == "+" || op == "-" || op == "*" then Value.arith op a b else
    match op, numOf a, numOf b with
    | "|", _, _ | "&", _, _ | "^", _, _ =>
      match a, b with
      | .bool x, .bool y => pure (.bool (if op == "|" then x || y else if op == "&" then x && y else x != y))
      | _, _ => match numOf a, numOf b with
        | some (.inl x), some (.inl y) =>
          pure (.int (if op == "|" then ior x y else if op == "&" then iand x y else ixor x y))
        | _, _ => bad
    | "/", some x, some y => do pure (.float (← fdiv (asFloat x) (asFloat y)))
    | "//", some (.inl x), some (.inl y) => do pure (.int (← floordiv x y))
    | "%", some (.inl x), some (.inl y) => do pure (.int (← mod x y))
    | "//", some x, some y => do pure (.float (← ffloordiv (asFloat x) (asFloat y)))
    | "%", some x, some y => do pure (.float (← fmod (asFloat x) (asFloat y)))
    | _, _, _ => bad
where
  bad : M Value := builtinRaise "TypeError"
    s!"unsupported operand type(s) for {op}: '{a.typeName}' and '{b.typeName}'"

/-- `sum(xs)` of dynamic values: `0 + x₁ + x₂ + …`, each `+` as Python dispatches it. -/
def Value.sumOf (xs : List Value) : M Value := xs.foldlM (fun acc x => Value.binop "+" acc x) (.int 0)

/-- `sep.join(xs)` of dynamic values: each must be a str (CPython's TypeError names the first
that is not, by position). -/
def Str.joinValues (sep : String) (xs : List Value) : M String := do
  let mut out : List String := []
  for (x, i) in xs.zip (List.range xs.length) do
    match x with
    | .str t => out := out ++ [t]
    | v => builtinRaise "TypeError" s!"sequence item {i}: expected str instance, {v.typeName} found"
  pure (Str.join sep out)

/-! ## Sets (lists without repeats; compared unordered) -/

def setDiff {α : Type} (eq : α → α → Bool) (a b : List α) : List α := a.filter fun x => !b.any (eq x)
def setInter {α : Type} (eq : α → α → Bool) (a b : List α) : List α := a.filter fun x => b.any (eq x)
def setUnion {α : Type} (eq : α → α → Bool) (a b : List α) : List α := a ++ setDiff eq b a
def setSymDiff {α : Type} (eq : α → α → Bool) (a b : List α) : List α := setDiff eq a b ++ setDiff eq b a

/-! ## Functions as values

A function or class named as a value is CPython's object for it, identified as CPython does by
`module.qualname`: a `builtins.function` / `builtins.type` record. Calling one runs that function,
through the function table `Funcs` — every translated function, by name, generated once all of them
exist (`Funcs.lean`); only the functions that call a callable value take it, `[Py.Funcs]`. -/

/-- The function table: a translated function by its qualified name, called with its arguments.
`nospecialize`: the compiler would otherwise copy every function taking the table into each module
that calls it, specialised to the table there (gigabytes of C for nothing: the table is only ever
called through). -/
@[nospecialize] class Funcs where
  call : String → List Value → M Value
  /-- A function's `__qualname__` (CPython's messages name it) and parameters (names, kinds,
  defaults), when the table knows them. -/
  params : String → Option (String × List Param) := fun _ => none
  /-- A generator function's generator, from its arguments as values (its items and what it
  returns as values). -/
  gen : String → List Value → Option (GenR Value Value) := fun _ _ => none

/-- A bound method as a value (`getattr(obj, name)`, `obj.method` passed on): the object and the
function the class gives that name, by qualified name. -/
def methodValue (self : Value) (qual : String) : Value :=
  .record "builtins.method" [("__self__", self), ("__func__", .record "builtins.function" [("__qualname__", .str qual)])]

/-- `f(args)` for a callable value `f`: a src/ function's object (or a bound method) runs it
through the function table; an outside object's is an outside call; a builtin value is not
callable (TypeError). -/
def callValueKw [Funcs] (f : Value) (pos : List Value) (kws : List (String × Value)) : M Value :=
  -- A src/ function through the table: its arguments bound by Python's rules when its parameters
  -- are known (defaults, keywords, `*args`, `**kwargs`, CPython's TypeErrors), else positionally.
  let viaTable (n : String) (pre : List Value) : M Value := do
    match Funcs.params n with
    | some (q, ps) => Funcs.call n (pre ++ (← bindArgs q ps pos kws))
    | none =>
      if kws.isEmpty then Funcs.call n (pre ++ pos)
      else Value.castError "a call with keywords of a function whose parameters are not known" (.str n)
  let kwv : List Value := if kws.isEmpty then [] else [.dict (kws.map fun (k, v) => (.str k, v))]
  match f with
  | .record "builtins.generator.close" [("__self__", g)] => do
    -- `gen.close()`: one not started, or finished, just ends; one suspended inside would run its
    -- `finally` blocks (GeneratorExit), which the model does not resume into (flagged).
    if !pos.isEmpty || !kws.isEmpty then
      builtinRaise "TypeError" s!"generator.close() takes no arguments ({pos.length} given)"
    else
    match ← getAttr g "__state__" with
    | .str "new" | .str "done" => do setAttr g "__state__" (.str "done"); pure .none
    | _ => Value.castError "closing a generator suspended inside" g
  | .record "builtins.method" fs =>
    -- A bound method: its function, the object first.
    match fs.lookup "__self__", fs.lookup "__func__" with
    | some o, some (.record _ gs) =>
      (match gs.lookup "__qualname__" with
       | some (.str n) => do
         match Funcs.params n with
         | some (q, ps) => Funcs.call n (o :: (← bindArgs q (ps.drop 1) pos kws))
         | none =>
           if kws.isEmpty then Funcs.call n (o :: pos)
           else Value.castError "a call with keywords of a function whose parameters are not known" f
       | _ => Value.castError "a method value without its function" f)
    | _, _ => Value.castError "a method value without its function" f
  | .record "builtins.function" fs =>
    -- A lambda or nested def is lifted under its own name, its captured values passed first; the
    -- defaults it was made with (evaluated when its `def` ran) fill its parameters.
    let caps := match fs.lookup "__captured__" with | some (.list cs) => cs | _ => []
    let made := match fs.lookup "__kwdefaults__" with | some (.dict ds) => ds | _ => []
    match fs.lookup "__lean__", fs.lookup "__qualname__" with
    | some (.str n), _ => do
      match Funcs.params n with
      | some (q, ps) =>
        let ps := ps.map fun p => (match made.find? (fun (k, _) => k == .str p.name) with
          | some (_, d) => { p with dflt := some d }
          | none => p)
        Funcs.call n (caps ++ (← bindArgs q ps pos kws))
      | none => viaTable n caps
    | _, some (.str n) =>
      -- A src/ function through the table; an outside module's (`time.monotonic` passed on) is
      -- the outside call by that name.
      if ["gui.", "logic.", "tui."].any (fun (p : String) => n.startsWith p) then viaTable n []
      else ext n (pos ++ kwv)
    | _, _ => ext "callable.__call__" (f :: pos ++ kwv)
  -- An outside object: its own `__call__`, answered by the outside world.
  | .handle _ _ => ext "callable.__call__" (f :: pos ++ kwv)
  -- A src/ object or class called: its `__call__` or constructor, not reached this way.
  | v@(.ref _ _) | v@(.record _ _) => Value.castError "calling this object is not modelled" v
  -- Builtin values are not callable: CPython's TypeError.
  | v => builtinRaise "TypeError" s!"'{v.typeName}' object is not callable"

/-- An outside call with keywords spread at run time (`f(**d)`): the keywords as one dict after
the positional values, when there are any. -/
def extKw (name : String) (pos : List Value) (kws : List (String × Value)) : M Value :=
  ext name (pos ++ (if kws.isEmpty then [] else [.dict (kws.map fun (k, v) => (.str k, v))]))

/-- `dataclasses.fields(x)`: a record's fields in order, as `Field` objects with their `name`. -/
def Value.dataclassFields (v : Value) : M Value :=
  match v with
  | .record c fs =>
    if c.startsWith "builtins." then
      builtinRaise "TypeError" "must be called with a dataclass type or instance"
    else pure (.tuple (fs.map fun (k, _) => .record "dataclasses.Field" [("name", .str k)]))
  | _ => builtinRaise "TypeError" "must be called with a dataclass type or instance"

/-- `replace(x, **changes)` on a record's fields: each change to the field it names (an unknown
one is `__init__`'s TypeError, as `C(**fields)` raises it). -/
def Value.replaceFields (cls : String) (fs : List (String × Value)) (kws : List (String × Value)) :
    M (List (String × Value)) := do
  let mut out := fs
  for (k, v) in kws do
    if out.any (·.1 == k) then out := out.map fun (k', x) => if k' == k then (k', v) else (k', x)
    else builtinRaise "TypeError" s!"{cls}.__init__() got an unexpected keyword argument '{k}'"
  pure out

/-- `**v` at a call for a dynamic `v`: a dict's items with str keys (CPython's TypeErrors). -/
def Value.kwItems (v : Value) : M (List (String × Value)) :=
  match v with
  | .dict es => es.mapM fun (k, x) => match k with
    | .str s => pure (s, x)
    | _ => builtinRaise "TypeError" "keywords must be strings"
  | v => builtinRaise "TypeError" s!"argument after ** must be a mapping, not {v.typeName}"

/-- Each item through `f`. -/
def Gen.map {α β : Type} (f : α → β) (g : Gen α) : Gen β :=
  ⟨fun k b => g.run (fun a acc => k (f a) acc) b⟩

/-- Each item through `f`, an action (a cast from a value). -/
def Gen.mapM {α β : Type} (f : α → M β) (g : Gen α) : Gen β :=
  ⟨fun k b => g.run (fun a acc => do k (← f a) acc) b⟩

/-- A list's items, as a generator. -/
def Gen.ofList {α : Type} (xs : List α) : Gen α :=
  ⟨fun k b => do
    let mut acc := b
    for x in xs do
      match ← k x acc with
      | .done r => return r
      | .yield r => acc := r
    return acc⟩

/-! ### Generator objects

A generator function called where its generator is kept as a value (in a field, passed on as an
`Iterator`): an object on the heap holding the function, the arguments the call evaluated, and its
state. Iterating it runs the body through the function table (`Funcs.gen`), lazily, the consumer
taking each item as it is yielded. A loop that leaves it early leaves it suspended; resuming a
suspended one is not modelled (flagged), since the body cannot be re-entered mid-way here. -/

/-- The object a generator function's call makes (nothing of its body runs yet). -/
def newGenObj (name : String) (args : List Value) : M Value := do
  let g ← alloc "builtins.generator"
  setAttr g "__lean__" (.str name)
  setAttr g "__args__" (.list args)
  setAttr g "__state__" (.str "new")
  pure g

/-- A generator's items and result through `f` and `r`. -/
def GenR.map {α β ρ σ : Type} (f : α → β) (r : ρ → σ) (g : GenR α ρ) : GenR β σ :=
  ⟨fun k b => do
    match ← g.run (fun a acc => k (f a) acc) b with
    | .stopped b' => pure (.stopped b')
    | .finished b' x => pure (.finished b' (r x))⟩

/-- A generator that returns nothing (None, as a value). -/
def Gen.toGenR {α : Type} (g : Gen α) : GenR α Value :=
  ⟨fun {β} k b => do
    -- Whether the consumer stopped it, or it ran to its end.
    let r ← g.run (fun a (acc : β × Bool) => do
        match ← k a acc.1 with
        | .done b' => pure (.done (b', true))
        | .yield b' => pure (.yield (b', false))) (b, false)
    pure (if r.2 then .stopped r.1 else .finished r.1 .none)⟩

/-- Iterating a generator object: its body, run once (to the value it returns). -/
def genObjRunR [Funcs] (g : Value) : GenR Value Value :=
  ⟨fun k b => do
    match ← getAttr g "__state__" with
    | .str "new" =>
      let n ← match ← getAttr g "__lean__" with
        | .str n => pure n
        | _ => Value.castError "a generator object" g
      let args ← match ← getAttr g "__args__" with
        | .list xs => pure xs
        | _ => Value.castError "a generator object" g
      match Funcs.gen n args with
      | Option.none => Value.castError "a generator this model cannot run" g
      | some G =>
        setAttr g "__state__" (.str "running")
        let r ← tryCatch (G.run (fun a acc => do
            let st ← k a acc
            match st with
            | .done _ => setAttr g "__state__" (.str "suspended")
            | .yield _ => pure ()
            pure st) b)
          fun e => do setAttr g "__state__" (.str "done"); throw e
        if (← getAttr g "__state__") == .str "running" then setAttr g "__state__" (.str "done")
        pure r
    | .str "done" => pure (.finished b .none)
    | .str "running" => builtinRaise "ValueError" "generator already executing"
    | _ => Value.castError "resuming a generator a loop left" g⟩

/-- Iterating a generator object, its items only. -/
def genObjRun [Funcs] (g : Value) : Gen Value := (genObjRunR g).toGen

/-- `f(args)` for a callable value `f`, positional arguments only (Py.callValueKw). -/
def callValue [Funcs] (f : Value) (args : List Value) : M Value := callValueKw f args []

/-- `a, b, … = v` for a dynamic `v`: its `n` items, CPython's ValueError when there are more or
fewer, its TypeError for a value that is not iterable. Iterating an object (an outside one, or a
`src/` one with `__iter__`) is not modelled here. -/
def Value.unpack (v : Value) (n : Nat) : M (List Value) := do
  let items ← match v with
    | .str s => pure (s.toList.map fun c => Value.str (String.singleton c))
    | .bytes bs => pure (bs.map fun b => Value.int b.toNat)
    | .list xs | .tuple xs => pure xs
    | .dict es => pure (es.map (·.1))
    | .handle _ _ | .ref _ _ | .record _ _ => Value.castError "unpacking this object is not modelled" v
    | _ => builtinRaise "TypeError" s!"cannot unpack non-iterable {v.typeName} object"
  if items.length > n then builtinRaise "ValueError" s!"too many values to unpack (expected {n})"
  else if items.length < n then
    builtinRaise "ValueError" s!"not enough values to unpack (expected {n}, got {items.length})"
  else pure items

/-! ## Loops through the protocol -/

/-- An iterator, for `for … in` through `Py.next`. -/
structure PyIter where
  obj : Value

/-- One pass of a `for` over an iterator, then the next: `partial_fixpoint`, so proofs see each step. -/
def iterLoop {β : Type} (it : Value) (f : Value → β → M (ForInStep β)) (b : β) : M β := do
  match ← nextOpt it with
  | Option.none => pure b
  | some x =>
    match ← f x b with
    | .done b' => pure b'
    | .yield b' => iterLoop it f b'
partial_fixpoint

instance : ForIn M PyIter Value where
  forIn it b f := iterLoop it.obj f b

/-- The endless iterable a `while` loops over (it ends by `break` or `return`). -/
structure Forever

def forever : Forever := ⟨⟩

/-- One pass of a `while`, then the next. -/
def foreverLoop {β : Type} (f : Unit → β → M (ForInStep β)) (b : β) : M β := do
  match ← f () b with
  | .done b' => pure b'
  | .yield b' => foreverLoop f b'
partial_fixpoint

/-- The first `n` items (`itertools.islice(g, n)`; the rest never asked for). -/
def Gen.take {α : Type} (n : Nat) (g : Gen α) : Gen α :=
  ⟨fun {β} k b => do
    if n == 0 then pure b else
    let r ← g.run (fun a (acc : β × Nat) => do
        match ← k a acc.1 with
        | .done b' => pure (.done (b', acc.2 + 1))
        | .yield b' => pure (if acc.2 + 1 ≥ n then .done (b', acc.2 + 1) else .yield (b', acc.2 + 1))) (b, 0)
    pure r.1⟩

/-- `itertools.count(start, step)`: start, start + step, … without end. -/
def countLoop {β : Type} (i step : Int) (k : Value → β → M (ForInStep β)) (b : β) : M β := do
  match ← k (.int i) b with
  | .done b' => pure b'
  | .yield b' => countLoop (i + step) step k b'
partial_fixpoint

/-- `for x in v` for a dynamic `v`: a generator object lazily, an iterator (an outside one, a
`seq_iterator`) through `next`, any other iterable by its items. -/
partial def Value.iterGen [Funcs] (v : Value) : Gen Value :=
  match v with
  | .ref "builtins.generator" _ => genObjRun v
  | .record "itertools.count" [("start", .int a), ("step", .int d)] => ⟨fun k b => countLoop a d k b⟩
  | .record "itertools.islice" [("it", it), ("stop", .int n)] => Gen.take n.toNat (Value.iterGen it)
  | .record "itertools.islice" [("it", it), ("stop", .none)] => Value.iterGen it
  | .ref _ _ | .handle _ _ => ⟨fun k b => do
    let it ← Py.iter v
    Py.iterLoop it k b⟩
  | v => ⟨fun k b => do (Gen.ofList (← Value.iter v)).run k b⟩

/-- A dynamic iterable as a generator that returns a value: a generator object's own return
value; anything else returns None. -/
def Value.iterGenR [Funcs] (v : Value) : GenR Value Value :=
  match v with
  | .ref "builtins.generator" _ => genObjRunR v
  | v => (Value.iterGen v).toGenR

/-- `iter(f, sentinel)`: `f()` called for each item, until it returns the sentinel (`==`). -/
def callIterLoop [Funcs] {β : Type} (f sentinel : Value) (k : Value → β → M (ForInStep β)) (b : β) : M β := do
  let x ← callValue f []
  if Value.pyEq x sentinel then pure b else
  match ← k x b with
  | .done b' => pure b'
  | .yield b' => callIterLoop f sentinel k b'
partial_fixpoint

def iterCall [Funcs] (f sentinel : Value) : Gen Value := ⟨fun k b => callIterLoop f sentinel k b⟩

instance : ForIn M Forever Unit where
  forIn _ b f := foreverLoop f b


/-! ## Format specifications: `format(x, spec)` and f-string `{x:spec}`

CPython's mini-language, `[[fill]align][sign][z][#][0][width][grouping][.precision][type]`, for
int, bool, float and str. A spec CPython refuses (its ValueError), and the few it accepts that are
not modelled here (locale `n`, `c`), are flagged as not modelled, never guessed. -/

namespace Fmt

structure Spec where
  fill : Option Char := none
  align : Option Char := none
  sign : Char := '-'
  noNegZero : Bool := false
  alt : Bool := false
  zero : Bool := false
  width : Nat := 0
  group : Option Char := none
  prec : Option Nat := none
  ty : Option Char := none
deriving Inhabited

def takeDigits : List Char → List Char × List Char
  | c :: cs => if c.isDigit then let (d, r) := takeDigits cs; (c :: d, r) else ([], c :: cs)
  | [] => ([], [])

def digitsVal (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

def isAlign (c : Char) : Bool := c == '<' || c == '>' || c == '=' || c == '^'

/-- The spec, as CPython's parser reads it; `none` where it refuses the text. -/
def parse (s : String) : Option Spec := do
  let cs := s.toList
  let (fill, align, cs) : Option Char × Option Char × List Char := match cs with
    | f :: a :: r => if isAlign a then (some f, some a, r)
        else if isAlign f then (none, some f, a :: r) else (none, none, cs)
    | [a] => if isAlign a then (none, some a, []) else (none, none, cs)
    | [] => (none, none, [])
  let (sign, cs) : Char × List Char := match cs with
    | c :: r => if c == '+' || c == '-' || c == ' ' then (c, r) else ('-', cs)
    | [] => ('-', [])
  let (z, cs) : Bool × List Char := match cs with | 'z' :: r => (true, r) | _ => (false, cs)
  let (alt, cs) : Bool × List Char := match cs with | '#' :: r => (true, r) | _ => (false, cs)
  -- `0` before the width: a fill of zeros, unless a fill was given.
  let (zero, cs) : Bool × List Char := match fill, cs with
    | none, '0' :: r => (true, r) | _, _ => (false, cs)
  let (wd, cs) := takeDigits cs
  let (group, cs) : Option Char × List Char := match cs with
    | ',' :: r => (some ',', r) | '_' :: r => (some '_', r) | _ => (none, cs)
  if let c :: _ := cs then if c == ',' || c == '_' then failure
  let (prec, cs) ← match cs with
    | '.' :: r => let (pd, r) := takeDigits r
                  if pd.isEmpty then (none : Option (Option Nat × List Char)) else some (some (digitsVal pd), r)
    | _ => some (none, cs)
  let ty ← match cs with
    | [] => some none
    | [t] => some (some t)
    | _ => (none : Option (Option Char))
  pure { fill, align, sign, noNegZero := z, alt, zero, width := digitsVal wd, group, prec, ty }

def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

/-- Digits grouped from the right, `k` to a group; zero-padded (CPython's `0` fill) until the
result is at least `minWidth` long, never starting with a separator. -/
def groupDigits (ds : List Char) (sep : Char) (k : Nat) (minWidth : Nat) : String :=
  let render (ds : List Char) : List Char :=
    let rec go (rev : List Char) (fuel : Nat) : List Char :=
      match fuel with
      | 0 => []
      | fuel + 1 =>
        if rev.length ≤ k then rev.reverse
        else go (rev.drop k) fuel ++ [sep] ++ (rev.take k).reverse
    go ds.reverse (ds.length + 1)
  let rec pad (ds : List Char) : Nat → List Char
    | 0 => render ds
    | fuel + 1 => if (render ds).length ≥ minWidth then render ds else pad ('0' :: ds) fuel
  String.ofList (pad ds (minWidth + 1))

/-- Lay out a number: sign, prefix (`0x`), integer digits (grouped), the rest (fraction,
exponent, `%`), padded to the width. -/
def layout (sp : Spec) (signStr pre : String) (ds : List Char) (rest : String) : String :=
  let fill := if sp.zero then '0' else sp.fill.getD ' '
  let align := sp.align.getD (if sp.zero then '=' else '>')
  let gk := if sp.ty == some 'x' || sp.ty == some 'X' || sp.ty == some 'o' || sp.ty == some 'b' then 4 else 3
  let lead := signStr.length + pre.length + rest.length
  let minW := if fill == '0' && align == '=' && sp.width > lead then sp.width - lead else 0
  let digits := match sp.group with
    | some g => groupDigits ds g gk minW
    | none => String.ofList (List.replicate (minW - ds.length) '0' ++ ds)
  let body := digits ++ rest
  let n := signStr.length + pre.length + body.length
  let padN := sp.width - n
  let fills (k : Nat) := String.ofList (List.replicate k fill)
  match align with
  | '<' => signStr ++ pre ++ body ++ fills padN
  | '^' => fills (padN / 2) ++ signStr ++ pre ++ body ++ fills (padN - padN / 2)
  | '=' => signStr ++ pre ++ fills padN ++ body
  | _ => fills padN ++ signStr ++ pre ++ body

def signOf (sp : Spec) (neg : Bool) : String :=
  if neg then "-" else if sp.sign == '+' then "+" else if sp.sign == ' ' then " " else ""

def natDigits (n base : Nat) (upper : Bool) : List Char :=
  (Nat.toDigits base n).map fun c => if upper then c.toUpper else c

/-- `|x|` (finite) with `p` digits after the point, rounded half-even on its exact value. -/
def fixedDigits (x : Float) (p : Nat) : String × String :=
  let (n, d) := floatExact x
  let q := toString (divRoundEven (n * 10 ^ p) d)
  let q := zeros (p + 1 - q.length) ++ q
  (String.ofList (q.toList.take (q.length - p)), String.ofList (q.toList.drop (q.length - p)))

/-- `|x|` (finite) to `p` significant digits (`p ≥ 1`), rounded half-even on its exact value, with
the decimal exponent of the first: `x ≈ d₁.d₂… × 10 ^ e`. -/
def sciDigits (x : Float) (p : Nat) : String × Int :=
  if x == 0 then (zeros p, 0) else
  let (n, d) := floatExact x
  let k := decPoint n d
  let sh : Int := (p : Int) - k
  let q := if sh ≥ 0 then divRoundEven (n * 10 ^ sh.toNat) d else divRoundEven n (d * 10 ^ (-sh).toNat)
  if q == 10 ^ p then (toString (10 ^ (p - 1)), k) else (toString q, k - 1)

def expStr (e : Int) (upper : Bool) : String :=
  let es := toString e.natAbs
  (if upper then "E" else "e") ++ (if e < 0 then "-" else "+") ++ (if es.length < 2 then "0" ++ es else es)

def stripZeros (frac : List Char) : List Char := (frac.reverse.dropWhile (· == '0')).reverse

/-- A finite, non-negative float's digits: (integer-part digits, the rest). -/
def floatBody (sp : Spec) (x : Float) : M (List Char × String) := do
  let upper := sp.ty == some 'E' || sp.ty == some 'G'
  let dot (frac : String) : String := if frac.isEmpty && !sp.alt then "" else "." ++ frac
  -- 'g', and no type with a precision (at least one digit after the point there).
  let general (p : Nat) (dot0 : Bool) : List Char × String :=
    let p := if p == 0 then 1 else p
    let (ds, e) := sciDigits x p
    let decpt := e + 1
    if decpt ≤ -4 || decpt > (if dot0 then (p : Int) - 1 else p) then
      let m := ds.toList
      let frac := if sp.alt then m.drop 1 else stripZeros (m.drop 1)
      (m.take 1, dot (String.ofList frac) ++ expStr e upper)
    else
      let m := ds.toList
      let (ip, fp) : List Char × List Char :=
        if decpt ≤ 0 then (['0'], List.replicate decpt.natAbs '0' ++ m)
        else (m.take decpt.toNat ++ List.replicate (decpt.toNat - m.length) '0', m.drop decpt.toNat)
      let fp := if sp.alt then fp else stripZeros fp
      (ip, if fp.isEmpty && dot0 && !sp.alt then ".0" else dot (String.ofList fp))
  match sp.ty with
  | some 'f' | some 'F' =>
    let (i, f) := fixedDigits x (sp.prec.getD 6)
    pure (i.toList, dot f)
  | some '%' =>
    let (i, f) := fixedDigits (x * 100) (sp.prec.getD 6)
    pure (i.toList, dot f ++ "%")
  | some 'e' | some 'E' =>
    let p := sp.prec.getD 6
    let (ds, e) := sciDigits x (p + 1)
    pure (ds.toList.take 1, dot (String.ofList (ds.toList.drop 1)) ++ expStr e upper)
  | some 'g' | some 'G' => pure (general (sp.prec.getD 6) false)
  | none => match sp.prec with
    | some p => pure (general p true)
    | none =>
      let r := floatRepr x
      let (ip, rest) := r.toList.span (·.isDigit)
      pure (ip, String.ofList rest)
  | _ => Value.castError "a float format type that is not modelled" (.str (toString sp.ty))

def floatFmt (sp : Spec) (x : Float) : M String := do
  if sp.ty == some 'c' || sp.ty == some 'n' || sp.ty == some 'd' || sp.ty == some 's' ||
     sp.ty == some 'x' || sp.ty == some 'X' || sp.ty == some 'o' || sp.ty == some 'b' then
    Value.castError "a float format type that is not modelled" (.float x)
  else
  let neg := x < 0 || (x == 0 && 1 / x < 0)
  if x.isNaN || x.isInf then
    let upper := sp.ty == some 'F' || sp.ty == some 'E' || sp.ty == some 'G'
    let w := if x.isNaN then "nan" else "inf"
    let w := if upper then w.toUpper else w
    let w := if sp.ty == some '%' then w ++ "%" else w
    pure (layout { sp with group := none } (signOf sp (neg && !x.isNaN)) "" w.toList "")
  else
    let (ip, rest) ← floatBody sp x.abs
    -- `-0` after rounding stays negative, unless `z`.
    let isZero := (ip ++ rest.toList).all (fun c => !c.isDigit || c == '0')
    pure (layout sp (signOf sp (neg && !(sp.noNegZero && isZero))) "" ip rest)

def intFmt (sp : Spec) (i : Int) : M String :=
  match sp.ty with
  | some 'e' | some 'E' | some 'f' | some 'F' | some 'g' | some 'G' | some '%' => do
    floatFmt sp (← intToFloat i)
  | none => floatless 10 "" false
  | some 'd' => floatless 10 "" false
  | some 'x' => floatless 16 "0x" false
  | some 'X' => floatless 16 "0X" true
  | some 'o' => floatless 8 "0o" false
  | some 'b' => floatless 2 "0b" false
  | _ => Value.castError "an int format type that is not modelled" (.int i)
where
  floatless (base : Nat) (pre : String) (upper : Bool) : M String :=
    if sp.prec.isSome || sp.noNegZero || (base != 10 && sp.group == some ',') then
      Value.castError "an int format spec CPython refuses" (.int i)
    else
      pure (layout sp (signOf sp (i < 0)) (if sp.alt then pre else "") (natDigits i.natAbs base upper) "")

def strFmt (sp : Spec) (s : String) : M String :=
  if !(sp.ty == none || sp.ty == some 's') || sp.sign != '-' || sp.alt || sp.noNegZero ||
     sp.group.isSome || sp.align == some '=' then
    Value.castError "a str format spec CPython refuses" (.str s)
  else
    let s := match sp.prec with | some p => String.ofList (s.toList.take p) | none => s
    let fill := if sp.zero then '0' else sp.fill.getD ' '
    let padN := sp.width - s.length
    let fills (k : Nat) := String.ofList (List.replicate k fill)
    pure <| match sp.align.getD '<' with
      | '>' => fills padN ++ s
      | '^' => fills (padN / 2) ++ s ++ fills (padN - padN / 2)
      | _ => s ++ fills padN

def withSpec {α} (spec : String) (v : Value) (k : Spec → M α) : M α :=
  match parse spec with
  | some sp => k sp
  | none => Value.castError s!"a format spec CPython refuses ({spec})" v

end Fmt

/-- `format(i, spec)` for an int. -/
def formatInt (i : Int) (spec : String) : M String :=
  if spec.isEmpty then pure (toString i) else Fmt.withSpec spec (.int i) (Fmt.intFmt · i)

/-- `format(b, spec)` for a bool: `str(b)` for an empty spec, else as the int. -/
def formatBool (b : Bool) (spec : String) : M String :=
  if spec.isEmpty then pure (if b then "True" else "False") else formatInt (if b then 1 else 0) spec

/-- `format(x, spec)` for a float. -/
def formatFloat (x : Float) (spec : String) : M String :=
  if spec.isEmpty then pure (floatRepr x) else Fmt.withSpec spec (.float x) (Fmt.floatFmt · x)

/-- `format(s, spec)` for a str. -/
def formatStr (s : String) (spec : String) : M String :=
  if spec.isEmpty then pure s else Fmt.withSpec spec (.str s) (Fmt.strFmt · s)

/-- `format(v, spec)` for a dynamic value: by its type. -/
def Value.format (v : Value) (spec : String) : M String :=
  match v with
  | .int i => formatInt i spec
  | .bool b => formatBool b spec
  | .float x => formatFloat x spec
  | .str s => formatStr s spec
  | .none => if spec.isEmpty then pure "None"
      else builtinRaise "TypeError" "unsupported format string passed to NoneType.__format__"
  | v => if spec.isEmpty then pure (pyStr v) else Value.castError "format() of this value is not modelled" v


/-! ## `str.encode` and `bytes.decode`

The two codecs the sources use, UTF-8 and ASCII, with CPython's error handlers. A Lean string holds
no lone surrogates, so every string encodes to UTF-8 whatever the handler. Another codec, and a
handler outside these, is flagged as not modelled, never guessed. -/

/-- The codec an encoding name stands for, as CPython's lookup normalises it: `utf-8` or `ascii`. -/
def codecOf (enc : String) : Option String :=
  let e := String.ofList (enc.toLower.toList.map fun c => if c == '-' || c == ' ' then '_' else c)
  if ["utf_8", "utf8", "u8", "utf", "cp65001"].contains e then some "utf-8"
  else if ["ascii", "us_ascii", "646", "us"].contains e then some "ascii"
  else none

/-- A character as CPython's messages show it: `\xe9`, `€`, `\U0001f600`. -/
def charEscape (c : Char) : String :=
  let n := c.toNat
  let hex (k : Nat) : String :=
    let h := String.ofList (Nat.toDigits 16 n)
    "".pushn '0' (k - h.length) ++ h
  if n < 0x100 then "\\x" ++ hex 2 else if n < 0x10000 then "\\u" ++ hex 4 else "\\U" ++ hex 8

def asciiEncode (s : String) (errors : String) : M Bytes := do
  let cs := s.toList
  let ok (c : Char) : Bool := c.toNat < 128
  match cs.findIdx? (!ok ·) with
  | none => pure ⟨cs.map (·.toNat.toUInt8)⟩
  | some i =>
    let bytesOf (t : String) : List UInt8 := t.toList.map (·.toNat.toUInt8)
    let each (f : Char → List UInt8) : M Bytes :=
      pure ⟨cs.flatMap fun c => if ok c then [c.toNat.toUInt8] else f c⟩
    match errors with
    | "strict" =>
      let run := ((cs.drop i).takeWhile (!ok ·)).length
      let what := if run == 1 then s!"character '{charEscape cs[i]!}' in position {i}"
        else s!"characters in position {i}-{i + run - 1}"
      builtinRaise "UnicodeEncodeError" s!"'ascii' codec can't encode {what}: ordinal not in range(128)"
    | "ignore" => each fun _ => []
    | "replace" => each fun _ => [63]
    | "backslashreplace" => each fun c => bytesOf (charEscape c)
    | "xmlcharrefreplace" => each fun c => bytesOf s!"&#{c.toNat};"
    | h => Value.castError s!"the error handler {h} is not modelled" (.str s)

/-- `s.encode(encoding, errors)`. -/
def Str.encode (s : String) (encoding : String := "utf-8") (errors : String := "strict") : M Bytes :=
  match codecOf encoding with
  | some "utf-8" => pure ⟨s.toUTF8.data.toList⟩
  | some "ascii" => asciiEncode s errors
  | _ => Value.castError s!"the codec {encoding} is not modelled" (.str s)

/-- `b.decode(encoding, errors)`. -/
def Bytes.decode (b : Bytes) (encoding : String := "utf-8") (errors : String := "strict") : M String :=
  match codecOf encoding with
  | some "utf-8" =>
    match String.fromUTF8? (ByteArray.mk b.data.toArray) with
    | some s => pure s
    | none =>
      if errors == "strict" then builtinRaise "UnicodeDecodeError" "'utf-8' codec can't decode bytes"
      else Value.castError s!"decoding malformed UTF-8 with {errors} is not modelled" (.bytes b.data)
  | some "ascii" =>
    let ch (x : UInt8) : Char := Char.ofNat x.toNat
    match b.data.findIdx? (·.toNat ≥ 128) with
    | none => pure (String.ofList (b.data.map ch))
    | some i =>
      let each (f : UInt8 → String) : M String :=
        pure (String.join (b.data.map fun x => if x.toNat < 128 then (ch x).toString else f x))
      match errors with
      | "strict" =>
        let hex := String.ofList (Nat.toDigits 16 b.data[i]!.toNat)
        builtinRaise "UnicodeDecodeError"
          s!"'ascii' codec can't decode byte 0x{hex} in position {i}: ordinal not in range(128)"
      | "ignore" => each fun _ => ""
      | "replace" => each fun _ => "�"
      | "backslashreplace" => each fun x => charEscape (Char.ofNat x.toNat)
      | h => Value.castError s!"the error handler {h} is not modelled" (.bytes b.data)
  | _ => Value.castError s!"the codec {encoding} is not modelled" (.bytes b.data)

/-- `bytes.fromhex(s)`: pairs of hex digits, whitespace between pairs; else CPython's ValueError,
naming the position of the first character that does not fit (the end, for a lone digit). -/
def Bytes.fromhex (s : String) : M Bytes :=
  -- `i`: the position of the head of the list; the error is the offending position.
  let rec go : List Char → Nat → Except Nat (List UInt8)
    | [], _ => .ok []
    | c :: r, i =>
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' then go r (i + 1) else
      match hexDigit? c with
      | none => .error i
      | some x => match r with
        | d :: r' => match hexDigit? d with
          | some y => do pure ((x * 16 + y).toUInt8 :: (← go r' (i + 2)))
          | none => .error (i + 1)
        | [] => .error (i + 1)
  match go s.toList 0 with
  | .ok bs => pure ⟨bs⟩
  | .error i => builtinRaise "ValueError" s!"non-hexadecimal number found in fromhex() arg at position {i}"



/-- `xs.insert(i, x)`: clamped to the ends, as Python does. -/
def List.pyInsert {α} (xs : _root_.List α) (i : Int) (x : α) : _root_.List α :=
  let n : Int := xs.length
  let j := if i < 0 then max 0 (i + n) else min i n
  xs.insertIdx j.toNat x

/-- `xs.remove(x)`: the first item equal to `x` removed; CPython's ValueError when there is none. -/
def List.removeFirst {α} [BEq α] (xs : _root_.List α) (x : α) : M (_root_.List α) :=
  match xs.idxOf? x with
  | some i => pure (xs.eraseIdx i)
  | none => builtinRaise "ValueError" "list.remove(x): x not in list"


/-- `s.rfind(p)`: the last index where `p` starts, in code points; -1 when it does not occur (an
empty `p`: the length). -/
def Str.rfind (s p : String) : Int :=
  if p.isEmpty then s.length else
  let r := Str.find (String.ofList s.toList.reverse) (String.ofList p.toList.reverse)
  if r < 0 then -1 else (s.length : Int) - p.length - r

/-- `s.rfind(p, start, end)`: the last occurrence in `s[start:end]`, as an index of `s`. -/
def Str.rfindIn (s p : String) (start stop : Option Int) : Int :=
  let (a, b) := Str.adjustIndices s.length start stop
  if b - a < p.length then -1 else
  let r := Str.rfind (Str.slab s a b) p
  if r < 0 then -1 else r + a

/-- `s.index(p)` / `s.rindex(p)`: `find` / `rfind`, with CPython's ValueError when `p` does not
occur. -/
def Str.index (s p : String) : M Int :=
  let r := Str.find s p
  if r < 0 then builtinRaise "ValueError" "substring not found" else pure r

def Str.rindex (s p : String) : M Int :=
  let r := Str.rfind s p
  if r < 0 then builtinRaise "ValueError" "substring not found" else pure r

/-- `s.split(None, maxsplit)`: CPython's `split_whitespace` — at most `maxsplit` splits on runs of
whitespace (none negative: all); the rest, its leading whitespace dropped, is the last item. -/
def Str.splitWsMax (s : String) (maxsplit : Int) : List String :=
  if maxsplit < 0 then Str.splitWs s else
  let rec go (cs : List Char) (left : Nat) : List String :=
    let cs := cs.dropWhile Str.isSpaceChar
    if cs.isEmpty then [] else
    match left with
    | 0 => [String.ofList cs]
    | left + 1 =>
      let (w, rest) := cs.span (fun c => !Str.isSpaceChar c)
      String.ofList w :: go rest left
  go s.toList maxsplit.toNat

/-- `s.split(sep, maxsplit)`: at most `maxsplit` splits from the left (a negative one: no limit);
CPython's ValueError for an empty separator. -/
def Str.splitMax (s sep : String) (maxsplit : Int) : M (List String) :=
  if sep.isEmpty then builtinRaise "ValueError" "empty separator"
  else if maxsplit < 0 then Str.split s sep
  else
    let sp := sep.toList
    -- `fuel` bounds the steps (each takes a character or a separator, never neither).
    let rec go (fuel left : Nat) (cur : List Char) : List Char → List (List Char)
      | [] => [cur.reverse]
      | l@(c :: rest) =>
        match fuel, left with
        | 0, _ | _, 0 => [cur.reverse ++ l]
        | f + 1, k + 1 =>
          if Str.isPrefixOfList sp l then cur.reverse :: go f k [] (l.drop sp.length)
          else go f (k + 1) (c :: cur) rest
    pure ((go (s.length + 1) maxsplit.toNat [] s.toList).map String.ofList)


/-- `v[lo:hi]` on a dynamic value: a str, list, tuple or bytes sliced as its type slices; anything
else is CPython's TypeError. -/
def Value.slice (v : Value) (lo hi : Option Int) : M Value :=
  match v with
  | .str s => pure (.str (Str.slice s lo hi))
  | .list xs => pure (.list (List.slice xs lo hi))
  | .tuple xs => pure (.tuple (List.slice xs lo hi))
  | .bytes bs => pure (.bytes (List.slice bs lo hi))
  | v => builtinRaise "TypeError" s!"'{v.typeName}' object is not subscriptable"


/-- `ord(c)`: a one-character string's code point; CPython's TypeError for any other length. -/
def ord (s : String) : M Int :=
  match s.toList with
  | [c] => pure c.toNat
  | cs => builtinRaise "TypeError" s!"ord() expected a character, but string of length {cs.length} found"

/-- `chr(i)`: the character with that code point; CPython's ValueError outside its range (and a
surrogate, which a Lean string cannot hold, is flagged as not modelled). -/
def chr (i : Int) : M String :=
  if i < 0 || i > 0x10FFFF then builtinRaise "ValueError" "chr() arg not in range(0x110000)"
  else if 0xD800 ≤ i && i ≤ 0xDFFF then Value.castError "a surrogate character" (.int i)
  else pure (Char.ofNat i.toNat).toString


/-- `template.format(*pos, **kw)`, as CPython's `str.format` reads the template: `{{`/`}}` for a
brace, `{}`/`{0}`/`{name}` fields with a `!r`/`!s` conversion and a `:spec`; CPython's ValueError for
an unmatched brace or mixed numbering, KeyError for a missing name, IndexError for a missing
position. A field reaching into its value (`{a.b}`, `{a[0]}`) or a nested spec is not modelled. -/
def Str.formatWith (t : String) (pos : List Value) (kw : List (String × Value)) : M String := do
  let field (name conv spec : String) (auto : Option Nat) : M (String × Option Nat) := do
    if name.any (fun c => c == '.' || c == '[') || spec.any (· == '{') then
      Value.castError "a format field reaching into its value" (.str name)
    let (v, auto') ← if name.isEmpty then do
        match auto with
        | none => builtinRaise "ValueError" "cannot switch from manual field specification to automatic field numbering"
        | some n => match pos[n]? with
          | some v => pure (v, some (n + 1))
          | none => builtinRaise "IndexError" s!"Replacement index {n} out of range for positional args tuple"
      else if name.all Char.isDigit then do
        if auto.getD 0 != 0 then
          builtinRaise "ValueError" "cannot switch from automatic field numbering to manual field specification"
        let n := name.toNat!
        match pos[n]? with
        | some v => pure (v, none)
        | none => builtinRaise "IndexError" s!"Replacement index {n} out of range for positional args tuple"
      else match kw.lookup name with
        | some v => pure (v, auto)
        | none => builtinRaise "KeyError" (Str.repr name)
    let out ← match conv with
      | "" => if spec.isEmpty then Value.strM v else Value.format v spec
      | "s" => do formatStr (← Value.strM v) spec
      | "r" => do
        let r ← match v with
          | .handle _ _ => Value.castError "repr of an outside object" v
          | v => pure (Value.pyRepr v)
        formatStr r spec
      | c => builtinRaise "ValueError" s!"Unknown conversion specifier {c}"
    pure (out, auto')
  let rec go (fuel : Nat) (cs : List Char) (auto : Option Nat) (acc : String) : M String :=
    match fuel with
    | 0 => pure acc
    | f + 1 =>
      match cs with
      | [] => pure acc
      | '{' :: '{' :: r => go f r auto (acc.push '{')
      | '}' :: '}' :: r => go f r auto (acc.push '}')
      | '}' :: _ => builtinRaise "ValueError" "Single '}' encountered in format string"
      | '{' :: r =>
        let body := r.takeWhile (· != '}')
        if body.length == r.length then builtinRaise "ValueError" "Single '{' encountered in format string"
        else do
          let rest := r.drop (body.length + 1)
          let (head, spec) := match body.span (· != ':') with
            | (h, ':' :: sp) => (h, String.ofList sp)
            | (h, _) => (h, "")
          let (name, conv) := match head.span (· != '!') with
            | (n, '!' :: c) => (String.ofList n, String.ofList c)
            | (n, _) => (String.ofList n, "")
          let (s, auto') ← field name conv spec auto
          go f rest auto' (acc ++ s)
      | c :: r => go f r auto (acc.push c)
  go (t.length + 1) t.toList (some 0) ""


/-- `xs[i] = v`: the item at `i` (negative from the end) replaced; CPython's IndexError when there
is none. -/
def List.setAt {α} (xs : _root_.List α) (i : Int) (v : α) : M (_root_.List α) :=
  match normIndex xs.length i with
  | some j => if j < xs.length then pure (xs.set j v) else builtinRaise "IndexError" "list assignment index out of range"
  | none => builtinRaise "IndexError" "list assignment index out of range"


/-- `xs[i].m(…)` on an item of a list nothing else holds: the item (CPython's IndexError when
there is none, before `f` runs, as Python indexes before evaluating the arguments), changed by
`f`, put back. -/
def List.updateAt {α} (xs : _root_.List α) (i : Int) (f : α → M α) : M (_root_.List α) :=
  match normIndex xs.length i with
  | some j => match xs[j]? with
    | some x => do pure (xs.set j (← f x))
    | none => builtinRaise "IndexError" "list index out of range"
  | none => builtinRaise "IndexError" "list index out of range"

/-- `sep.join(xs)` for bytes. -/
def Bytes.join (sep : Bytes) (xs : List Bytes) : Bytes := ⟨sep.data.intercalate (xs.map (·.data))⟩

/-- `bytes.isspace` for one byte: space, \t, \n, \r, \x0b, \x0c. -/
def Bytes.isSpaceByte (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13 || c == 11 || c == 12

/-- `b.lstrip()`, `b.rstrip()`, `b.strip()`: ASCII whitespace off the start, the end, both. -/
def Bytes.lstrip (b : Bytes) : Bytes := ⟨b.data.dropWhile Bytes.isSpaceByte⟩
def Bytes.rstrip (b : Bytes) : Bytes := ⟨(b.data.reverse.dropWhile Bytes.isSpaceByte).reverse⟩
def Bytes.strip (b : Bytes) : Bytes := Bytes.rstrip (Bytes.lstrip b)

/-- `b.split(sep)` with an explicit separator: CPython's ValueError for an empty one. -/
def Bytes.split (b sep : Bytes) : M (List Bytes) :=
  if sep.data.isEmpty then builtinRaise "ValueError" "empty separator" else
  let rec go (fuel : Nat) (cur : List UInt8) : List UInt8 → List (List UInt8)
    | [] => [cur.reverse]
    | l@(c :: rest) =>
      match fuel with
      | 0 => [cur.reverse ++ l]
      | fuel + 1 =>
        if sep.data.isPrefixOf l then cur.reverse :: go fuel [] (l.drop sep.data.length)
        else go fuel (c :: cur) rest
  pure ((go (b.data.length + 1) [] b.data).map Bytes.mk)

/-- `b.split(sep, maxsplit)`: at most `maxsplit` splits from the left (a negative one: no limit). -/
def Bytes.splitMax (b sep : Bytes) (maxsplit : Int) : M (List Bytes) := do
  if sep.data.isEmpty then builtinRaise "ValueError" "empty separator" else
  if maxsplit < 0 then Bytes.split b sep else
  let rec go (fuel left : Nat) (cur : List UInt8) (l : List UInt8) : List (List UInt8) :=
    match fuel, left, l with
    | 0, _, l => [cur.reverse ++ l]
    | _, 0, l => [cur.reverse ++ l]
    | _, _, [] => [cur.reverse]
    | fuel + 1, left + 1, l@(c :: rest) =>
      if sep.data.isPrefixOf l then cur.reverse :: go fuel left [] (l.drop sep.data.length)
      else go fuel (left + 1) (c :: cur) rest
  pure ((go (b.data.length + 1) maxsplit.toNat [] b.data).map Bytes.mk)

/-- `a in b` for bytes: `a` occurs in `b` as a contiguous run (an empty `a` always does). -/
def Bytes.contains (b a : Bytes) : Bool :=
  let rec go : _root_.List UInt8 → Bool
    | [] => a.data.isEmpty
    | l@(_ :: rest) => a.data.isPrefixOf l || go rest
  go b.data


/-- `s.find(p, start)`: the first index at or after `start` (negative from the end, clamped as a
slice bound is) where `p` starts; -1 when none, or when `start` is past the end. -/
def Str.findFrom (s p : String) (start : Int) : Int :=
  let n : Int := s.length
  let a := if start < 0 then max 0 (start + n) else start
  if a > n then -1 else
  let r := Str.find (String.ofList (s.toList.drop a.toNat)) p
  if r < 0 then -1 else r + a


/-- `type(cm).__enter__(cm)` for a dynamic value: an outside object's own; anything else is not
modelled here (a src/ class's context manager is translated where its type is known). -/
def withEnter (cm : Value) : M Value :=
  match cm with
  | .handle cls _ => ext (cls ++ ".__enter__") [cm]
  | v => Value.castError "a context manager, dynamically" v

/-- `type(cm).__exit__(cm, exc_type, …)`: its truthy answer suppresses the exception. -/
def withExit (cm : Value) (exc : Value) : M Value :=
  match cm with
  | .handle cls _ => ext (cls ++ ".__exit__") [cm, exc]
  | v => Value.castError "a context manager, dynamically" v


/-- `xs[lo:hi:step]`, as CPython's `slice.indices` bounds it: a positive step from `lo` up to
before `hi`; a negative one from `lo` down to after `hi` (absent bounds: the whole sequence, in
that direction); CPython's ValueError for a zero step. -/
def List.sliceStep {α} (xs : _root_.List α) (lo hi : Option Int) (step : Int) : M (_root_.List α) :=
  let n : Int := xs.length
  if step == 0 then builtinRaise "ValueError" "slice step cannot be zero"
  else if step > 0 then
    let (a, b) := sliceBounds xs.length lo hi
    let picked := ((xs.drop a).take (b - a)).zipIdx.filter (fun (_, i) => (i : Int) % step == 0)
    pure (picked.map (·.1))
  else
    let norm (v : Int) : Int := if v < 0 then (if v + n < 0 then -1 else v + n) else min v (n - 1)
    let a := match lo with | some v => norm v | none => n - 1
    let b := match hi with | some v => norm v | none => -1
    -- the indices a, a+step, ... while above b
    let count : Nat := if a > b then ((a - b - 1) / (-step) + 1).toNat else 0
    pure ((_root_.List.range count).filterMap fun (k : Nat) => xs[(a + step * (k : Int)).toNat]?)

def Str.sliceStep (s : String) (lo hi : Option Int) (step : Int) : M String := do
  pure (String.ofList (← List.sliceStep s.toList lo hi step))

/-- `s.splitlines(keepends=True)`: each line with its line break (`\r\n` as one). -/
def Str.splitlinesKeep (s : String) : _root_.List String :=
  let rec go (cur : _root_.List Char) : _root_.List Char → _root_.List (_root_.List Char)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | '\r' :: '\n' :: rest => ('\n' :: '\r' :: cur).reverse :: go [] rest
    | c :: rest => if Str.isLineBreak c then (c :: cur).reverse :: go [] rest else go (c :: cur) rest
  (go [] s.toList).map String.ofList

end Py
