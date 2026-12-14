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

/-- The function table: a translated function by its qualified name, called with its arguments. -/
class Funcs where
  call : String → List Value → M Value

/-- `f(args)` for a callable value `f`: a src/ function's object runs it; any other callable is an
outside call. -/
def callValue [Funcs] (f : Value) (args : List Value) : M Value :=
  match f with
  | .record "builtins.function" fs =>
    -- A lambda or nested def is lifted under its own name, its captured values passed first.
    let caps := match fs.lookup "__captured__" with | some (.list cs) => cs | _ => []
    match fs.lookup "__lean__", fs.lookup "__qualname__" with
    | some (.str n), _ => Funcs.call n (caps ++ args)
    | _, some (.str n) => Funcs.call n args
    | _, _ => ext "callable.__call__" (f :: args)
  | _ => ext "callable.__call__" (f :: args)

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

instance : ForIn M Forever Unit where
  forIn _ b f := foreverLoop f b

end Py
