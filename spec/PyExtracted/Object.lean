import PyExtracted.Prelude

/-!
# Python's data model as a type class

`PyObject α` carries the dunder methods of a Python type whose values Lean represents as `α`.
Each field defaults to what CPython's `object` does, so an instance states only what its class
defines; the interpreter-level operations (`len`, `str`, `repr`, `==`, truthiness, `in`, `<`,
indexing) are calls through the class.

The builtin types are instances here; each translated `src/` class gets a generated instance
overriding the dunders it defines (and, for a dataclass, those Python synthesises). Methods are
in `Py.M`, since a user-defined dunder may have effects; for the builtins they are `pure`, and the
`@[simp]` lemmas below say so, so proofs can unfold them.

Values whose class is known only at run time (`Py.Value`: heap objects, outside objects, `Any`)
dispatch dynamically, through the instance for `Py.Value`.

Hand-written, like `Prelude.lean`; `tests/model/test_extracted.py` checks every builtin instance
against CPython (`test_data_model_agrees_with_cpython`).
-/

namespace Py

class PyObject (α : Type) where
  /-- `type(x).__name__`. -/
  typeName : String
  /-- The class's MRO by name, for `isinstance` and `except`. -/
  mro : List String := [typeName, "object"]
  /-- `repr(x)`: `object.__repr__` names the type. -/
  __repr__ : α → M String := fun _ => pure s!"<{typeName} object>"
  /-- `str(x)`: `object.__str__` is `repr`. -/
  __str__ : α → M String := __repr__
  /-- `x == y` for two values of the type. `object.__eq__` is identity, which only the instances
  for identity-bearing values (heap objects) can state; others give their own. -/
  __eq__ : α → α → M Bool
  /-- `len(x)`, when the type has one. -/
  __len__ : Option (α → M Int) := none
  /-- `bool(x)`: `__len__ () != 0` when there is a `__len__`, else true. -/
  __bool__ : α → M Bool := fun x => match __len__ with
    | some l => do return (← l x) != 0
    | none => pure true
  /-- `x < y`; `object` has none (`TypeError`). -/
  __lt__ : α → α → M Bool := fun _ _ =>
    builtinRaise "TypeError" s!"'<' not supported between instances of '{typeName}' and '{typeName}'"

export PyObject (__repr__ __str__ __eq__ __bool__ __lt__)

/-- `len(x)`: `TypeError` for a type with no `__len__`. -/
def len {α} [inst : PyObject α] (x : α) : M Int :=
  match inst.__len__ with
  | some l => l x
  | none => builtinRaise "TypeError" s!"object of type '{inst.typeName}' has no len()"

/-- `x != y`: the negation of `__eq__` (`object.__ne__`). -/
def ne {α} [PyObject α] (x y : α) : M Bool := do return !(← __eq__ x y)

/-! ## Builtin instances -/

instance : PyObject Unit where
  typeName := "NoneType"
  __repr__ _ := pure "None"
  __eq__ _ _ := pure true
  __bool__ _ := pure false

instance : PyObject Bool where
  typeName := "bool"
  mro := ["bool", "int", "object"]
  __repr__ b := pure (if b then "True" else "False")
  __eq__ a b := pure (a == b)
  __bool__ b := pure b
  __lt__ a b := pure (!a && b)

instance : PyObject Int where
  typeName := "int"
  __repr__ i := pure (toString i)
  __eq__ a b := pure (a == b)
  __bool__ i := pure (i != 0)
  __lt__ a b := pure (decide (a < b))

instance : PyObject Float where
  typeName := "float"
  __repr__ f := pure (Value.pyRepr (.float f))
  __eq__ a b := pure (a == b)
  __bool__ f := pure (f != 0)
  __lt__ a b := pure (a < b)

instance : PyObject String where
  typeName := "str"
  __repr__ s := pure (Str.repr s)
  __str__ s := pure s
  __eq__ a b := pure (a == b)
  __len__ := some fun s => pure s.length
  -- `len(s) != 0`, stated as the prelude's `Py.truthy` states it.
  __bool__ s := pure (s != "")
  __lt__ a b := pure (decide (a < b))

/-- An exception object: `str` is its message; `==` is the object's identity where it has one
(a heap object), else its class and message. -/
instance : PyObject Exc where
  typeName := "BaseException"
  -- `E(a, b)` from the arguments; only its message known: not modelled, flagged.
  __repr__ e := if e.args.isSome then pure (Value.pyRepr (.exc e))
    else Value.castError "repr of an exception whose arguments are not known" (.exc e)
  __str__ e := pure e.msg
  __eq__ a b := pure (Value.pyEq (.exc a) (.exc b))

instance : PyObject Bytes where
  typeName := "bytes"
  __repr__ b := pure (bytesRepr b.data)
  __eq__ a b := pure (a == b)
  __len__ := some fun b => pure b.data.length
  __bool__ b := pure (!b.data.isEmpty)
  __lt__ a b := pure (decide ((a.data.map UInt8.toNat) < (b.data.map UInt8.toNat)))

instance {α} [PyObject α] : PyObject (List α) where
  typeName := "list"
  __repr__ xs := do return "[" ++ ", ".intercalate (← xs.mapM __repr__) ++ "]"
  __eq__ xs ys := do
    if xs.length != ys.length then return false
    for (x, y) in xs.zip ys do
      if !(← __eq__ x y) then return false
    return true
  __len__ := some fun xs => pure xs.length
  __bool__ xs := pure (!xs.isEmpty)
  __lt__ xs ys := do
    -- Lexicographic, skipping equal items, as `list.__lt__` does.
    for (x, y) in xs.zip ys do
      if !(← __eq__ x y) then return ← __lt__ x y
    return decide (xs.length < ys.length)

/-- `repr` of a `tuple[X, ...]` held as a Lean list: CPython's `(a, b)`, `(a,)`, `()`. -/
def tupleRepr {α} [PyObject α] (xs : List α) : M String := do
  let rs ← xs.mapM __repr__
  return match rs with
    | [r] => "(" ++ r ++ ",)"
    | rs => "(" ++ ", ".intercalate rs ++ ")"

/-- `Optional[T]`: `None` or a `T`. -/
instance {α} [PyObject α] : PyObject (Option α) where
  typeName := "Optional"
  __repr__ | none => pure "None" | some x => __repr__ x
  __str__ | none => pure "None" | some x => __str__ x
  __eq__
    | none, none => pure true
    | some x, some y => __eq__ x y
    | _, _ => pure false
  -- The value, when there is one, answers `len`; `None` has none.
  __len__ := some fun
    | none => builtinRaise "TypeError" "object of type 'NoneType' has no len()"
    | some x => len x
  __bool__ | none => pure false | some x => __bool__ x
  __lt__
    | some x, some y => __lt__ x y
    | _, _ => builtinRaise "TypeError" "'<' not supported between instances of 'NoneType'"

instance {α β} [PyObject α] [PyObject β] : PyObject (α × β) where
  typeName := "tuple"
  __repr__ p := do return "(" ++ (← __repr__ p.1) ++ ", " ++ (← __repr__ p.2) ++ ")"
  __eq__ p q := do return (← __eq__ p.1 q.1) && (← __eq__ p.2 q.2)
  __len__ := some fun _ => pure 2
  __lt__ p q := do
    if !(← __eq__ p.1 q.1) then __lt__ p.1 q.1 else __lt__ p.2 q.2

/-- `dict`: insertion-ordered; equal when the keys match and their values are equal, in any order. -/
instance {κ ν} [PyObject κ] [PyObject ν] : PyObject (Dict κ ν) where
  typeName := "dict"
  __repr__ d := do
    let items ← d.entries.mapM fun (k, v) => do return (← __repr__ k) ++ ": " ++ (← __repr__ v)
    return "{" ++ ", ".intercalate items ++ "}"
  __eq__ a b := do
    if a.entries.length != b.entries.length then return false
    for (k, v) in a.entries do
      match ← b.entries.findM? (fun (k', _) => __eq__ k k') with
      | some (_, v') => if !(← __eq__ v v') then return false
      | none => return false
    return true
  __len__ := some fun d => pure d.entries.length

/-- A value whose class is known only at run time: dispatch on what it is. -/
instance : PyObject Value where
  typeName := "object"
  -- An outside object answers for itself (through the oracle); the rest are builtin values.
  __repr__
    | .handle cls id => do
      match ← ext (cls ++ ".__repr__") [.handle cls id] with
      | .str s => pure s
      | v => v.typeError "__repr__ returned non-string"
    | .exc e => if e.args.isSome then pure (Value.pyRepr (.exc e))
      else Value.castError "repr of an exception whose arguments are not known" (.exc e)
    | v => pure (Value.pyRepr v)
  __str__ v := Value.strM v
  __eq__ a b := pure (Value.pyEq a b)
  __len__ := some fun
    | .str s => pure s.length
    | .list xs | .tuple xs => pure xs.length
    | .dict es => pure es.length
    | v => builtinRaise "TypeError" s!"object of type '{v.typeName}' has no len()"
  __bool__ v := pure (Value.truthy v)
  __lt__ a b := match Value.pyCmp? a b with
    | some o => pure (o == .lt)
    | none => builtinRaise "TypeError" s!"'<' not supported between instances of '{a.typeName}' and '{b.typeName}'"

/-! ## The builtins are pure

What the translator used to emit inline is what the class computes; proofs rewrite with these. -/

@[simp] theorem len_string (s : String) : len s = pure s.length := rfl
@[simp] theorem len_list {α} [PyObject α] (xs : List α) : len xs = pure xs.length := rfl
@[simp] theorem str_string (s : String) : __str__ s = pure s := rfl
@[simp] theorem eq_string (a b : String) : __eq__ a b = pure (a == b) := rfl
@[simp] theorem eq_int (a b : Int) : __eq__ a b = pure (a == b) := rfl
@[simp] theorem bool_int (i : Int) : __bool__ i = pure (i != 0) := rfl
@[simp] theorem bool_bool (b : Bool) : __bool__ b = pure b := rfl
@[simp] theorem bool_value (v : Value) : __bool__ v = pure (Value.truthy v) := rfl
/-- For the builtins `__bool__` is the prelude's `Py.truthy`, so proofs written against
`Py.truthy` carry over. -/
@[simp] theorem bool_string (s : String) : __bool__ s = pure (truthy s) := rfl
@[simp] theorem bool_list {α} [PyObject α] (xs : List α) : __bool__ xs = pure (truthy xs) := rfl
@[simp] theorem bool_int' (i : Int) : __bool__ i = pure (truthy i) := rfl
@[simp] theorem ne_eq_bne {α} [PyObject α] (a b : α) : ne a b = (do return !(← __eq__ a b)) := rfl

end Py
