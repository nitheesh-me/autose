# Python → Lean extraction (`scripts/pyextract`)

The hand-written model in `spec/AutoSEModel/` mirrors Python one function at a time. The
extractor translates `src/` mechanically instead, in the way Charon and Aeneas do for Rust:

| Aeneas (Rust) | Here (Python) |
|---|---|
| Charon runs `rustc` and exports typed MIR/LLBC | `frontend.py` runs mypy and keeps its typed trees (`export_types`) |
| Aeneas turns LLBC into pure code in a `Result` monad | `lean.py` turns each function into Lean `do` code in `Py.M` |
| `Primitives.lean`: machine integers, slices, vectors | `PyExtracted/Prelude.lean`: `str`, `int`, `dict`, exceptions, truthiness |
| A supported subset; the rest is refused | The same, and every refusal is recorded with its reason |

```sh
uv run python -m scripts.pyextract                 # all of src/ → spec/PyExtracted/
uv run python -m scripts.pyextract --check         # fail if the committed Lean is stale
cd spec && lake build PyExtracted.All py-extracted
uv run --with hypothesis pytest tests/model/test_extracted.py -q   # translation validation
```

## The translation

* **Values.** `str` → `String`, `int` → `Int`, `bool` → `Bool`, `None` → `Unit`,
  `Optional[T]` → `Option T`, `list`/`Sequence`/`tuple[T, ...]` → `List T`, `tuple[A, B]` → `A × B`,
  `dict`/`Mapping` → `Py.Dict` (an insertion-ordered association list, as Python's dict is),
  `set` → a duplicate-free `List`. Enums become inductive types with a `.value`; dataclasses,
  NamedTuples and plain classes become structures of their attributes.
* **Effects.** Every function returns `Py.M α = ExceptT Py.Exc (StateT Py.World Option) α`.
  A `raise` is `throw` with the class name and MRO, so `except (A, B)` tests membership by name.
  The state sits *under* the exceptions, as in Python: a `raise` keeps the calls made and heap
  writes done before it. The `Option` layer exists only so that `partial_fixpoint` can define
  recursion; terminating code never meets it.
* **The outside world.** A call that leaves `src/` (`time.time()`, `subprocess.run`,
  `Path.read_text`, a callback field, `hashlib.sha256`) is `Py.ext name args`: logged in
  `World.trace` and answered from `World.oracle`. Objects from outside `src/` are `Py.Value.handle`s
  known by class and identity; using one (a method, an attribute, `str`, `len`, iteration, an
  operator) is again an outside call. Unions of builtins and outside objects are `Py.Value`s,
  narrowed by `isinstance`.
* **Statements.** Python's imperative bodies map onto `do` notation: locals are `let mut`
  (hoisted to the top, as Python's function scope is), `for`/`while`/`break`/`continue`/`return`
  are Lean's, and `try`/`except` is `try … catch`. Expressions with effects are sequenced left to
  right; `and`/`or`/`if`-expressions short-circuit as Python does.
* **Import-time inputs.** A module constant computed at import by outside calls
  (`os.environ.get(...)`, `Path(__file__)...`) is an input: functions read it with
  `Py.readGlobal`, from `World.globals`, and the tests pass in the value the running Python has.
  A constant holding an outside object (`re.compile(...)`) is read as a fixed handle.
* **The heap.** Plain classes, and records something mutates after construction, are heap
  objects: a `Py.Value.ref` into `World.heap`. `obj.x` is `Py.getAttr`, `obj.x = v` is
  `Py.setAttr`, `C(args)` is `Py.alloc` then `__init__` (and `super().__init__`), and a mutating
  call on an attribute (`self.items.append(x)`) reads, changes and writes the attribute back.
  Records are immutable values (`Value.record` when they cross into a dynamic value). A class with
  a base from outside `src/` (`threading.Event`, an HTTP server) is refused: its objects carry
  state the heap cannot hold. A method call that a subclass overrides is refused until dispatch
  is modelled. A container held in an attribute is treated as owned by its object (no other
  reference to it), which the differential tests check.
* **mypy's narrowing.** Where mypy has narrowed `Optional[T]` to `T`, the translation inserts
  `Py.narrow`; where a `T` flows into an `Optional[T]`, `some`.
* **Aliasing.** A container may be mutated only if it was created in the function (a literal, a
  comprehension, `list(...)`, `sorted(...)`). Mutating a parameter or attribute is refused, because
  the caller would see the change and a functional translation would not.

## What it refuses, and why it matters

A function is translated completely or not at all; a function that calls an untranslated one is
untranslated too. `spec/EXTRACTION-STATUS.md` charges every untranslated definition to the root
construct that keeps it out, so the next piece of translator work is always the one that brings
in the most code.

## Trust

The translator is not verified, so its output is checked, not believed:

* `tests/model/test_extracted.py` runs every extracted function against CPython on generated
  inputs (strings seeded with the module's own literals) and requires the same value or the same
  exception class. Outside calls are replayed: on the Python side each one is a stand-in that
  logs it and answers with a value drawn from the declared return type (or raises an exception
  the surrounding `except` would catch); Lean gets the same answers and must make the same calls,
  in the same order, with the same arguments. Heap objects reachable from the arguments and the
  result are compared after the call, both sides renumbered in walk order, so identity and
  aliasing count too.
* `--check` fails when `src/` changes without the Lean being regenerated; each function's source
  hash is in `manifest.json`.

A failed cast of an `Any` (Lean checks at once; Python would carry the ill-typed value on) is
noted in the world (`castFailed`), and the tests discard such examples: they only arise from
stand-in answers the real outside world would not give.

Character classes and case mapping follow the Unicode version recorded in
`PyExtracted/Unicode.lean` (`Py.Unicode.version`). CPython 3.11, 3.12 and 3.13 ship different
versions, which disagree outside the Basic Multilingual Plane, so Python's own answers there depend
on the interpreter; the tests draw such characters only when the interpreter matches.

Known approximations of the prelude, each one caught by the differential tests when inputs reach
it: case mapping (`lower`/`upper`) is ASCII only, and `repr` follows CPython's rules for
printable ASCII and the common escapes only.

## Making the prelude fast without losing the trust chain

Proofs reason about the prelude's definitions; `py-extracted` runs them compiled; the
differential tests tie that compiled code to CPython. A faster runtime implementation must not
break that chain:

1. Prefer `@[csimp]`: the replacement comes with a proof that it equals the definition.
2. Where a proof is not worth it, `@[implemented_by]` is allowed only in the prelude (never in
   generated code), with the logical definition kept compiled under its own name and a
   Plausible test that the two agree.
3. `native_decide` stays out of tagged theorems, for the same reason.

## Relation to the hand-written model

The hand-written mirrors abstract (a tier is an inductive, not a string). An extracted function
is the code as written. The link between them is a refinement theorem: the extracted function,
given the encoding of an abstract input, returns the encoding of the mirror's output. With that
proved, a DR claim proved about the mirror holds of the Python as extracted.
