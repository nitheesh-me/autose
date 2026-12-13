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
* **Effects.** Every function returns `Py.M α = ExceptT Py.Exc Option α`. A `raise` is `throw`
  with the class name and MRO, so `except (A, B)` tests membership by name. The `Option` layer
  exists only so that `partial_fixpoint` can define recursion; terminating code never meets it.
* **Statements.** Python's imperative bodies map onto `do` notation: locals are `let mut`
  (hoisted to the top, as Python's function scope is), `for`/`while`/`break`/`continue`/`return`
  are Lean's, and `try`/`except` is `try … catch`. Expressions with effects are sequenced left to
  right; `and`/`or`/`if`-expressions short-circuit as Python does.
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
  exception class.
* `--check` fails when `src/` changes without the Lean being regenerated; each function's source
  hash is in `manifest.json`.

Known approximations of the prelude, each one caught by the differential tests when inputs reach
it: case mapping (`lower`/`upper`) is ASCII only, and `repr` follows CPython's rules for
printable ASCII and the common escapes only.

## Relation to the hand-written model

The hand-written mirrors abstract (a tier is an inductive, not a string). An extracted function
is the code as written. The link between them is a refinement theorem: the extracted function,
given the encoding of an abstract input, returns the encoding of the mirror's output. With that
proved, a DR claim proved about the mirror holds of the Python as extracted.
