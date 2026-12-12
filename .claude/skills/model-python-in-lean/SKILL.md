---
name: model-python-in-lean
description: Use when adding to or changing the Lean 4 model of AutoSE in spec/ — mirroring a Python function, stating a Decision Record claim as a theorem, proving or refuting it, adding a differential test, or updating the claim register and coverage. Also use when a src/ change breaks scripts/trace.py --check.
---

# Modelling AutoSE's Python in Lean 4

The model lives in `spec/` (Lean 4.34, Batteries and Plausible only, no Mathlib). Every claim
lives in `spec/claims/DR-NNN.toml` (or `CODE.toml` for docstring contracts). `scripts/trace.py`
derives coverage from both.

## Loop for one claim

1. **Find the claim** in `spec/claims/`. If a checkable sentence is missing, add it with a
   *verbatim* `quote` (the checker whitespace-normalises), `scope = "model"`, and the Python
   names it constrains.
2. **Read the Python**, not the DR. The model follows the code as written; the theorem states
   what the DR says.
3. **Mirror the code** as a pure Lean function in the matching module (`Tier`, `Verdict`,
   `Staged`, `Allowance`, `Tools`, `Context`, `Outcome`, `Retry`, or a new one imported from
   `AutoSEModel.lean`). Tag it `@[py_mirror "logic.module.func"]` with the exact qualified name.
   - Abstract text to the level the code's regexes decide on: words, abstract values.
   - Make effects explicit as oracle inputs: clock, cancel flag, model output.
   - Use fuel or structural recursion so `decide +kernel` can evaluate witnesses. Avoid
     `String.splitOn`; use `toList` and character functions instead.
4. **State the claim** as a theorem.
   - If it holds, prove it and tag it `@[dr_claim "DR-NNN.cK"]`.
   - If it fails, prove the *negation on a concrete witness* with `decide +kernel` and tag it
     `@[dr_refutes "DR-NNN.cK" <issue>]`.
   - Never `sorry`, `native_decide` or new axioms in a tagged theorem.
5. **Check the witness in Python** before believing it. The model can be wrong, and it has
   been wrong, about case sensitivity.
6. **Add a differential test** in `tests/model/test_differential.py`. Add an `autose-model`
   case in `spec/Main.lean`, then a Hypothesis test decorated `@mirrors("logic....")`.
7. **Add a strict-xfail repro** for each refutation, in the area's
   `tests/model/test_findings_<area>.py` (`tests/model/test_findings.py` only holds the first
   clusters' repros; add none there). Then file it, and add the issue number to the file's
   `REPORTS` table as the `file-verified-issue` skill's "After filing" step says. A security
   finding is the exception: its repro and witness go only on the advisory fork's
   `security-overlay` branch, never on `verified-se` (see `file-verified-issue`). That is why
   `test_findings_approval.py` (the approval area) has no `REPORTS` table and no repros.
8. Regenerate and check:

```sh
cd spec && lake build && cd ..
uv run --with hypothesis --with pytest python -m pytest tests/model -q
python scripts/trace.py && python scripts/trace.py --check
```

## Measuring the correspondence

`python scripts/trace.py --check` stays fast: it never runs coverage. The full report is a
separate mode, run after a batch of mirrors or differential tests lands:

```sh
cd spec && lake build && cd ..
uv run --with hypothesis --with pytest --with coverage python scripts/trace.py --correspondence
```

It runs only `tests/model/test_differential*.py` under coverage.py (`--branch`, one dynamic
context per test) and writes `spec/CORRESPONDENCE.md` and `spec/correspondence.json`: per DR,
each claim's status and theorem permalinks; per mirrored module, each function's mirrors, its
`@mirrors` tests, lines and branches hit, `raise`/`except` paths taken, and missed branches by
line; per mirrored class, its state against the Lean structure. Permalinks name the commit at
`HEAD`, so commit the code first, then regenerate and commit the report. Run it through the
`heavy` wrapper. `python scripts/correspondence.py --coverage-data FILE --trace-json FILE`
reuses a saved `.coverage` file and `lake exe trace` output.

To use the report: a missed branch `L120->L131` in a mirrored function is a Hypothesis case
to add, or a path the mirror does not model. An attribute under "Abstracted away" is state
the model does not see.

**State correspondence.** The report infers which Lean structure models a Python class from
the names: a structure named like the class (`Journal`, or `SJournal` for `Journal`), or one
that backticks the class name in its docstring, or one that shares two field names with it
in a file holding the class's mirrors. Fields match after lower-casing and removing
underscores. A parameter of a mirror `def` also counts. When the inference is wrong or
incomplete, declare the mapping in the structure's (or mirror's) docstring:

```lean
/-- The change journal.
py_state logic.common.changes.ChangeJournal: _changes=changes, _lock=-, _clock=- -/
structure Journal where
```

`attr=leanField` maps a renamed field; `attr=-` says the attribute is abstracted away on
purpose (reported as "declared"). Unlisted attributes still match by name.

## Gotchas

- `decide` stalls on `String` operations: use `decide +kernel`.
- Derive `Inhabited` for any type used with `xs[i]!`.
- An attribute token becomes a keyword globally. Never introduce syntax like `" issue "`.
- A proved claim and a refuted claim must be different claim IDs. A partial proof stays
  untagged.
- `lake exe trace` reports each tagged declaration's axioms. `propext` and `Quot.sound` are
  expected.
