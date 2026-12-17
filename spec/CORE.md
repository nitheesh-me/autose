# A core Python, and the desugaring into it

**Status:** design; the migration is gated step by step by the differential tests.

Full Python is large; its meaning is not. As in λπ (Politz et al., *Python: The Full Monty*,
OOPSLA 2013), the extraction will translate Python in two steps:

1. **Desugar** full Python into a small **core Python**, mechanically, construct by construct, each
   rewrite the one the Language Reference (or the PEP) gives for the construct.
2. **Translate** the core into Lean, where each core construct has its semantics stated once, over
   `Py.PyObject` (the data model), `Py.bindArgs` (calls) and the heap (objects and containers with
   identity).

Proofs then reason about the core only: a lemma about the core loop covers `for`, `while` and
comprehensions alike, and a lemma about core `try` covers `with` and `contextlib.suppress`.

## The core

| Core construct | What it means |
|---|---|
| `x = e`, `del x` | local binding (scopes resolved by the desugaring) |
| `e.a`, `e.a = v`, `del e.a` | attribute access through the class (`__getattribute__`, `__setattr__`) |
| `e[k]`, `e[k] = v`, `del e[k]` | item access through the class (`__getitem__`, `__setitem__`) |
| `f(args)` | a call, bound by `Py.bindArgs` (Language Reference §6.3.4) |
| `op(e…)` | an operator or builtin through its dunder (`__add__`, `__eq__`, `__bool__`, …) |
| `if e: … else: …` | branching on `__bool__` |
| `loop: …`, `break`, `continue` | one loop |
| `try: … except E as x: … finally: …` | one handler form |
| `raise e`, `return e` | |
| `C(args)` | allocation then `__init__` |
| `lambda`, `def` | closures (capture by reference where the desugaring proves it is needed) |

## Iteration and generators

Iteration is calls into the builtins library (`spec/PyExtracted/Builtins.lean`): `iter`, `next`
and the iterator objects (`enumerate`, `zip`, `reversed`, a list iterator that reads its list live),
with loops as `ForIn` instances whose `forIn` is a `partial_fixpoint` (`Py.iterLoop`;
`Py.foreverLoop` for `while`). `any`/`all` over a generator with effects stop at the deciding
element (`Py.anyM`, `Py.allM`).

A generator function is modelled by how `src/` consumes its generators: from start to end, in one
place (25 `with` over `@contextmanager`, 8 `yield from`, the rest `for`, `[*g()]`, comprehensions,
`list()`); nothing steps one with `next`/`send` across statements. So:

* calling a generator function builds a value and runs nothing (its body runs when it is
  iterated, as in Python);
* iterating it runs the body, each `yield v` handing `v` to the consumer (the loop body, the `with`
  body) right there, so the effects of the two interleave as in Python; `yield from g` is iterating
  `g` and yielding each item;
* where the consumer's exceptions go follows CPython by consumer:
  * `with` over a `@contextmanager` generator: an exception in the `with` body is thrown into the
    generator at its `yield` (`gen.throw`), so its `except` clauses see it, and finishing without
    re-raising suppresses it (`contextlib`'s rule);
  * `for` (and the other consumers): leaving the loop early (`break`, `return`, an exception)
    closes the generator, which is `GeneratorExit` raised at the `yield` (`gen.close()`, at once
    under CPython's reference counting): its `finally` blocks run and `except Exception` does not
    catch it, then the consumer's own exception (if any) goes on.

A generator stepped by hand, sent values, or kept after an early exit and resumed is refused, not
approximated.

## Desugarings (each from its specification)

| Surface | Core | Source |
|---|---|---|
| `for x in xs: B else: E` | `it = iter(xs)`; `loop: try: x = next(it) except StopIteration: E; break` / `B` | Reference §8.3 |
| `while c: B else: E` | `loop: if not c: E; break` / `B` | §8.2 |
| `with m as x: B` | `mgr = m; enter = type(mgr).__enter__; exit = type(mgr).__exit__; x = enter(mgr); try: B except: if not exit(mgr, *sys.exc_info()): raise else: exit(mgr, None, None, None)` | PEP 343 |
| `contextlib.suppress(E)` | `try: B except E: pass` | contextlib |
| `[f(x) for x in xs if p(x)]` (and set, dict, generator) | a local function with a loop and `append` | §6.2.4 |
| `a += b` | `a = type(a).__iadd__(a, b)` falling back to `__add__` | §7.2.1 |
| `a < b < c` | `t = b; a < t and t < c` (each operand once) | §6.10 |
| `a and b`, `a or b` | `t = a; b if bool(t) else t` (and the dual) | §6.11 |
| `f"{x!r:>{w}}"` | `format(repr(x), format(w))` joined | §2.4.3 |
| `@d def f` | `def f…; f = d(f)` | §8.7 |
| `assert c, m` | `if __debug__ and not c: raise AssertionError(m)` | §7.3 |
| `x, *ys = e` | iterate, bind, collect | §7.2 |

## Checking the desugaring on its own

The core is a subset of Python, so desugared code still runs in CPython. Each desugaring is tested
by running the original and the desugared function on the same drawn inputs in CPython and
comparing results, raised exceptions and outside calls; this checks the desugaring with no Lean in
the loop. The Lean side then only has to get the core right, which the existing differential tests
check against CPython as before.

## Migration

1. The desugaring pass, in `scripts/pyextract`, at the source level: Python's `ast`, each construct
   rewritten into the core, unparsed, and typed by mypy as an ordinary program (so the temporaries
   it introduces get inferred types). Its own CPython differential test compares the original and
   the desugared function; definitions keep their original names and line ranges in the manifest.
2. The translator's surface cases, one construct at a time, replaced by: desugar, then translate the
   core. The differential suite and the worker's proofs over extracted code must stay green at every
   step.
3. The core in Lean as syntax categories after Python's ASDL (`py_stmt`, `py_expr`, …), the core's
   semantics as macro expansions onto the runtime; the generated Lean reads as the desugared Python.
