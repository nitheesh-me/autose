"""Desugar full Python into the core (spec/CORE.md), at the source level.

Each rewrite is the one the Language Reference (or the PEP) gives for its construct, so the
desugared program is ordinary Python with the same behaviour: mypy types it as such, and the
project's own tests run on it in place of ``src/`` (``python -m scripts.pyextract.desugar
--check``). Temporaries are named ``_ds_<n>`` (not ``__…``, which class bodies would mangle).

Rewrites so far:

* starred items in list, tuple and set displays (Reference 6.2.5): ``[a, *b, c]`` is
  ``[a] + list(b) + [c]``, each piece evaluated left to right;
* chained assignment (7.2): ``a = b = e`` evaluates ``e`` once and assigns it to the targets from
  left to right;
* parallel assignment ``a, b = x, y`` (7.2): every value first, left to right, into a temporary,
  then the targets in order (so a swap swaps);
* unpacking with a starred target, or into a single-item tuple (7.2): the items as a list, a
  ``ValueError`` with Python's message when their number does not fit, then indexing and slicing;
* an assignment expression a condition evaluates first (PEP 572): ``if (x := e) …``,
  ``if f(x := e)``, ``elif``, and ``while (x := e) …`` without ``else``, the binding hoisted out
  ahead of the test; ``if a and (x := e) …`` without ``else`` as ``if a: if (x := e) …``;
* ``for``/``while`` with ``else`` (8.2, 8.3): a flag set when the loop runs out, the ``else`` after
  the loop (so a ``break``/``continue`` in it means the outer loop, as in Python);
* a ``for`` whose body rebinds the loop variable: the loop iterates a fresh name and binds the
  variable from it at the top of each pass;
* ``next(<generator expression>[, default])`` (6.2.8, ``next``), as the whole value of an assignment
  or ``return`` or an expression statement: a loop that stops at the first item, the default (or
  ``StopIteration``) when there is none;
* ``try``/``else`` (8.4): a flag set at the end of the ``try`` block, the ``else`` block after the
  handlers when it is set, any ``finally`` around both;
* a comprehension containing an assignment expression (PEP 572, which binds the name in the
  enclosing function), or ``tuple``/``list``/``set`` of such a generator expression: loops that
  build the result, as the comprehension's definition gives.

Simple comprehensions stay as they are: the core has them as map and filter, which is exactly their
meaning when nothing aliases the iterated list, and keeps proofs about them simple.
"""

from __future__ import annotations

import argparse
import ast
import json
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "src"
OUT = ROOT / "build" / "desugared" / "src"


class _NoTemp(Exception):
    """A rewrite asked for a temporary where one would be observable."""


class Desugar(ast.NodeTransformer):
    def __init__(self) -> None:
        self.n = 0
        self.changed = False
        self.fn_depth = 0

    def tmp(self) -> str:
        """A fresh temporary — only inside a function, where it is a local: in a class body it would
        be a class attribute, at module level a global, both observable."""
        if self.fn_depth == 0:
            raise _NoTemp
        self.n += 1
        return f"_ds_{self.n}"

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        self.fn_depth += 1
        try:
            return self.generic_visit(node)
        finally:
            self.fn_depth -= 1

    visit_AsyncFunctionDef = visit_FunctionDef  # type: ignore[assignment]

    def visit(self, node: ast.AST) -> Any:
        """A rewrite that would need a temporary outside a function leaves the statement as it is."""
        changed = self.changed
        try:
            return super().visit(node)
        except _NoTemp:
            if self.fn_depth:
                raise
            self.changed = changed
            return node

    # -------------------------------------------------- displays with starred items (6.2.5)
    def _pieces(self, elts: list[ast.expr]) -> ast.expr:
        """The items as one list: plain items in a list display, starred ones as list(it)."""
        parts: list[ast.expr] = []
        run: list[ast.expr] = []
        for el in elts:
            if isinstance(el, ast.Starred):
                if run:
                    parts.append(ast.List(run, ast.Load()))
                    run = []
                parts.append(ast.Call(ast.Name("list", ast.Load()), [el.value], []))
            else:
                run.append(el)
        if run:
            parts.append(ast.List(run, ast.Load()))
        out = parts[0]
        for p in parts[1:]:
            out = ast.BinOp(out, ast.Add(), p)
        return out

    def visit_List(self, node: ast.List) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.ctx, ast.Load) and any(isinstance(e, ast.Starred) for e in node.elts):
            self.changed = True
            return ast.copy_location(self._pieces(node.elts), node)
        return node

    def visit_Tuple(self, node: ast.Tuple) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.ctx, ast.Load) and any(isinstance(e, ast.Starred) for e in node.elts):
            self.changed = True
            return ast.copy_location(ast.Call(ast.Name("tuple", ast.Load()), [self._pieces(node.elts)], []), node)
        return node

    # -------------------------------------------------- comprehensions over generator expressions
    def _splice(self, node: ast.AST) -> ast.AST:
        """`[e for c in (f(x) for x in S if p) if q]` is one comprehension, the inner loop spliced
        in: `[e for x in S if p for c in (f(x),) if q]`. Python runs the two lazily, item by item
        (f(x1), q, f(x2), q, ...); building the inner one's items first would run f on every item
        before the first q. Spliced only when no name the inner one binds is read in the outer
        parts without the outer loop binding it again (the scopes would otherwise mix)."""
        gens: list[ast.comprehension] = node.generators  # type: ignore[attr-defined]
        for i, g in enumerate(gens):
            inner = g.iter
            if not isinstance(inner, ast.GeneratorExp) or g.is_async or \
                    any(c.is_async for c in inner.generators):
                continue
            bound_inner = {n.id for c in inner.generators for n in ast.walk(c.target) if isinstance(n, ast.Name)}
            outer_targets = {n.id for c in gens[i:] for n in ast.walk(c.target) if isinstance(n, ast.Name)}
            outer_parts: list[ast.AST] = [*g.ifs, *gens[i + 1:]]
            outer_parts += [node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt]  # type: ignore[attr-defined]
            read = {n.id for part in outer_parts for n in ast.walk(part)
                    if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
            if (bound_inner & read) - outer_targets:
                continue
            # Nor may the inner one read a name these loops bind: it reads its own scope's (the
            # function's, for the first iterable), where the spliced form would read the loop's.
            inner_parts: list[ast.AST] = [inner.elt, *(x for c in inner.generators for x in (c.iter, *c.ifs))]
            inner_read = {n.id for part in inner_parts for n in ast.walk(part)
                          if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)} - bound_inner
            if inner_read & outer_targets:
                continue
            spliced = ast.comprehension(target=g.target, iter=ast.Tuple([inner.elt], ast.Load()),
                                        ifs=g.ifs, is_async=0)
            node.generators = gens[:i] + list(inner.generators) + [spliced] + gens[i + 1:]  # type: ignore[attr-defined]
            self.changed = True
            return self._splice(node)
        return node

    def visit_ListComp(self, node: ast.ListComp) -> ast.AST:
        self.generic_visit(node)
        return ast.fix_missing_locations(ast.copy_location(self._splice(node), node))

    def visit_SetComp(self, node: ast.SetComp) -> ast.AST:
        self.generic_visit(node)
        return ast.fix_missing_locations(ast.copy_location(self._splice(node), node))

    def visit_DictComp(self, node: ast.DictComp) -> ast.AST:
        self.generic_visit(node)
        return ast.fix_missing_locations(ast.copy_location(self._splice(node), node))

    def visit_GeneratorExp(self, node: ast.GeneratorExp) -> ast.AST:
        self.generic_visit(node)
        if getattr(node, "_next_arg", False):
            return node  # `next(genexp, d)` is made a loop (_hoist_value), lazy already
        return ast.fix_missing_locations(ast.copy_location(self._splice(node), node))

    def visit_Call(self, node: ast.Call) -> ast.AST:
        if isinstance(node.func, ast.Name) and node.func.id == "next" and node.args and \
                isinstance(node.args[0], ast.GeneratorExp):
            node.args[0]._next_arg = True  # type: ignore[attr-defined]  # noqa: SLF001
        self.generic_visit(node)
        return node

    def visit_Set(self, node: ast.Set) -> ast.AST:
        self.generic_visit(node)
        if any(isinstance(e, ast.Starred) for e in node.elts):
            self.changed = True
            return ast.copy_location(ast.Call(ast.Name("set", ast.Load()), [self._pieces(node.elts)], []), node)
        return node

    # -------------------------------------------------- statements
    def _block(self, body: list[ast.stmt]) -> list[ast.stmt]:
        out: list[ast.stmt] = []
        for st in body:
            r = self.visit(st)
            if isinstance(r, list):
                out.extend(r)
            elif r is not None:
                out.append(r)
        return out

    def generic_visit(self, node: ast.AST) -> ast.AST:
        for field in ("body", "orelse", "finalbody"):
            if isinstance(getattr(node, field, None), list) and \
                    all(isinstance(x, ast.stmt) for x in getattr(node, field)):
                setattr(node, field, self._block(getattr(node, field)))
        if isinstance(node, ast.Try):
            for h in node.handlers:
                h.body = self._block(h.body)
        for field, value in ast.iter_fields(node):
            if field in ("body", "orelse", "finalbody", "handlers"):
                continue
            if isinstance(value, ast.AST):
                setattr(node, field, self.visit(value))
            elif isinstance(value, list):
                setattr(node, field, [self.visit(v) if isinstance(v, ast.AST) else v for v in value])
        return node

    def visit_Assign(self, node: ast.Assign) -> ast.AST | list[ast.stmt]:
        self.generic_visit(node)
        out: list[ast.stmt] = []
        h = self._hoist_value(node.value)
        if h is not None:
            # The value is evaluated first in the statement (before the targets), so computing it
            # ahead keeps Python's order.
            self.changed = True
            stmts, v = h
            # (desugared in turn: a `next(…)` default or a later `or` operand is hoisted again)
            out.extend(self._block([ast.copy_location(ast.fix_missing_locations(x), node) for x in stmts]))
            node.value = v
        targets = node.targets
        value = node.value
        if len(targets) > 1:
            # 7.2: evaluate once, assign to each target list from left to right. When the first
            # target is a plain name it holds the object for the rest, so no temporary is needed
            # (a temporary at module level would be a new module constant).
            self.changed = True
            if isinstance(targets[0], ast.Name):
                out.append(ast.copy_location(ast.Assign([targets[0]], value), node))
                value = ast.Name(targets[0].id, ast.Load())
                targets = targets[1:]
            else:
                t = self.tmp()
                out.append(ast.copy_location(ast.Assign([ast.Name(t, ast.Store())], value), node))
                value = ast.Name(t, ast.Load())
        for tgt in targets:
            out.extend(self._assign_one(tgt, value, node))
        return out

    def _assign_one(self, tgt: ast.expr, value: ast.expr, at: ast.stmt) -> list[ast.stmt]:
        if isinstance(tgt, (ast.Tuple, ast.List)) and isinstance(value, ast.Tuple) and \
                len(tgt.elts) == len(value.elts) and len(tgt.elts) > 1 and \
                not any(isinstance(e, ast.Starred) for e in [*tgt.elts, *value.elts]):
            # 7.2: `a, b = x, y` evaluates the whole right side first, left to right, then assigns
            # the targets in order (so `a, b = b, a` swaps): a temporary per value, then each target.
            self.changed = True
            names = [t_.id for t_ in tgt.elts if isinstance(t_, ast.Name)]
            def inert(v: ast.expr) -> bool:
                # A literal, a name, or a display of those: evaluating it does nothing else.
                if isinstance(v, (ast.Constant, ast.Name)):
                    return True
                if isinstance(v, (ast.List, ast.Tuple, ast.Set)):
                    return all(inert(x) for x in v.elts)
                if isinstance(v, ast.Dict):
                    return all(k is not None and inert(k) for k in v.keys) and all(inert(x) for x in v.values)
                return False
            reads = {n.id for v in value.elts for n in ast.walk(v) if isinstance(n, ast.Name)}
            if len(names) == len(tgt.elts) and len(set(names)) == len(names) and \
                    all(inert(v) for v in value.elts) and not (reads & set(names)):
                # Values that do nothing when evaluated and read none of the targets: each target
                # takes its own in order, no temporaries (which a class body could not have).
                return [ast.copy_location(ast.Assign([ast.Name(n, ast.Store())], v), at)
                        for n, v in zip(names, value.elts, strict=True)]
            temps = [self.tmp() for _ in value.elts]
            stmts: list[ast.stmt] = [ast.Assign([ast.Name(t, ast.Store())], v) for t, v in zip(temps, value.elts, strict=True)]
            for t_, tv in zip(tgt.elts, temps, strict=True):
                stmts += self._assign_one(t_, ast.Name(tv, ast.Load()), at)
            return [ast.copy_location(ast.fix_missing_locations(x), at) for x in stmts]
        if isinstance(tgt, (ast.Tuple, ast.List)) and (
                any(isinstance(e, ast.Starred) for e in tgt.elts) or len(tgt.elts) == 1):
            # 7.2: iterate the value; the number of items must fit the targets.
            self.changed = True
            t = self.tmp()
            items = ast.Name(t, ast.Load())
            n = len(tgt.elts)
            star = next((i for i, e in enumerate(tgt.elts) if isinstance(e, ast.Starred)), None)
            got = ast.Call(ast.Name("len", ast.Load()), [items], [])
            stmts: list[ast.stmt] = [ast.Assign([ast.Name(t, ast.Store())],
                                                ast.Call(ast.Name("list", ast.Load()), [value], []))]
            if star is None:
                stmts += [
                    ast.If(ast.Compare(got, [ast.Lt()], [ast.Constant(n)]), [ast.Raise(ast.Call(
                        ast.Name("ValueError", ast.Load()),
                        [ast.JoinedStr([ast.Constant(f"not enough values to unpack (expected {n}, got "),
                                        ast.FormattedValue(got, -1, None), ast.Constant(")")])], []), None)], []),
                    ast.If(ast.Compare(got, [ast.Gt()], [ast.Constant(n)]), [ast.Raise(ast.Call(
                        ast.Name("ValueError", ast.Load()),
                        [ast.Constant(f"too many values to unpack (expected {n})")], []), None)], []),
                ]
                for i, e in enumerate(tgt.elts):
                    stmts += self._assign_one(e, ast.Subscript(items, ast.Constant(i), ast.Load()), at)
            else:
                before, after = star, n - star - 1
                stmts.append(ast.If(ast.Compare(got, [ast.Lt()], [ast.Constant(n - 1)]), [ast.Raise(ast.Call(
                    ast.Name("ValueError", ast.Load()),
                    [ast.JoinedStr([ast.Constant(f"not enough values to unpack (expected at least {n - 1}, got "),
                                    ast.FormattedValue(got, -1, None), ast.Constant(")")])], []), None)], []))
                for i in range(before):
                    stmts += self._assign_one(tgt.elts[i], ast.Subscript(items, ast.Constant(i), ast.Load()), at)
                stop = ast.BinOp(got, ast.Sub(), ast.Constant(after))
                rest = ast.Subscript(items, ast.Slice(ast.Constant(before), stop, None), ast.Load())
                stmts += self._assign_one(tgt.elts[star].value, rest, at)
                for k in range(after):
                    idx = ast.BinOp(got, ast.Sub(), ast.Constant(after - k))
                    stmts += self._assign_one(tgt.elts[star + 1 + k], ast.Subscript(items, idx, ast.Load()), at)
            return [ast.copy_location(s, at) for s in stmts]
        return [ast.copy_location(ast.Assign([tgt], value), at)]

    # -------------------------------------------------- loops (8.2, 8.3)
    @staticmethod
    def _names_assigned(body: list[ast.stmt]) -> set[str]:
        out: set[str] = set()
        for st in body:
            for n in ast.walk(st):
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                    out.add(n.id)
        return out

    def _with_else(self, loop: ast.stmt, orelse: list[ast.stmt]) -> list[ast.stmt]:
        """`loop` (whose `else` was taken off) followed by `orelse` when it ran out without a break:
        a flag cleared by every break of this loop (not of inner loops)."""
        flag = self.tmp()

        def mark(body: list[ast.stmt]) -> list[ast.stmt]:
            out: list[ast.stmt] = []
            for st in body:
                if isinstance(st, ast.Break):
                    out += [ast.Assign([ast.Name(flag, ast.Store())], ast.Constant(False)), st]
                    continue
                if not isinstance(st, (ast.For, ast.While, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    for field in ("body", "orelse", "finalbody"):
                        if isinstance(getattr(st, field, None), list):
                            setattr(st, field, mark(getattr(st, field)))
                    if isinstance(st, ast.Try):
                        for h in st.handlers:
                            h.body = mark(h.body)
                out.append(st)
            return out

        loop.body = mark(loop.body)
        return [ast.Assign([ast.Name(flag, ast.Store())], ast.Constant(True)), loop,
                ast.If(ast.Name(flag, ast.Load()), orelse, [])]

    def visit_For(self, node: ast.For) -> ast.AST | list[ast.stmt]:
        self.generic_visit(node)
        if isinstance(node, ast.AsyncFor):
            return node
        if isinstance(node.iter, ast.GeneratorExp) and len(node.iter.generators) == 1 and \
                not node.iter.generators[0].is_async and not node.orelse:
            # `for x in (E for y in S if C): body`: the generator's iterable is taken at once, then
            # each step runs C and E just before the body sees x (6.2.8), so the loops fuse:
            # `for y' in S: if C: x = E; body`, y' a fresh name (the generator's own variable).
            # `break`/`continue` in the body mean the same; closing the generator runs nothing.
            self.changed = True
            g = node.iter
            ren = self._local_names(g.generators)
            gen = g.generators[0]
            inner: list[ast.stmt] = [ast.Assign([node.target], ren.visit(g.elt)), *node.body]
            for cond in reversed(gen.ifs):
                inner = [ast.If(ren.visit(cond), inner, [])]
            fused = ast.For(ren.visit(gen.target), gen.iter, inner, [])
            return ast.copy_location(ast.fix_missing_locations(fused), node)
        # The body rebinds the loop variable: iterate a fresh name, bind the variable from it.
        if isinstance(node.target, ast.Name) and node.target.id in self._names_assigned(node.body):
            self.changed = True
            fresh = self.tmp()
            bind = ast.Assign([ast.Name(node.target.id, ast.Store())], ast.Name(fresh, ast.Load()))
            node.target = ast.Name(fresh, ast.Store())
            node.body = [bind, *node.body]
        if node.orelse:
            self.changed = True
            orelse, node.orelse = node.orelse, []
            return [ast.copy_location(ast.fix_missing_locations(x), node) for x in self._with_else(node, orelse)]
        return node

    # -------------------------------------------------- next(generator), comprehensions with walrus
    @staticmethod
    def _gen_loops(gens: list[ast.comprehension], inner: list[ast.stmt]) -> list[ast.stmt]:
        """The nested loops and conditions of a comprehension around `inner` (6.2.4)."""
        body = inner
        for g in reversed(gens):
            for cond in reversed(g.ifs):
                body = [ast.If(cond, body, [])]
            body = [ast.For(g.target, g.iter, body, [])]
        return body

    def _local_names(self, gens: list[ast.comprehension]) -> ast.NodeTransformer:
        """A renamer giving a comprehension's (or generator's) own variables fresh names: they are
        local to it (6.2.4) and must not touch the enclosing function's."""
        ren: dict[str, str] = {}
        for g in gens:
            for n in ast.walk(g.target):
                if isinstance(n, ast.Name):
                    ren.setdefault(n.id, self.tmp())

        class Ren(ast.NodeTransformer):
            def visit_Name(self, n: ast.Name) -> ast.Name:
                return ast.copy_location(ast.Name(ren.get(n.id, n.id), n.ctx), n)

        return Ren()

    @staticmethod
    def _hoistable(value: ast.expr) -> bool:
        """`value` is one `_hoist_value` computes as statements."""
        if isinstance(value, ast.Call) and isinstance(value.func, ast.Name) and value.func.id == "next" and \
                value.args and isinstance(value.args[0], ast.GeneratorExp):
            return True
        return isinstance(value, (ast.ListComp, ast.SetComp, ast.DictComp, ast.Call)) and \
            any(isinstance(n, ast.NamedExpr) for n in ast.walk(value))

    def _hoist_value(self, value: ast.expr) -> tuple[list[ast.stmt], ast.expr] | None:
        """`next(genexp[, default])`, or a comprehension holding a walrus, as statements computing
        it into a temporary, and the temporary."""
        if isinstance(value, ast.Call) and isinstance(value.func, ast.Name) and \
                not (isinstance(value.func, ast.Name) and value.func.id in ("next", "tuple", "list", "set")) and \
                not any(isinstance(a, ast.Starred) for a in value.args) and \
                all(k.arg is not None for k in value.keywords):
            vals = [*value.args, *(k.value for k in value.keywords)]
            last = max((i for i, v in enumerate(vals) if self._hoistable(v) or (
                isinstance(v, ast.BinOp) and (self._hoistable(v.left) or self._hoistable(v.right)))), default=None)
            if last is not None:
                # `f(a, k=[… := …])`: the arguments up to that one into temporaries, in the order
                # written (each evaluated as Python would, before the next), then the call.
                temps = [self.tmp() for _ in range(last + 1)]
                stmts = [ast.Assign([ast.Name(t, ast.Store())], v) for t, v in zip(temps, vals, strict=False)]
                names = [ast.Name(t, ast.Load()) for t in temps]
                na = len(value.args)
                args = [names[i] if i <= last else a for i, a in enumerate(value.args)]
                kws = [ast.keyword(k.arg, names[na + j] if na + j <= last else k.value)
                       for j, k in enumerate(value.keywords)]
                return stmts, ast.Call(value.func, args, kws)
        if isinstance(value, ast.BoolOp) and any(self._hoistable(v) for v in value.values[1:]):
            # `a or next(…)`: the operands in turn into a temporary, each only while the result is
            # still undecided (6.11), so the later ones become statements of their own.
            t = self.tmp()

            def test() -> ast.expr:
                name = ast.Name(t, ast.Load())
                return name if isinstance(value.op, ast.And) else ast.UnaryOp(ast.Not(), name)

            def chain(rest: list[ast.expr]) -> list[ast.stmt]:
                out: list[ast.stmt] = [ast.Assign([ast.Name(t, ast.Store())], rest[0])]
                if rest[1:]:
                    out.append(ast.If(test(), chain(rest[1:]), []))
                return out

            vs = list(value.values)
            return [ast.Assign([ast.Name(t, ast.Store())], vs[0]), ast.If(test(), chain(vs[1:]), [])], \
                ast.Name(t, ast.Load())
        if isinstance(value, ast.Call) and isinstance(value.func, ast.Name) and value.func.id == "next" and \
                value.args and isinstance(value.args[0], ast.GeneratorExp) and len(value.args) <= 2 and \
                not value.keywords:
            g: ast.GeneratorExp = value.args[0]
            ren = self._local_names(g.generators)
            t = self.tmp()
            if len(value.args) == 2:
                if len(g.generators) > 1:
                    return None  # a break leaves only the innermost loop
                first: list[ast.stmt] = []
                dflt = value.args[1]
                pure_call = isinstance(dflt, ast.Call) and isinstance(dflt.func, ast.Name) and \
                    dflt.func.id in ("len", "str", "int", "bool", "tuple", "list") and not dflt.keywords and \
                    all(isinstance(a, (ast.Constant, ast.Name)) for a in dflt.args)
                if not isinstance(dflt, (ast.Constant, ast.Name)) and not pure_call:
                    # Python evaluates the generator's iterable (making the generator), then the
                    # default, then runs the generator: the iterable and the default into
                    # temporaries in that order.
                    seq, d = self.tmp(), self.tmp()
                    first = [ast.Assign([ast.Name(seq, ast.Store())], g.generators[0].iter),
                             ast.Assign([ast.Name(d, ast.Store())], dflt)]
                    g.generators[0].iter = ast.Name(seq, ast.Load())
                    dflt = ast.Name(d, ast.Load())
                inner: list[ast.stmt] = [ast.Assign([ast.Name(t, ast.Store())], g.elt), ast.Break()]
                loops = [ren.visit(x) for x in self._gen_loops(g.generators, inner)]
                return [*first, ast.Assign([ast.Name(t, ast.Store())], dflt), *loops], ast.Name(t, ast.Load())
            if len(g.generators) > 1:
                return None
            found = self.tmp()
            inner = [ast.Assign([ast.Name(t, ast.Store())], g.elt),
                     ast.Assign([ast.Name(found, ast.Store())], ast.Constant(True)), ast.Break()]
            stmts = [ast.Assign([ast.Name(found, ast.Store())], ast.Constant(False)),
                     *[ren.visit(x) for x in self._gen_loops(g.generators, inner)],
                     ast.If(ast.UnaryOp(ast.Not(), ast.Name(found, ast.Load())),
                            [ast.Raise(ast.Name("StopIteration", ast.Load()), None)], [])]
            return stmts, ast.Name(t, ast.Load())
        if isinstance(value, ast.Call) and isinstance(value.func, ast.Name) and \
                value.func.id in ("tuple", "list", "set") and len(value.args) == 1 and not value.keywords and \
                isinstance(value.args[0], ast.GeneratorExp) and \
                any(isinstance(n, ast.NamedExpr) for n in ast.walk(value.args[0])):
            # `tuple(genexp)` consumes the generator at once, in order: the list comprehension's
            # loops, then the list converted (6.2.8; the builtin itself stays, so a shadowed
            # `tuple` is still called).
            g = value.args[0]
            h = self._hoist_value(ast.ListComp(g.elt, g.generators))
            if h is None:
                return None
            stmts, v = h
            return stmts, ast.Call(value.func, [v], [])
        if isinstance(value, (ast.ListComp, ast.SetComp, ast.DictComp)) and \
                any(isinstance(n, ast.NamedExpr) for n in ast.walk(value)):
            t = self.tmp()
            if isinstance(value, ast.ListComp):
                init: ast.expr = ast.List([], ast.Load())
                add: ast.stmt = ast.Expr(ast.Call(ast.Attribute(ast.Name(t, ast.Load()), "append", ast.Load()),
                                                  [value.elt], []))
            elif isinstance(value, ast.SetComp):
                init = ast.Call(ast.Name("set", ast.Load()), [], [])
                add = ast.Expr(ast.Call(ast.Attribute(ast.Name(t, ast.Load()), "add", ast.Load()), [value.elt], []))
            else:
                init = ast.Dict([], [])
                add = ast.Assign([ast.Subscript(ast.Name(t, ast.Load()), value.key, ast.Store())], value.value)
            # The comprehension's own variables become fresh names: they do not leak (6.2.4),
            # while a walrus target binds in the enclosing function, as PEP 572 says.
            ren = self._local_names(value.generators)
            loops = self._gen_loops(value.generators, [add])
            loops = [ren.visit(x) for x in loops]
            # The conditions holding the walrus are now `if` statements: desugared as such.
            loops = self._block([ast.fix_missing_locations(ast.copy_location(x, value)) for x in loops])
            return [ast.Assign([ast.Name(t, ast.Store())], init), *loops], ast.Name(t, ast.Load())
        return None

    def visit_Expr(self, node: ast.Expr) -> ast.AST | list[ast.stmt]:
        self.generic_visit(node)
        if isinstance(node.value, ast.Yield) and node.value.value is not None:
            # `yield next(…)`: the value computed first (as Python does, before the yield).
            h = self._hoist_value(node.value.value)
            if h is not None:
                self.changed = True
                stmts, v = h
                node.value.value = v
                return [*self._block([ast.copy_location(ast.fix_missing_locations(x), node) for x in stmts]),
                        node]
        return node

    def visit_Return(self, node: ast.Return) -> ast.AST | list[ast.stmt]:
        self.generic_visit(node)
        if node.value is not None:
            h = self._hoist_value(node.value)
            if h is not None:
                self.changed = True
                stmts, v = h
                node.value = v
                return [*self._block([ast.copy_location(ast.fix_missing_locations(x), node) for x in stmts]),
                        node]
        return node

    # -------------------------------------------------- try/else (8.4)
    def visit_Try(self, node: ast.Try) -> ast.AST | list[ast.stmt]:
        """`try: A except…: H else: E [finally: F]`: E runs only when A finished with no exception
        and no return, break or continue (Reference 8.4), and E's exceptions are not H's: a flag set
        at the end of A, E after the handlers, the finally (if any) around both."""
        self.generic_visit(node)
        if not node.orelse:
            return node
        self.changed = True
        ok = self.tmp()
        inner = ast.Try(node.body + [ast.Assign([ast.Name(ok, ast.Store())], ast.Constant(True))],
                        node.handlers, [], [])
        stmts: list[ast.stmt] = [ast.Assign([ast.Name(ok, ast.Store())], ast.Constant(False)), inner,
                                 ast.If(ast.Name(ok, ast.Load()), node.orelse, [])]
        if node.finalbody:
            stmts = [ast.Try(stmts, [], [], node.finalbody)]
        return [ast.copy_location(ast.fix_missing_locations(x), node) for x in stmts]

    # -------------------------------------------------- assignment expressions in conditions (PEP 572)
    @staticmethod
    def _first_walrus(test: ast.expr) -> tuple[ast.NamedExpr, ast.expr] | None:
        """The walrus a condition evaluates first, and the condition with it replaced by its name."""
        if isinstance(test, ast.NamedExpr):
            return test, ast.Name(test.target.id, ast.Load())
        for holder, field in ((ast.Compare, "left"), (ast.UnaryOp, "operand")):
            if isinstance(test, holder) and isinstance(getattr(test, field), ast.NamedExpr):
                w = getattr(test, field)
                setattr(test, field, ast.Name(w.target.id, ast.Load()))
                return w, test
        if isinstance(test, ast.Call) and isinstance(test.func, ast.Name) and test.args and \
                isinstance(test.args[0], ast.NamedExpr):
            # `f(x := e, …)`: the callee is a name (looked up first, no effect), then `e`.
            w = test.args[0]
            test.args[0] = ast.Name(w.target.id, ast.Load())
            return w, test
        if isinstance(test, ast.BoolOp):
            # The first operand is evaluated first: a walrus it evaluates first is the test's.
            inner = Desugar._first_walrus(test.values[0])
            if inner is not None:
                w, test.values[0] = inner
                return w, test
        return None

    def visit_If(self, node: ast.If) -> ast.AST | list[ast.stmt]:
        self.generic_visit(node)
        if not node.orelse and isinstance(node.test, ast.BoolOp) and isinstance(node.test.op, ast.And):
            vals = node.test.values
            for i in range(1, len(vals)):
                if any(isinstance(n, ast.NamedExpr) for n in ast.walk(vals[i])):
                    # `if a and (x := e) …:` with no else: the test short-circuits, so it is
                    # `if a: if (x := e) …:`, the inner test then desugared as above.
                    self.changed = True
                    head = vals[:i]
                    rest = vals[i:]
                    outer_test = head[0] if len(head) == 1 else ast.BoolOp(ast.And(), head)
                    inner_test = rest[0] if len(rest) == 1 else ast.BoolOp(ast.And(), rest)
                    inner = ast.copy_location(ast.If(inner_test, node.body, []), node)
                    outer = ast.copy_location(ast.If(outer_test, self._block([inner]), []), node)
                    return ast.fix_missing_locations(outer)
        found = self._first_walrus(node.test)
        if found is None:
            return node
        self.changed = True
        w, test = found
        node.test = test
        bind = ast.copy_location(ast.Assign([ast.Name(w.target.id, ast.Store())], w.value), node)
        return [bind, node]

    def visit_While(self, node: ast.While) -> ast.AST | list[ast.stmt]:
        self.generic_visit(node)
        if node.orelse:
            return node
        found = self._first_walrus(node.test)
        if found is None:
            return node
        self.changed = True
        w, test = found
        bind = ast.Assign([ast.Name(w.target.id, ast.Store())], w.value)
        stop = ast.If(ast.UnaryOp(ast.Not(), test), [ast.Break()], [])
        loop = ast.While(ast.Constant(True), [bind, stop, *node.body], [])
        return ast.copy_location(ast.fix_missing_locations(loop), node)


def desugar_source(text: str) -> tuple[str, bool]:
    """The desugared module, and whether anything changed."""
    out, did, _ = desugar_with_lines(text)
    return out, did


def desugar_with_lines(text: str) -> tuple[str, bool, dict[int, int]]:
    """The desugared module, whether anything changed, and for each line of it the line of the
    original it comes from (so every message about the desugared code points at `src/`)."""
    tree = ast.parse(text)
    d = Desugar()
    tree.body = d._block(tree.body)  # noqa: SLF001
    if not d.changed:
        return text, False, {}
    tree = ast.fix_missing_locations(tree)
    out = ast.unparse(tree) + "\n"
    lines: dict[int, int] = {}
    # unparse then parse gives back the same tree, so walking both in step pairs each new node
    # with the original node (or the rewrite's, located at the original statement) it prints.
    for old, new in zip(ast.walk(tree), ast.walk(ast.parse(out)), strict=False):
        if type(old) is not type(new):
            break
        if hasattr(new, "lineno") and hasattr(old, "lineno"):
            lines.setdefault(new.lineno, old.lineno)
    return out, True, lines


def spans(text: str) -> dict[str, tuple[int, int]]:
    """Qualified name -> (first, last) line of each def, class and module constant in the original."""
    out: dict[str, tuple[int, int]] = {}

    def walk(body: list[ast.stmt], prefix: str) -> None:
        for st in body:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                q = prefix + st.name
                first = min([st.lineno] + [d.lineno for d in st.decorator_list])
                out[q] = (first, st.end_lineno or st.lineno)
                walk(st.body, q + ".")
            elif isinstance(st, (ast.Assign, ast.AnnAssign)) and not prefix:
                for t in (st.targets if isinstance(st, ast.Assign) else [st.target]):
                    if isinstance(t, ast.Name):
                        out[t.id] = (st.lineno, st.end_lineno or st.lineno)

    walk(ast.parse(text).body, "")
    return out


def write_tree(src: Path = SRC, out: Path = OUT) -> list[Path]:
    """Mirror ``src`` into ``out``, desugared; returns the files that changed."""
    if out.exists():
        shutil.rmtree(out)
    changed = []
    linemap: dict[str, dict[int, int]] = {}
    for p in sorted(src.rglob("*")):
        if "__pycache__" in p.parts or "egg-info" in str(p):
            continue
        q = out / p.relative_to(src)
        if p.is_dir():
            q.mkdir(parents=True, exist_ok=True)
            continue
        q.parent.mkdir(parents=True, exist_ok=True)
        if p.suffix == ".py":
            text, did, lines = desugar_with_lines(p.read_text(encoding="utf-8"))
            q.write_text(text, encoding="utf-8")
            if did:
                linemap[str(p.relative_to(src))] = lines
            if did:
                changed.append(p)
        else:
            shutil.copy2(p, q)
    (out.parent / "linemap.json").write_text(json.dumps(linemap, sort_keys=True), encoding="utf-8")
    return changed


def load_linemap(out: Path = OUT) -> dict[str, dict[int, int]]:
    """Per rewritten file (relative to `src/`), desugared line -> original line."""
    path = out.parent / "linemap.json"
    if not path.exists():
        return {}
    raw = json.loads(path.read_text(encoding="utf-8"))
    return {f: {int(k): v for k, v in m.items()} for f, m in raw.items()}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true",
                    help="run the project's tests on the desugared tree in place of src/")
    args = ap.parse_args()
    changed = write_tree()
    print(f"desugar: {len(changed)} of {len(list(SRC.rglob('*.py')))} modules rewritten into {OUT.relative_to(ROOT)}")
    if args.check:
        env = {"PYTHONPATH": str(OUT)}
        import os
        r = subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-x",
                            "--ignore=tests/model", "tests"], cwd=ROOT, env={**os.environ, **env})
        return r.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
