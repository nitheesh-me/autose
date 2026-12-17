"""``Py.PyObject`` instances for the translated ``src/`` classes (see spec/PyExtracted/Object.lean).

Each record and enum gets one instance: the dunders the class defines itself (when they were
translated), and otherwise what Python provides for it:

* a dataclass: the generated ``__repr__`` (``C(f=…, …)`` with the qualified name) and ``__eq__``
  (field by field, as tuples compare);
* a NamedTuple: ``__repr__`` as above with the class name, ``__eq__`` field by field, ``__len__``;
* an enum: ``__repr__`` ``<E.M: value>``, ``__str__`` ``E.M`` (the value for ``StrEnum`` and
  ``IntEnum``), identity ``__eq__``.

A class gets no instance when that would be a guess: a dataclass decorator or ``field()`` that
changes ``repr``/``eq``/``order``/``compare``, a dunder it defines that did not translate (or that
it inherits from another class), a field whose type has no instance, or an exception class.
``tests/model/test_extracted.py`` checks every instance against CPython.
"""

from __future__ import annotations

import os
from typing import Any

from mypy import nodes as N

from .lean import FnResult, LTy, Translator, TypeResult, ident, lean_name, lean_str

DUNDERS = ("__repr__", "__str__", "__eq__", "__len__", "__bool__")
#: The suffix naming a class's instance in the emitter's dependency graph.
INSTANCE = ".__pyobject__"


def _own_dunder(info: N.TypeInfo, name: str) -> N.FuncDef | None:
    sym = info.names.get(name)
    node = sym.node if sym else None
    if isinstance(node, N.Decorator):
        node = node.func
    return node if isinstance(node, N.FuncDef) and not node.is_trivial_body else None


def _inherited_dunder(tr: Translator, info: N.TypeInfo, name: str) -> bool:
    """A ``src/`` base class (not the class itself) defines the dunder."""
    return any(b.fullname in tr.classes and _own_dunder(b, name) is not None for b in info.mro[1:])


def _changes_generated_methods(info: N.TypeInfo) -> bool:
    """The dataclass decorator or a ``field()`` sets ``repr``/``eq``/``order``/``compare``."""
    for dec in getattr(info.defn, "decorators", []):
        if isinstance(dec, N.CallExpr) and any(n in ("repr", "eq", "order") for n in dec.arg_names if n):
            return True
    for st in info.defn.defs.body:
        if isinstance(st, N.AssignmentStmt) and isinstance(st.rvalue, N.CallExpr) and \
                any(n in ("repr", "compare") for n in st.rvalue.arg_names if n) and \
                _field_flag(st, "repr") is None and _field_flag(st, "compare") is None:
            return True
    return False


def _field_flag(st: N.AssignmentStmt, flag: str) -> bool | None:
    """`x: T = field(..., repr=False)`: the literal value `field()` is given for `flag` (`repr`,
    `compare`); None when it is given something else (so the option is refused)."""
    call = st.rvalue
    assert isinstance(call, N.CallExpr)
    for n, a in zip(call.arg_names, call.args, strict=True):
        if n == flag:
            if isinstance(a, N.NameExpr) and a.fullname in ("builtins.True", "builtins.False"):
                return a.fullname == "builtins.True"
            return None
    return True


def _field_options(info: N.TypeInfo, flag: str) -> dict[str, bool]:
    """Each dataclass field's `field(flag=…)` option (`repr`, `compare`); True by default."""
    out: dict[str, bool] = {}
    for st in info.defn.defs.body:
        if isinstance(st, N.AssignmentStmt) and isinstance(st.rvalue, N.CallExpr) and \
                isinstance(st.rvalue.callee, N.NameExpr) and st.rvalue.callee.fullname == "dataclasses.field":
            v = _field_flag(st, flag)
            for lv in st.lvalues:
                if isinstance(lv, N.NameExpr):
                    out[lv.name] = v is not False
    return out


def has_instance(t: LTy, ok: set[str]) -> bool:
    k = t.kind
    if k in ("str", "int", "bool", "float", "bytes", "unit", "any", "ext", "ref"):
        return True
    if k == "opt":
        return has_instance(t.args[0], ok)
    if k == "list":
        return t.name != "set" and has_instance(t.args[0], ok)
    if k == "tuple":
        return len(t.args) == 2 and all(has_instance(a, ok) for a in t.args)
    if k == "dict":
        return all(has_instance(a, ok) for a in t.args)
    if k == "user":
        return t.pyname in ok
    return False


def build_instances(tr: Translator, items: dict[str, FnResult],
                    types: dict[str, TypeResult]) -> dict[str, tuple[str, set[str]]]:
    """Class full name -> (the instance's Lean, the declarations it needs)."""
    candidates = {full: t for full, t in types.items()
                  if t.ok and t.kind in ("record", "enum") and full in tr.classes}
    ok: set[str] = set(candidates)
    reasons: dict[str, str] = {}
    # Drop classes that cannot have a faithful instance; a field of a dropped class's type drops
    # its holder too, so iterate to a fixpoint.
    while True:
        drop = set()
        for full in ok:
            why = _refusal(tr, full, candidates[full], items, ok)
            if why:
                drop.add(full)
                reasons[full] = why
        if not drop:
            break
        ok -= drop
    if os.environ.get("PYEXTRACT_INSTANCE_REASONS"):
        for k in sorted(reasons):
            print("instance refused:", k, "|", reasons[k])
    out = {}
    for full in sorted(ok):
        out[full] = _instance(tr, full, candidates[full], items)
    return out


def _refusal(tr: Translator, full: str, t: TypeResult, items: dict[str, FnResult], ok: set[str]) -> str:
    info = tr.classes[full]
    for d in DUNDERS:
        f = _own_dunder(info, d)
        if f is not None and not (f.fullname in items and items[f.fullname].ok):
            return f"{d} not translated"
        if f is None and _inherited_dunder(tr, info, d):
            return f"{d} inherited"
    if t.kind == "record":
        if "dataclass" in info.metadata and _changes_generated_methods(info):
            return "dataclass options"
        for k, ft in t.fields:
            if not has_instance(ft, ok):
                return f"field {k}"
    return ""


def _method(info: N.TypeInfo, d: str) -> str | None:
    f = _own_dunder(info, d)
    return lean_name(f.fullname) if f is not None else None


def _instance(tr: Translator, full: str, t: TypeResult, items: dict[str, FnResult]) -> tuple[str, set[str]]:
    info = tr.classes[full]
    ln = lean_name(full)
    deps: set[str] = {full}
    mro = [b.name for b in info.mro]
    lines = [f"instance : Py.PyObject {ln} where",
             f"  typeName := {lean_str(info.name)}",
             "  mro := [" + ", ".join(lean_str(m) for m in mro) + "]"]
    own = {d: _method(info, d) for d in DUNDERS}
    for d, m in own.items():
        if m is not None:
            deps.add(f"{full}.{d}")
    if t.kind == "enum":
        members = t.enum_members
        name_arms = " ".join(f"| .{ident(k)} => {lean_str(k)}" for k, _ in members)
        val_repr = " ".join(
            f"| .{ident(k)} => {lean_str(repr(v))}" for k, v in members)
        val_str = " ".join(f"| .{ident(k)} => {lean_str(str(v))}" for k, v in members)
        lines.append(f"  __repr__ x := {own['__repr__']} x" if own["__repr__"] else
                     f"  __repr__ x := pure (\"<{info.name}.\" ++ (match x with {name_arms}) ++ \": \" ++ "
                     f"(match x with {val_repr}) ++ \">\")")
        mro_full = {b.fullname for b in info.mro}
        if own["__str__"]:
            lines.append(f"  __str__ x := {own['__str__']} x")
        elif mro_full & {"enum.StrEnum", "enum.IntEnum", "enum.IntFlag"}:
            lines.append(f"  __str__ x := pure (match x with {val_str})")
        else:
            lines.append(f"  __str__ x := pure (\"{info.name}.\" ++ (match x with {name_arms}))")
        lines.append("  __eq__ a b := pure (a == b)")
    else:
        fields = t.fields
        named_tuple = info.tuple_type is not None
        shown = info.name if named_tuple else full[len(t.module) + 1:]
        # (a dataclass field given `repr=False` / `compare=False` is left out of that method)
        shown_fields = [(k, ft) for k, ft in fields if _field_options(info, "repr").get(k, True)]
        compared = [(k, ft) for k, ft in fields if _field_options(info, "compare").get(k, True)]
        if own["__repr__"]:
            lines.append(f"  __repr__ x := {own['__repr__']} x")
        else:
            parts = " ++ \", \" ++ ".join(
                f"{lean_str(k + '=')} ++ (← Py.tupleRepr x.{ident(k)})" if t.kind == "list" and t.name == "tuple"
                else f"{lean_str(k + '=')} ++ (← Py.__repr__ x.{ident(k)})" for k, t in shown_fields) or '""'
            lines.append(f"  __repr__ x := do return {lean_str(shown + '(')} ++ {parts} ++ \")\"")
        if own["__str__"]:
            lines.append(f"  __str__ x := {own['__str__']} x")
        if own["__eq__"]:
            lines.append(f"  __eq__ a b := {own['__eq__']} a (Py.toValue b)")
        elif compared:
            lines.append("  __eq__ a b := do")
            for k, _ in compared:
                lines.append(f"    if !(← Py.__eq__ a.{ident(k)} b.{ident(k)}) then return false")
            lines.append("    return true")
        else:
            lines.append("  __eq__ _ _ := pure true")
        if own["__len__"]:
            lines.append(f"  __len__ := some {own['__len__']}")
        elif named_tuple:
            lines.append(f"  __len__ := some fun _ => pure {len(fields)}")
    if own["__bool__"]:
        lines.append(f"  __bool__ x := {own['__bool__']} x")
    for _, ft in getattr(t, "fields", []) or []:
        deps |= _user_names(ft)
        deps |= {u + INSTANCE for u in _user_names(ft) if u != full}
    return "\n".join(lines) + "\n", deps


def _user_names(t: LTy) -> set[str]:
    out = {t.pyname} if t.kind == "user" and t.pyname else set()
    for a in t.args:
        out |= _user_names(a)
    return out


def manifest_entry(insts: dict[str, Any]) -> list[str]:
    return sorted(insts)
