"""Translate mypy-typed Python into Lean ``do`` code in ``Py.M`` (Aeneas's role).

Each function either translates completely or is reported with the first reason it cannot,
so the generated Lean never silently drops a path. A function that calls one that is out of the
subset is out of it too, with the callee named as the reason.
"""

from __future__ import annotations

import ast
import hashlib
import importlib
import inspect
import re
import zlib
from collections.abc import Callable
from dataclasses import dataclass, field

from mypy import nodes as N
from mypy import types as T
from mypy.types import get_proper_type

from .frontend import Program


def _owner(f: N.FuncDef) -> N.TypeInfo | None:
    """The class a function is defined in, or ``None`` at module level."""
    info = f.info
    if info is None or isinstance(info, N.FakeInfo):
        return None
    return info


class Unsupported(Exception):
    """Outside the translated subset. ``key`` groups the reason for the ranking."""

    def __init__(self, key: str, detail: str = "", line: int | None = None) -> None:
        super().__init__(f"{key}: {detail}" if detail else key)
        self.key = key
        self.detail = detail
        self.line = line


# --------------------------------------------------------------------------- Lean types

@dataclass(frozen=True)
class LTy:
    """A Lean type as the translation sees it."""

    kind: str  # str int bool unit float opt list tuple dict user
    args: tuple[LTy, ...] = ()
    name: str = ""  # user: Lean name; also Python fullname in pyname
    pyname: str = ""

    def lean(self) -> str:
        k = self.kind
        if k == "str":
            return "String"
        if k == "int":
            return "Int"
        if k == "bool":
            return "Bool"
        if k == "unit":
            return "Unit"
        if k == "float":
            return "Float"
        if k == "bytes":
            return "Py.Bytes"
        if k in ("any", "ext", "ref", "cref", "cell", "iter"):
            return "Py.Value"
        if k == "exc":
            return "Py.Exc"
        if k == "opt":
            return f"(Option {self.args[0].lean()})"
        if k == "gen" and len(self.args) == 2:
            return f"(Py.GenR {self.args[0].lean()} {self.args[1].lean()})"
        if k == "gen":
            return f"(Py.Gen {self.args[0].lean()})"
        if k == "fn":
            # A local function (a nested def): its parameters, then its result in Py.M.
            *ps, r = self.args
            return "(" + " → ".join([p.lean() for p in ps] + [f"Py.M {r.lean()}"]) + ")"
        if k == "list":
            return f"(List {self.args[0].lean()})"
        if k == "dict":
            return f"(Py.Dict {self.args[0].lean()} {self.args[1].lean()})"
        if k == "tuple":
            if not self.args:
                return "Unit"
            if len(self.args) == 1:
                return self.args[0].lean()
            return "(" + " × ".join(a.lean() for a in self.args) + ")"
        if k == "user":
            return self.name
        raise AssertionError(k)

    def json(self) -> object:
        if self.kind == "list" and self.name == "set":
            return {"kind": "set", "args": [self.args[0].json()]}
        if self.kind == "list" and self.name == "tuple":
            # `tuple[X, ...]`: a Lean list, a tuple in Python (the tests make tuples of it)
            return {"kind": "list", "args": [self.args[0].json()], "tuple": True}
        if self.kind == "user":
            return {"kind": "user", "name": self.pyname}
        if self.kind == "ref":
            return {"kind": "ref", "name": self.pyname}
        if self.kind == "exc":
            return {"kind": "exc", "name": self.name or "builtins.BaseException"}
        if self.kind == "cref":
            # the tests pass (and compare) the container itself (or None, for an optional one)
            return {"kind": "opt", "args": [self.args[0].json()]} if self.pyname == "opt" else self.args[0].json()
        if self.kind == "iter":
            # (the tests pass lists; the Lean side holds an iterator as a value: sent as one)
            return {"kind": "list", "args": [self.args[0].json()], "as_value": True}
        if self.kind == "ext":
            out: dict = {"kind": "ext", "name": self.name}
            if self.args:
                out["ret"] = self.args[0].json()
            return out
        if self.args:
            return {"kind": self.kind, "args": [a.json() for a in self.args]}
        return {"kind": self.kind}


SRC_PACKAGES = {"logic", "tui", "gui"}
#: Builtins that reach outside the program; the rest are modelled in the prelude or refused.
EFFECTFUL_BUILTINS = {"builtins.print", "builtins.open", "builtins.input", "builtins.id", "builtins.compile",
                      "builtins.exit", "builtins.quit"}
STR, INT, BOOL, UNIT, FLOAT = LTy("str"), LTy("int"), LTy("bool"), LTy("unit"), LTy("float")
BYTES = LTy("bytes")
ANY = LTy("any")
EXC = LTy("exc")  # a caught exception: `Py.Exc`
BUILTIN_CLASSES = {"builtins.str": "str", "builtins.int": "int", "builtins.bool": "bool",
                   "builtins.float": "float", "builtins.list": "list", "builtins.dict": "dict",
                   "builtins.tuple": "tuple", "builtins.object": "object", "builtins.bytes": "bytes",
                   # The abstract classes the sources test JSON-shaped values against.
                   "typing.Mapping": "dict", "collections.abc.Mapping": "dict",
                   "typing.MutableMapping": "dict", "collections.abc.MutableMapping": "dict",
                   # (str and bytes are Sequences too: `isinstance("ab", Sequence)` is True)
                   "typing.Sequence": "list|tuple|str|bytes", "collections.abc.Sequence": "list|tuple|str|bytes"}
STR_METHODS = {"lower", "upper", "strip", "lstrip", "rstrip", "startswith", "endswith", "split",
               "join", "replace", "find", "count", "partition", "splitlines", "isdigit", "isalpha",
               "isspace", "isalnum", "isdecimal", "isnumeric", "isprintable", "isupper", "islower",
               "isascii", "rpartition", "rfind", "index", "rindex", "title"}


def _has_float(t: LTy) -> bool:
    """No ``DecidableEq`` (``Float``, ``Py.Value``) anywhere inside."""
    return t.kind in ("float", "any", "ext", "ref") or any(_has_float(a) for a in t.args)


def _dynamic(t: LTy) -> bool:
    return t.kind in ("any", "ext", "ref") or any(_dynamic(a) for a in t.args)


def ref_ty(fullname: str) -> LTy:
    """An object of a mutable ``src/`` class: a reference into the heap."""
    return LTy("ref", name="Py.Value", pyname=fullname)


def ext_ty(name: str) -> LTy:
    """An object from outside ``src/``: a handle, known by class and identity."""
    return LTy("ext", name=name)


def opt(t: LTy) -> LTy:
    return LTy("opt", (t,))


def lst(t: LTy) -> LTy:
    return LTy("list", (t,))


# --------------------------------------------------------------------------- names

#: Names the generated code uses unqualified: a Python local of one of these names is renamed, so
#: it cannot shadow them (guillemets quote a name, they do not change it).
_LEAN_RESERVED = {"pure", "some", "none", "default", "true", "false", "not", "get", "set", "modify",
                  "throw", "tryCatch", "decide", "toString", "panic", "ite", "dite", "max", "min"}


def ident(name: str) -> str:
    """Python names are quoted: Lean's token set (``matches``, ``at``, ...) is open-ended."""
    if name in _LEAN_RESERVED:
        return f"«{name}·py»"
    return f"«{name}»"


def lean_name(fullname: str) -> str:
    return "Py." + ".".join(f"«{p}»" for p in fullname.split("."))


# --------------------------------------------------------------------------- terms

@dataclass
class Tm:
    """A translated expression: Lean code, whether it is an ``M`` action, and its Lean type."""

    code: str
    mon: bool
    ty: LTy


def bind(parts: list[Tm], build_code: Callable[[list[str]], str], ty: LTy) -> Tm:
    """Evaluate ``parts`` left to right (only the monadic ones have effects) and combine."""
    if not any(p.mon for p in parts):
        return Tm(build_code([p.code for p in parts]), False, ty)
    lines, codes = [], []
    for _i, p in enumerate(parts):
        if p.mon:
            v = f"__v{_fresh()}"
            lines.append(f"let {v} ← {p.code}")
            codes.append(v)
        else:
            codes.append(p.code)
    body = "; ".join(lines + [f"pure ({build_code(codes)})"])
    return Tm(f"(do {body})", True, ty)


_counter = [0]


def _fresh() -> int:
    _counter[0] += 1
    return _counter[0]


# --------------------------------------------------------------------------- translator

#: Builtin bases whose subclasses' objects are values (refused); any other outside base is an
#: object whose own state and methods belong to it (outside calls on the heap object).
VALUE_BASES = {"builtins.str", "builtins.int", "builtins.float", "builtins.bytes", "builtins.tuple",
               "builtins.list", "builtins.dict", "builtins.set", "builtins.frozenset", "builtins.bool"}

#: Outside functions whose container result is built anew for each call (nothing else holds it).
FRESH_OUTSIDE = {"json.loads", "json.load", "yaml.safe_load", "yaml.load", "copy.deepcopy", "copy.copy",
                 "tomllib.loads", "tomllib.load"}
MUTATING_METHODS = {"append", "extend", "insert", "pop", "remove", "clear", "update", "setdefault",
                    "sort", "reverse", "add", "discard", "popitem"}


@dataclass
class FnResult:
    fullname: str
    module: str
    line: int
    end_line: int
    ok: bool
    lean: str = ""
    reason: str = ""
    reason_key: str = ""
    calls: set[str] = field(default_factory=set)
    uses_types: set[str] = field(default_factory=set)
    #: ``src/`` classes whose ``Py.PyObject`` instance the code calls through.
    uses_instances: set[str] = field(default_factory=set)
    params: list[tuple[str, LTy]] = field(default_factory=list)
    ret: LTy | None = None
    source_sha: str = ""
    partial_loop: bool = False
    #: A generator function: its Lean is a `Py.Gen`, its result in the tests the items it yields.
    generator: bool = False
    #: A generator that returns a value (`Generator[Y, None, R]`): a `Py.GenR`; the tests compare its
    #: items and that value.
    generator_returns: bool = False
    #: Module state (a module container some function changes): an input the tests draw.
    state: bool = False
    #: A Protocol's method declaration (its body `...`).
    stub: bool = False
    #: Calls a callable value (or calls a function that does): takes the function table, `[Py.Funcs]`.
    needs_funcs: bool = False
    #: Lambdas and escaping nested defs lifted to top-level definitions (emitted before this one):
    #: (Lean name, parameter types — captures first —, result type).
    lifted: list[tuple[str, list[LTy], LTy]] = field(default_factory=list)
    #: The parameters as `Py.Param`s (Lean), for binding a call through the function table
    #: (Py.callValue); None when a default cannot be written as a value. Lifted ones by name.
    param_spec: str | None = None
    lifted_specs: dict[str, tuple[str, str]] = field(default_factory=dict)
    #: Functions this one names as values (`target=worker`): the function table's entries.
    fn_values: set[str] = field(default_factory=set)
    #: Loops over a generator: a recursive group holding it is a `partial def` (its calls inside
    #: the generator's consumer are not provably monotone for `partial_fixpoint`).
    gen_loop: bool = False
    #: Generator functions whose generators this one keeps as objects (Funcs.gen's entries).
    gen_values: set[str] = field(default_factory=set)
    #: A frozen record's `__post_init__` that sets fields: returns the record it leaves (Python's
    #: returns None and has changed `self` in place).
    returns_self: bool = False
    is_method_of: str = ""
    kind: str = "function"  # function method staticmethod property const
    kwonly: list[str] = field(default_factory=list)
    #: Container parameters the function mutates (on the heap; the tests compare them after).
    inout: list[str] = field(default_factory=list)
    #: The `*args` and `**kwargs` parameters, by name, for the tests to spread.
    varargs: str = ""
    varkw: str = ""
    #: Calls out of ``src/``: name -> {"kind", "ret", "raises", "target"} (see ``FnTranslator.ext``).
    ext: dict[str, dict] = field(default_factory=dict)
    #: Outside objects held in module globals: "module.name" -> class.
    ext_globals: dict[str, str] = field(default_factory=dict)
    #: Module constants computed at import by outside calls, read from the world.
    globals_read: set[str] = field(default_factory=set)
    #: Module globals this function changes (a registry, a cache): compared after the call.
    globals_written: set[str] = field(default_factory=set)


@dataclass
class TypeResult:
    fullname: str
    module: str
    ok: bool
    lean: str = ""
    reason: str = ""
    reason_key: str = ""
    uses_types: set[str] = field(default_factory=set)
    fields: list[tuple[str, LTy]] = field(default_factory=list)
    enum_members: list[tuple[str, object]] = field(default_factory=list)
    kind: str = ""
    deq: bool = True  # derives DecidableEq (no Float anywhere inside)


class Translator:
    def __init__(self, prog: Program) -> None:
        self.prog = prog
        self.types = prog.types
        self.funcs: dict[str, N.FuncDef] = {}
        self.decorators: dict[str, list[N.Expression]] = {}  # each decorated function's, as written
        self.classes: dict[str, N.TypeInfo] = {}
        self.consts: dict[str, tuple[N.AssignmentStmt, N.Var]] = {}
        self.func_module: dict[str, str] = {}
        for mod, tree in prog.trees.items():
            self._collect(mod, tree.defs, None)
        self.type_results: dict[str, TypeResult] = {}
        self.fn_results: dict[str, FnResult] = {}
        self.uses: set[str] | None = None  # user types met while translating the current item
        #: Attribute names some function assigns on an object (`self.name = …`, `agent.x = …`):
        #: a class-level default of that name is then shadowed per object (class_fields).
        self.member_assigned = {lv.name for f in self.funcs.values() for st in _all_stmts(f.body.body)
                                if isinstance(st, N.AssignmentStmt) for lv in st.lvalues
                                if isinstance(lv, N.MemberExpr)}
        self.mutated_records = self.scan_mutations()
        self.env_consts: set[str] = set()  # constants made by outside calls at import
        #: Container fields some function holds an alias to (`x = obj.items` then changed, a loop
        #: over its items changing them): Python's sharing is observable there, so those fields
        #: are heap containers (Py.fieldRef), changed in place. Others stay plain values, which
        #: nothing can tell apart. Grown by translation; translation repeats until it is stable.
        self.shared_fields: set[tuple[str, str]] = set()
        self.shared_grew = False
        self._mutated_consts: set[str] | None = None

    # ---------------------------------------------------------------- collection
    def _collect(self, mod: str, defs: list[N.Statement], cls: N.TypeInfo | None) -> None:
        for d in defs:
            f = d.func if isinstance(d, N.Decorator) else \
                (d.impl.func if isinstance(d.impl, N.Decorator) else d.impl) if isinstance(d, N.OverloadedFuncDef) \
                else d if isinstance(d, N.FuncDef) else None
            if isinstance(d, (N.FuncDef, N.Decorator, N.OverloadedFuncDef)):
                if f is None or f.is_mypy_only or f.name.startswith("__mypy") or f.line < 0 or \
                        (cls is not None and f.line == cls.defn.line):
                    continue  # synthesised by a mypy plugin (dataclass ``__mypy-replace``)
                self.funcs[f.fullname] = f
                self.func_module[f.fullname] = mod
                if isinstance(d, N.Decorator):
                    self.decorators[f.fullname] = list(d.decorators)
            elif isinstance(d, N.ClassDef):
                self.classes[d.info.fullname] = d.info
                self.func_module[d.info.fullname] = mod
                self._collect(mod, d.defs.body, d.info)
            elif isinstance(d, N.AssignmentStmt) and cls is None:
                for lv in d.lvalues:
                    if isinstance(lv, N.NameExpr) and isinstance(lv.node, N.Var):
                        self.consts[lv.node.fullname] = (d, lv.node)
                        self.func_module[lv.node.fullname] = mod
            elif isinstance(d, N.AssignmentStmt) and cls is not None and not d.is_alias_def \
                    and not cls.is_enum:
                # (An enum's members are its constructors, not constants of the class.)
                # A class attribute (`_SKIP_TAGS = frozenset(...)`): a constant of the class. In a
                # dataclass an annotated one is a field, unless it is a ClassVar.
                record = "dataclass" in cls.metadata or cls.is_named_tuple or cls.tuple_type is not None
                for lv in d.lvalues:
                    if isinstance(lv, N.NameExpr) and isinstance(lv.node, N.Var) and d.rvalue is not None \
                            and not isinstance(d.rvalue, N.TempNode) and \
                            (not record or lv.node.is_classvar or d.type is None or not d.unanalyzed_type):
                        self.consts[lv.node.fullname] = (d, lv.node)
                        self.func_module[lv.node.fullname] = mod
            elif isinstance(d, (N.IfStmt,)) and cls is None:
                # TYPE_CHECKING blocks and platform switches: skip; their defs stay unknown.
                pass

    # ---------------------------------------------------------------- types
    def ty(self, t: T.Type | None, where: str = "") -> LTy:
        lt = self._ty(t, where)
        if self.uses is not None:
            self.uses |= _user_types(lt)
        return lt

    def _ty(self, t: T.Type | None, where: str = "") -> LTy:
        if t is None:
            raise Unsupported("untyped", where)
        p = get_proper_type(t)
        if isinstance(p, T.NoneType):
            return UNIT
        if isinstance(p, T.LiteralType):
            return self.ty(p.fallback, where)
        if isinstance(p, T.Instance) and "<subclass of " in p.type.fullname:
            # mypy's intersection of two classes (`isinstance(x, B)` on an `A`): the object as it is.
            return ANY
        if isinstance(p, T.Instance):
            fn = p.type.fullname
            if any(b.fullname == "builtins.BaseException" for b in p.type.mro) and \
                    (fn.startswith("builtins.") or fn.split(".")[0] in SRC_PACKAGES):
                # A builtin or src/ exception object: `Py.Exc`, whatever its class. An outside one
                # (`urllib.error.HTTPError`, a response too) stays an outside object, methods and all.
                return LTy("exc", name=fn)
            if p.last_known_value is not None and fn in ("builtins.str", "builtins.int", "builtins.bool"):
                pass
            if fn == "builtins.str":
                return STR
            if fn == "builtins.object":
                return ANY
            if fn == "builtins.int":
                return INT
            if fn == "builtins.bool":
                return BOOL
            if fn == "builtins.float":
                return FLOAT
            if fn == "builtins.bytes":
                return BYTES
            if fn == "builtins.range":
                return lst(INT)  # range(...) is built as its list of ints (builtin_call)
            if fn in ("typing.Container", "collections.abc.Container"):
                return ANY  # only `in` is asked of it: a dynamic value answers that for any container
            if fn in ("typing.Iterator", "collections.abc.Iterator", "typing.Generator",
                      "collections.abc.Generator"):
                # An iterator: whatever iterable value it is, a generator object iterated lazily.
                return LTy("iter", (self.ty(p.args[0], where) if p.args else UNIT,))
            if fn in ("builtins.list", "typing.Sequence", "collections.abc.Sequence",
                      "typing.Iterable", "collections.abc.Iterable", "builtins.tuple",
                      "typing.MutableSequence",
                      "collections.abc.MutableSequence", "collections.abc.Collection",
                      "typing.Collection"):
                elem = self.ty(p.args[0], where) if p.args else UNIT
                # A `tuple[T, ...]` is a list in Lean, but stays a tuple when it becomes a Value.
                return LTy("list", (elem,), name="tuple") if fn == "builtins.tuple" else lst(elem)
            if fn in ("builtins.set", "builtins.frozenset", "typing.AbstractSet",
                      "collections.abc.Set", "collections.abc.MutableSet", "_weakrefset.WeakSet",
                      "weakref.WeakSet"):
                # (a WeakSet: a set whose members the tests keep alive, so none goes away)
                return LTy("list", (self.ty(p.args[0], where),), name="set")
            if fn in ("builtins.dict", "typing.Mapping", "collections.abc.Mapping",
                      "typing.MutableMapping", "collections.abc.MutableMapping"):
                return LTy("dict", (self.ty(p.args[0], where), self.ty(p.args[1], where)))
            if fn in self.classes and self.is_strsub(self.classes[fn]):
                return ANY  # a str subclass's object: its text, tagged with its class (Py.Value)
            if fn in self.classes and self.classes[fn].is_protocol:
                # A Protocol: whatever object implements it, a src/ object on the heap or an
                # outside one; its methods dispatch on the object (FnTranslator.dispatch).
                if self.classes[fn].type_vars:
                    raise Unsupported("generic-protocol", fn)
                return ref_ty(fn)
            if fn in self.classes and self.is_heap(self.classes[fn]):
                return ref_ty(fn)
            if fn in self.classes:
                info = self.classes[fn]
                if info.is_enum or self.is_record(info) or self.is_exception(info):
                    if p.args:
                        raise Unsupported("generic-class", fn)
                    return LTy("user", name=lean_name(fn), pyname=fn)
                return LTy("user", name=lean_name(fn), pyname=fn)
            if fn.split(".")[0] in SRC_PACKAGES:
                raise Unsupported("type:" + fn, where)
            return ext_ty(fn)
        if isinstance(p, T.TupleType):
            if p.partial_fallback.type.fullname != "builtins.tuple":
                fn = p.partial_fallback.type.fullname
                if fn in self.classes:
                    return LTy("user", name=lean_name(fn), pyname=fn)
                if fn.split(".")[0] not in SRC_PACKAGES:
                    # A named tuple from outside src/ (`os.stat_result`, `urllib.parse.ParseResult`):
                    # an outside object, its fields read by outside calls.
                    return ext_ty(fn)
                raise Unsupported("type:" + fn, where)
            if len(p.items) <= 1:
                # `()` and `(x,)`: still sequences, never the bare element.
                return LTy("list", (self.ty(p.items[0], where) if p.items else UNIT,), name="tuple")
            return LTy("tuple", tuple(self.ty(i, where) for i in p.items))
        if isinstance(p, T.UnionType):
            items = [get_proper_type(i) for i in p.items]
            nones = [i for i in items if isinstance(i, T.NoneType)]
            rest = [i for i in items if not isinstance(i, T.NoneType)]

            def empty_of(i: T.ProperType) -> bool:
                """`frozenset[Never]` (an empty `frozenset()`) beside another `frozenset[...]`: the
                same kind of container, which holds the other's items (none here)."""
                return isinstance(i, T.Instance) and bool(i.args) and all(
                    isinstance(get_proper_type(a), T.UninhabitedType) for a in i.args) and any(
                    isinstance(j, T.Instance) and j.type.fullname == i.type.fullname and j is not i
                    and not all(isinstance(get_proper_type(a), T.UninhabitedType) for a in j.args) for j in rest)
            rest = [i for i in rest if not empty_of(i)]
            rtys = {self.ty(i, where) for i in rest}
            if len(rtys) == 1:
                (only,) = rtys
                if only.kind in ("any", "ext", "ref"):
                    return only  # a Value has its own None: `Optional` adds nothing
                return opt(only) if nones else only
            # A union with more than one kind of value: a dynamic value (every type here has one:
            # Py.ToValue / FromValue), narrowed by isinstance as Python's is.
            return ANY
        if isinstance(p, T.AnyType):
            return ANY
        if isinstance(p, T.CallableType):
            # The return type rides along, so the tests' stand-in knows what to answer.
            return LTy("ext", (self._ty(p.ret_type, where),), name="callable")
        if isinstance(p, T.TypedDictType):
            raise Unsupported("TypedDict", where)
        if isinstance(p, T.TypeVarType):
            # A generic function's type variable: whatever value it is bound to, as a value
            # (callers cast to and from their own types).
            return ANY
        if isinstance(p, T.UninhabitedType):
            return UNIT
        if isinstance(p, (T.Overloaded, T.TypeType, T.PartialType)):
            # An overloaded callable or a class used as a value; a variable mypy left partly typed
            # (`self.x = None` and nothing else): a dynamic value.
            return ANY
        raise Unsupported("type-kind:" + type(p).__name__, where)

    def is_heap(self, info: N.TypeInfo) -> bool:
        """Objects of this class live on the heap: a plain class (built by assigning to ``self``),
        or a record whose attributes are assigned after construction."""
        if self.is_exception(info):
            # Built by its own `__init__`: an object on the heap, carried by the raised `Exc`.
            return any(b.fullname in self.classes and "__init__" in b.names for b in info.mro)
        if info.is_enum or info.is_protocol:
            return False
        if not self.is_record(info):
            return True
        return info.fullname in self.mutated_records

    def scan_mutations(self) -> set[str]:
        """Records whose attributes something assigns outside their own construction."""
        out: set[str] = set()

        def owner(e: N.Expression) -> str | None:
            p = get_proper_type(self.types.get(e))
            return p.type.fullname if isinstance(p, T.Instance) and p.type.fullname in self.classes else None

        def walk(stmts: list[N.Statement], fn: str) -> None:
            for st_ in stmts:
                if isinstance(st_, N.AssignmentStmt):
                    for lv in st_.lvalues:
                        if isinstance(lv, N.MemberExpr):
                            c = owner(lv.expr)
                            if c and not fn.startswith(c + ".__"):
                                out.add(c)
                elif isinstance(st_, N.OperatorAssignmentStmt) and isinstance(st_.lvalue, N.MemberExpr):
                    c = owner(st_.lvalue.expr)
                    if c:
                        out.add(c)
                for blk in _sub_blocks(st_):
                    walk(blk.body, fn)

        for full, f in self.funcs.items():
            walk(f.body.body, full)
        return out

    # ---------------------------------------------------------------- in-out parameters
    @staticmethod
    def container_cls(t: T.Type | None) -> str | None:
        """`builtins.list`/`dict`/`set` for a parameter typed as one of them, else None."""
        p = get_proper_type(t) if t is not None else None
        if isinstance(p, T.UnionType):
            # `list[str] | None`: a container on the heap, or None (an optional reference).
            items = [get_proper_type(x) for x in p.items]
            rest = [x for x in items if not isinstance(x, T.NoneType)]
            if len(rest) == 1 and len(items) == 2:
                p = rest[0]
        if isinstance(p, T.Instance) and p.type.fullname in ("builtins.list", "builtins.dict", "builtins.set"):
            return p.type.fullname
        return None

    @staticmethod
    def optional_container(t: T.Type | None) -> bool:
        """`list[...] | None` and the like (see container_cls)."""
        p = get_proper_type(t) if t is not None else None
        return isinstance(p, T.UnionType) and any(isinstance(get_proper_type(x), T.NoneType) for x in p.items)

    def cref_of(self, t: T.Type, where: str) -> LTy:
        """The heap reference a mutated container parameter is: to the container, or (`pyname`
        "opt") to it or None."""
        cls = self.container_cls(t) or ""
        lt = self.ty(t, where)
        if self.optional_container(t) and lt.kind == "opt":
            return LTy("cref", (lt.args[0],), name=cls, pyname="opt")
        return LTy("cref", (lt,), name=cls)

    def inout_params(self, fullname: str) -> set[str]:
        """The container parameters a function mutates, itself or through the functions it passes
        them to: such a parameter is a container on the heap (see `Py.box`), so the caller sees the
        mutation, raise or not, as in Python."""
        if not hasattr(self, "_inout"):
            self._inout = self._compute_inout()
        return self._inout.get(fullname, set())

    def _callee(self, e: N.CallExpr) -> tuple[str, int] | None:
        """The `src/` function a call names, and how many leading parameters the call does not fill
        (a bound method's `self`)."""
        c = e.callee
        node = c.node if isinstance(c, (N.NameExpr, N.MemberExpr)) else None
        if node is None and isinstance(c, N.MemberExpr):
            # A method called on an object (`self._iterate(...)`): by the object's static class
            # (mypy leaves the node of an instance attribute empty).
            recv = get_proper_type(self.types.get(c.expr))
            if isinstance(recv, T.Instance) and recv.type.fullname in self.classes:
                sym = recv.type.get(c.name)
                node = sym.node if sym is not None else None
                f_ = node.func if isinstance(node, N.Decorator) else node
                if isinstance(f_, N.FuncDef) and self.overridden(recv.type, c.name):
                    return None  # dispatched by the object's class at run time: not one callee
        f = node.func if isinstance(node, N.Decorator) else node
        if not isinstance(f, N.FuncDef) or f.fullname not in self.funcs:
            return None
        bound = isinstance(c, N.MemberExpr) and _owner(f) is not None and not f.is_static and \
            not (isinstance(c.expr, N.NameExpr) and isinstance(c.expr.node, N.TypeInfo))
        return f.fullname, 1 if bound or f.is_class else 0

    def _compute_inout(self) -> dict[str, set[str]]:
        direct: dict[str, set[str]] = {}
        edges: list[tuple[str, str, str, str]] = []  # (f, p) is in-out if (g, q) is
        for full, f in self.funcs.items():
            if not isinstance(f.type, T.CallableType):
                continue
            cands = {a.variable.name for i, a in enumerate(f.arguments)
                     if i < len(f.type.arg_types) and a.kind in (N.ARG_POS, N.ARG_OPT, N.ARG_NAMED, N.ARG_NAMED_OPT)
                     and self.container_cls(f.type.arg_types[i])}
            if _owner(f) is not None and not f.is_static and f.arguments:
                cands.discard(f.arguments[0].variable.name)
            d: set[str] = set()

            def expr(e: N.Expression, d: set[str] = d, cands: set[str] = cands, full: str = full) -> None:
                if isinstance(e, N.CallExpr):
                    c = e.callee
                    if isinstance(c, N.MemberExpr) and isinstance(c.expr, N.NameExpr) and \
                            c.expr.name in cands and c.name in MUTATING_METHODS:
                        d.add(c.expr.name)
                    callee = self._callee(e)
                    if callee is not None:
                        g, skip = callee
                        gargs = self.funcs[g].arguments[skip:]
                        for j, (a, k, nm) in enumerate(zip(e.args, e.arg_kinds, e.arg_names, strict=False)):
                            if isinstance(a, N.NameExpr) and a.name in cands:
                                if k == N.ARG_POS and j < len(gargs):
                                    edges.append((full, a.name, g, gargs[j].variable.name))
                                elif k == N.ARG_NAMED and nm:
                                    edges.append((full, a.name, g, nm))
                for child in _children(e):
                    expr(child)

            def stmts(ss: list[N.Statement], d: set[str] = d, cands: set[str] = cands,
                      f: N.FuncDef = f) -> None:
                for st_ in ss:
                    if isinstance(st_, N.AssignmentStmt):
                        for lv in st_.lvalues:
                            if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.NameExpr) and lv.base.name in cands:
                                d.add(lv.base.name)
                            # `self.holder = holder`: the object keeps the caller's container, which
                            # the caller (or another holder) may change: the container itself is
                            # passed, and the field holds it (a shared field, Py.fieldRef).
                            if isinstance(lv, N.MemberExpr) and isinstance(lv.expr, N.NameExpr) and \
                                    isinstance(st_.rvalue, N.NameExpr) and st_.rvalue.name in cands and \
                                    f.arguments and lv.expr.name == f.arguments[0].variable.name and \
                                    _owner(f) is not None:
                                d.add(st_.rvalue.name)
                                self.shared_fields.add((_owner(f).fullname, lv.name))
                            expr(lv)
                        expr(st_.rvalue)
                    elif isinstance(st_, N.DelStmt):
                        if isinstance(st_.expr, N.IndexExpr) and isinstance(st_.expr.base, N.NameExpr) and \
                                st_.expr.base.name in cands:
                            d.add(st_.expr.base.name)
                    elif isinstance(st_, N.OperatorAssignmentStmt):
                        if isinstance(st_.lvalue, N.NameExpr) and st_.lvalue.name in cands:
                            d.add(st_.lvalue.name)
                        expr(st_.rvalue)
                    else:
                        for e in _stmt_exprs(st_):
                            expr(e)
                    for blk in _sub_blocks(st_):
                        stmts(blk.body)

            stmts(f.body.body)
            direct[full] = d
        inout = {k: set(v) for k, v in direct.items()}
        changed = True
        while changed:
            changed = False
            for f, p, g, q in edges:
                if q in inout.get(g, set()) and p not in inout.setdefault(f, set()):
                    inout[f].add(p)
                    changed = True
        return inout

    # ---------------------------------------------------------------- ownership
    def fresh_expr(self, e: N.Expression, fresh_locals: set[str] | None = None) -> bool:
        """Whether ``e`` evaluates to a container nothing else refers to: a literal, a
        comprehension, a copy, a concatenation, or the result of a function that returns only such."""
        if isinstance(e, (N.ListExpr, N.DictExpr, N.SetExpr, N.ListComprehension,
                          N.DictionaryComprehension, N.SetComprehension)):
            return True
        if isinstance(e, N.OpExpr) and e.op in ("+", "|"):
            return True
        if isinstance(e, N.OpExpr) and e.op == "or":
            # `x or {}`: one operand or the other, each fresh.
            return self.fresh_expr(e.left, fresh_locals) and self.fresh_expr(e.right, fresh_locals)
        if isinstance(e, N.ConditionalExpr):
            # `dict(x) if x else None`: each branch fresh, or no container at all.
            return all((isinstance(b, N.NameExpr) and b.fullname == "builtins.None")
                       or self.fresh_expr(b, fresh_locals) for b in (e.if_expr, e.else_expr))
        if isinstance(e, N.NameExpr) and fresh_locals is not None and e.name in fresh_locals:
            return True
        if isinstance(e, N.CallExpr):
            c = e.callee
            if isinstance(c, N.NameExpr) and c.fullname in (
                    "builtins.list", "builtins.dict", "builtins.set", "builtins.sorted", "builtins.tuple"):
                return True
            if isinstance(c, N.MemberExpr) and c.name == "copy" and not e.args:
                return True
            if isinstance(c, (N.NameExpr, N.MemberExpr)) and c.fullname in FRESH_OUTSIDE:
                return True  # a parser's or a copier's result: built for this call
            node = c.node if isinstance(c, (N.NameExpr, N.MemberExpr)) else None
            f = node.func if isinstance(node, N.Decorator) else node
            if isinstance(f, N.FuncDef) and f.fullname in self.funcs:
                return self.returns_fresh(f.fullname)
            if isinstance(c, N.MemberExpr):
                # `obj.method()`: the method the receiver's class has, and every override of it in
                # src/ (dispatch may pick any), must each return a fresh container.
                recv = get_proper_type(self.types.get(c.expr))
                if isinstance(recv, T.Instance) and recv.type.fullname in self.classes:
                    owners = [k for k in self.classes.values()
                              if (k is recv.type or recv.type in k.mro) and c.name in k.names]
                    defs = []
                    for k in owners:
                        nd = k.names[c.name].node
                        fn = nd.func if isinstance(nd, N.Decorator) else nd
                        if not isinstance(fn, N.FuncDef) or fn.fullname not in self.funcs:
                            return False
                        defs.append(fn.fullname)
                    if not owners:
                        base = next((b for b in recv.type.mro if c.name in b.names), None)
                        nd = base.names[c.name].node if base else None
                        fn = nd.func if isinstance(nd, N.Decorator) else nd
                        if not isinstance(fn, N.FuncDef) or fn.fullname not in self.funcs:
                            return False
                        defs.append(fn.fullname)
                    return bool(defs) and all(self.returns_fresh(d) for d in defs)
        return False

    def returns_fresh(self, fullname: str) -> bool:
        """Every ``return`` of the function hands back a fresh container (see ``fresh_expr``), and
        a local it returns never escapes on the way (no attribute, argument or alias holds it)."""
        memo = self.__dict__.setdefault("_fresh_memo", {})
        if fullname in memo:
            return memo[fullname]
        memo[fullname] = False  # recursion: not fresh until shown otherwise
        f = self.funcs[fullname]
        fresh_locals: set[str] = set()
        escaped: set[str] = set()
        returns: list[N.Expression | None] = []

        def uses(e: N.Expression | None, allowed: bool) -> None:
            """Mark names that escape: used anywhere but as a container being read or mutated."""
            if e is None:
                return
            if isinstance(e, N.NameExpr):
                if not allowed:
                    escaped.add(e.name)
                return
            if isinstance(e, N.IndexExpr):
                uses(e.base, True)
                uses(e.index, False)
                return
            if isinstance(e, N.MemberExpr):
                uses(e.expr, True)
                return
            if isinstance(e, N.CallExpr):
                if isinstance(e.callee, N.MemberExpr) and e.callee.name in MUTATING_METHODS | {"get", "items",
                                                                                               "keys", "values"}:
                    uses(e.callee.expr, True)
                else:
                    uses(e.callee, False)
                for a in e.args:
                    uses(a, False)
                return
            for child in _children(e):
                uses(child, False)

        def walk(stmts: list[N.Statement]) -> None:
            for st_ in stmts:
                if isinstance(st_, N.AssignmentStmt):
                    for lv in st_.lvalues:
                        if isinstance(lv, N.NameExpr):
                            if self.fresh_expr(st_.rvalue, fresh_locals):
                                fresh_locals.add(lv.name)
                            else:
                                fresh_locals.discard(lv.name)
                                escaped.add(lv.name)
                        else:
                            uses(lv, True)
                    uses(st_.rvalue, False)
                elif isinstance(st_, N.ReturnStmt):
                    returns.append(_uncast(st_.expr))
                    if st_.expr is not None and not isinstance(_uncast(st_.expr), N.NameExpr):
                        uses(st_.expr, False)
                elif isinstance(st_, N.ExpressionStmt):
                    uses(st_.expr, True)
                elif isinstance(st_, N.OperatorAssignmentStmt):
                    uses(st_.lvalue, True)
                    uses(st_.rvalue, False)
                elif isinstance(st_, (N.IfStmt, N.WhileStmt)):
                    for c in (st_.expr if isinstance(st_, N.IfStmt) else [st_.expr]):
                        uses(c, True)
                elif isinstance(st_, N.ForStmt):
                    uses(st_.expr, True)
                for blk in _sub_blocks(st_):
                    walk(blk.body)

        walk(f.body.body)

        def none(r: N.Expression | None) -> bool:  # `return None`: no container at all
            return isinstance(r, N.NameExpr) and r.fullname == "builtins.None"
        ok = any(not none(r) for r in returns) and all(
            r is not None and (none(r) or self.fresh_expr(r) or
                               (isinstance(r, N.NameExpr) and r.name in fresh_locals and r.name not in escaped))
            for r in returns)
        memo[fullname] = ok
        return ok

    @property
    def mutated_consts(self) -> set[str]:
        """Module-level names some function changes in place (item assignment, a mutating method,
        `del` of an item): module state, read from the world, not constants."""
        if self._mutated_consts is None:
            out: set[str] = set()

            def name_of(x: N.Expression) -> str | None:
                return x.fullname if isinstance(x, N.NameExpr) and x.fullname in self.consts else None

            for f in self.funcs.values():
                for st in _all_stmts(f.body.body):
                    lvs = st.lvalues if isinstance(st, N.AssignmentStmt) else \
                        [st.lvalue] if isinstance(st, N.OperatorAssignmentStmt) else \
                        [st.expr] if isinstance(st, N.DelStmt) else []
                    for lv in lvs:
                        if isinstance(lv, N.IndexExpr) and (n := name_of(lv.base)):
                            out.add(n)
                        # `global x; x = …` in a function: the module variable is state too.
                        for b in ([lv] if isinstance(lv, N.NameExpr) else
                                  [i for i in lv.items if isinstance(i, N.NameExpr)]
                                  if isinstance(lv, (N.TupleExpr, N.ListExpr)) else []):
                            if b.kind == N.GDEF and (n := name_of(b)):
                                out.add(n)
                    for e in _stmt_exprs(st):
                        for sub in _walk_expr(e):
                            if isinstance(sub, N.CallExpr) and isinstance(sub.callee, N.MemberExpr) and \
                                    sub.callee.name in MUTATING_METHODS and (n := name_of(sub.callee.expr)):
                                out.add(n)
            self._mutated_consts = out
        return self._mutated_consts

    def is_outside_exception(self, fullname: str) -> bool:
        """An exception class from outside src/ (`urllib.error.URLError`)."""
        node = self.lookup_type(fullname)
        return node is not None and any(b.fullname == "builtins.BaseException" for b in node.mro)

    def lookup_type(self, fullname: str) -> N.TypeInfo | None:
        from mypy.lookup import lookup_fully_qualified
        try:
            s_ = lookup_fully_qualified(fullname, self.prog.modules or {}, raise_on_missing=False)
        except Exception:  # noqa: BLE001
            return None
        return s_.node if s_ is not None and isinstance(s_.node, N.TypeInfo) else None

    def alias_returns(self) -> dict[str, str]:
        """Functions some caller changes the result of in place (`step = recorder.last(...)`, then
        `step["status"] = …`): "item", the container itself is returned (a reference, or None);
        "items", a list of them (`for step in kept.items(): step[…] = …`). Python's result is the
        object the function holds, so the change is its; here the function returns references."""
        if getattr(self, "_alias_returns", None) is not None:
            return self._alias_returns
        out: dict[str, str] = {}
        self._alias_returns = out  # (while computing: none yet)

        def kind_of(full: str) -> str | None:
            f = self.funcs.get(full)
            if f is None or not isinstance(f.type, T.CallableType) or f.is_generator:
                return None
            r = get_proper_type(f.type.ret_type)
            items = [get_proper_type(x) for x in r.items] if isinstance(r, T.UnionType) else [r]
            objs = [x for x in items if not isinstance(x, T.NoneType)]
            if len(objs) != 1 or not isinstance(objs[0], T.Instance):
                return None
            inst = objs[0]
            if inst.type.fullname == "builtins.dict":
                return "item"
            if inst.type.fullname == "builtins.list" and len(objs) == len(items) and inst.args and \
                    isinstance(get_proper_type(inst.args[0]), T.Instance) and \
                    get_proper_type(inst.args[0]).type.fullname == "builtins.dict":
                return "items"
            return None

        for g in self.funcs.values():
            body = g.body.body
            for st in _all_stmts(body):
                if isinstance(st, N.AssignmentStmt) and len(st.lvalues) == 1 and \
                        isinstance(st.lvalues[0], N.NameExpr) and isinstance(st.rvalue, N.CallExpr):
                    c = self._callee(st.rvalue)
                    if c is None:
                        continue
                    k = kind_of(c[0])
                    x = st.lvalues[0].name
                    if k == "item" and self.returns_fresh(c[0]):
                        continue  # a fresh container: the caller's own (no reference needed)
                    if k == "items" and not any(isinstance(y, N.MemberExpr)
                                                for r in _all_stmts(self.funcs[c[0]].body.body)
                                                if isinstance(r, N.ReturnStmt) and r.expr is not None
                                                for y in _walk_expr(r.expr)):
                        continue  # items made by the function itself, not an object's
                    if k == "item" and _changed_in_place(body, x):
                        out[c[0]] = "item"
                    if k == "items" and any(isinstance(lp, N.ForStmt) and isinstance(lp.expr, N.NameExpr) and
                                            lp.expr.name == x and isinstance(lp.index, N.NameExpr) and
                                            _changed_in_place(lp.body.body, lp.index.name)
                                            for lp in _all_stmts(body)):
                        out[c[0]] = "items"
        return out

    def ret_ty(self, full: str, ct: T.CallableType) -> LTy:
        """A function's result type: a tagged-string function's (tagged_str) is a value; one whose
        result callers change in place (alias_returns), references."""
        t = self.ty(ct.ret_type, f"{full} -> ")
        k = self.alias_returns().get(full)
        if k == "item":
            inner = t.args[0] if t.kind == "opt" else t
            return LTy("cref", (inner,), name="builtins.dict", pyname="opt" if t.kind == "opt" else "")
        if k == "items":
            return lst(LTy("cref", (t.args[0],), name="builtins.dict"))
        if full in self.tagged_str() and (t.kind == "str" or (t.kind == "opt" and t.args[0].kind == "str")):
            return ANY
        return t

    def is_strsub(self, info: N.TypeInfo) -> bool:
        """A src/ subclass of `str` that adds nothing (only a docstring): a tagged string."""
        if len(info.mro) < 2 or info.mro[1].fullname != "builtins.str":
            return False
        def empty_slots(st: N.Statement) -> bool:  # `__slots__ = ()`: no attributes of its own
            return isinstance(st, N.AssignmentStmt) and len(st.lvalues) == 1 and \
                isinstance(st.lvalues[0], N.NameExpr) and st.lvalues[0].name == "__slots__" and \
                isinstance(st.rvalue, N.TupleExpr) and not st.rvalue.items
        return all(isinstance(st, N.PassStmt) or empty_slots(st) or (isinstance(st, N.ExpressionStmt) and
                                                    isinstance(st.expr, (N.StrExpr, N.EllipsisExpr)))
                   for st in info.defn.defs.body)

    def tagged_str(self) -> set[str]:
        """Functions declared to return `str` (or `str | None`) whose result may be a tagged string
        (a str subclass's object): returning one, or what such a function or a callable value gives.
        Their result is a `Py.Value`, so the tag survives."""
        if getattr(self, "_tagged", None) is not None:
            return self._tagged
        def strish(t: T.Type | None) -> bool:
            p = get_proper_type(t) if t is not None else None
            if isinstance(p, T.UnionType):
                return any(strish(x) for x in p.items)
            return isinstance(p, T.Instance) and (p.type.fullname == "builtins.str" or
                                                  (p.type.fullname in self.classes and self.is_strsub(self.classes[p.type.fullname])))
        def subtyped(t: T.Type | None) -> bool:
            p = get_proper_type(t) if t is not None else None
            if isinstance(p, T.UnionType):
                return any(subtyped(x) for x in p.items)
            return isinstance(p, T.Instance) and p.type.fullname in self.classes and self.is_strsub(self.classes[p.type.fullname])
        out: set[str] = set()
        changed = True
        while changed:
            changed = False
            for full, f in self.funcs.items():
                if full in out or not isinstance(f.type, T.CallableType) or not strish(f.type.ret_type):
                    continue
                hit = False
                for st in _all_stmts(f.body.body):
                    if not isinstance(st, N.ReturnStmt) or st.expr is None:
                        continue
                    e = st.expr
                    if subtyped(self.types.get(e)):
                        hit = True
                    elif isinstance(e, N.CallExpr):
                        c = self._callee(e)
                        if c is not None and c[0] in out:
                            hit = True
                        elif c is None and not (isinstance(e.callee, (N.NameExpr, N.MemberExpr)) and
                                                isinstance(e.callee.node, (N.FuncDef, N.Decorator, N.TypeInfo,
                                                                           N.OverloadedFuncDef))) and \
                                not self._builtin_method(e.callee):
                            hit = True  # a callable value's result: it may be one
                if hit:
                    out.add(full)
                    changed = True
        self._tagged = out
        return out

    def _builtin_method(self, callee: N.Expression) -> bool:
        """`x.m` where x is of a builtin or outside class (`value.strip`): its method, which never
        gives a src/ `str` subclass's object."""
        if not isinstance(callee, N.MemberExpr):
            return False
        r = get_proper_type(self.types.get(callee.expr))
        items = [get_proper_type(x) for x in r.items] if isinstance(r, T.UnionType) else [r]
        return bool(items) and all(isinstance(x, (T.Instance, T.NoneType)) and
                                   (isinstance(x, T.NoneType) or x.type.fullname not in self.classes)
                                   for x in items)

    def outside_owner(self, info: N.TypeInfo, name: str) -> str | None:
        """The outside base class `name` resolves to on a src/ class with one (`self.headers` on a
        BaseHTTPRequestHandler subclass), or None when src/ defines it first."""
        for b in info.mro:
            if b.fullname in self.classes:
                if name in b.names:
                    return None
                continue
            if b.fullname in ("builtins.object", "abc.ABC", "typing.Generic"):
                continue
            if name in b.names:
                return b.fullname
        if name.startswith("_") and not name.startswith("__"):
            # A private attribute the outside base sets on itself at run time (`self._context`,
            # set by HTTPSHandler's `__init__`; not declared in its stubs): that base's.
            for b in info.mro:
                if b.fullname not in self.classes and \
                        b.fullname not in ("builtins.object", "abc.ABC", "typing.Generic"):
                    return b.fullname
        return None

    def overridden(self, info: N.TypeInfo, name: str) -> bool:
        """Some ``src/`` subclass of ``info`` redefines ``name``: a call needs dispatch."""
        return any(info in c.mro[1:] and name in c.names for c in self.classes.values())

    def is_record(self, info: N.TypeInfo) -> bool:
        return "dataclass" in info.metadata or info.tuple_type is not None or info.is_named_tuple

    def is_exception(self, info: N.TypeInfo) -> bool:
        return any(b.fullname == "builtins.BaseException" for b in info.mro)

    def rebuilds_self(self, info: N.TypeInfo) -> bool:
        """A frozen record whose `__post_init__` sets fields through `object.__setattr__(self, …)`:
        its `__post_init__` is a function from the record to the record it leaves."""
        post = info.get("__post_init__")
        if post is None or not isinstance(post.node, N.FuncDef) or post.node.info is not info:
            return False
        return any(_setattr_self(e) is not None for st_ in _all_stmts(post.node.body.body)
                   for e in _stmt_exprs(st_))

    def class_fields(self, info: N.TypeInfo) -> list[tuple[str, T.Type | None]]:
        if "dataclass" in info.metadata:
            return [(a["name"], info.names[a["name"]].node.type if a["name"] in info.names else None)
                    for a in info.metadata["dataclass"]["attributes"]]
        if info.tuple_type is not None:
            names = list(info.metadata.get("namedtuple", {}).get("fields", [])) or \
                [k for k, v in info.names.items() if isinstance(v.node, N.Var) and not k.startswith("_")]
            return list(zip(names, info.tuple_type.items, strict=False))
        # A plain class: every attribute assigned on ``self`` anywhere, in declaration order.
        out = []
        for base in reversed(info.mro[:-1]):
            if base.fullname in ("builtins.object", "builtins.BaseException", "builtins.Exception"):
                continue
            for k, sym in base.names.items():
                if (isinstance(sym.node, N.Var) and not sym.node.is_classvar and not k.startswith("__") \
                        and sym.node.is_initialized_in_class is False and all(k != o for o, _ in out)) or (isinstance(sym.node, N.Var) and sym.node.is_inferred is False and \
                        sym.node.info is base and not sym.node.is_classvar and \
                        sym.node.final_value is None and all(k != o for o, _ in out) and \
                        not sym.node.is_initialized_in_class):
                    out.append((k, sym.node.type))
                elif base.fullname in self.classes and isinstance(sym.node, N.Var) and \
                        sym.node.is_initialized_in_class and sym.node.info is base and not sym.node.is_classvar and not k.startswith("__") and \
                        not sym.node.is_final and sym.node.type is not None and k in self.member_assigned and \
                        all(k != o for o, _ in out):
                    # `name: str = "agent"` in the class, `self.name = name` in a method: an
                    # attribute of the object when set, the class's value until then (getAttrOr).
                    out.append((k, sym.node.type))
        return out

    def translate_type(self, fullname: str) -> TypeResult:
        if fullname in self.type_results:
            return self.type_results[fullname]
        info = self.classes[fullname]
        mod = self.func_module[fullname]
        res = TypeResult(fullname, mod, False)
        self.type_results[fullname] = res
        saved, self.uses = self.uses, res.uses_types
        try:
            if info.is_enum:
                members = []
                # mypy records a member's value as `final_value` only sometimes;
                # the literal assigned in the class body is the same value.
                assigned = {
                    st.lvalues[0].name: st.rvalue.value
                    for st in info.defn.defs.body
                    if isinstance(st, N.AssignmentStmt) and len(st.lvalues) == 1
                    and isinstance(st.lvalues[0], N.NameExpr)
                    and isinstance(st.rvalue, (N.StrExpr, N.IntExpr))
                }
                for k, sym in info.names.items():
                    v = sym.node
                    if isinstance(v, N.Var) and not k.startswith("_") and v.is_initialized_in_class:
                        val = v.final_value if v.final_value is not None else assigned.get(k)
                        members.append((k, val))
                if not members:
                    raise Unsupported("empty-enum", fullname)
                vals = [v for _, v in members]
                vty = "String" if all(isinstance(v, str) for v in vals) else \
                    "Int" if all(isinstance(v, int) and not isinstance(v, bool) for v in vals) else None
                if vty is None:
                    raise Unsupported("enum-values", fullname)
                ln = lean_name(fullname)
                ctors = "\n".join(f"  | {ident(k)}" for k, _ in members)
                vals_code = "\n".join(
                    f"  | .{ident(k)} => {lean_lit(v)}" for k, v in members)
                to_arms = "\n".join(f"  | .{ident(k)} => .enumv {lean_str(fullname)} {lean_str(k)}"
                                     for k, _ in members)
                from_arms = "\n".join(f"  | .enumv _ {lean_str(k)} => pure .{ident(k)}" for k, _ in members)
                res.lean = (f"inductive {ln} where\n{ctors}\n  deriving Repr, DecidableEq, BEq, "
                            f"Inhabited, Lean.ToJson, Lean.FromJson\n\n"
                            f"def {ln}.value : {ln} → {vty}\n{vals_code}\n\n"
                            f"instance : Py.Opaque {ln} := ⟨⟩\n\n"
                            f"instance : Py.ToValue {ln} where\n  toValue\n{to_arms}\n\n"
                            f"instance : Py.FromValue {ln} where\n  fromValue\n{from_arms}\n"
                            f"  | v => v.castError \"expected {fullname}, got\"\n")
                res.enum_members = members
                res.kind = "enum"
            else:
                if info.is_protocol:
                    # No Lean type: a Protocol's values are whatever objects implement it
                    # (`Py.Value`), its methods dispatched on the object.
                    if info.type_vars:
                        raise Unsupported("generic-protocol", fullname)
                    res.lean = ""
                    res.kind = "protocol"
                    res.deq = False
                    res.ok = True
                    return res
                if any(b.fullname == "typing.Protocol" for b in info.mro):
                    raise Unsupported("protocol", fullname)
                if info.is_abstract:
                    raise Unsupported("abstract-class", fullname)
                if info.type_vars:
                    raise Unsupported("generic-class", fullname)
                outside = [b.fullname for b in info.mro[1:] if b.fullname not in self.classes
                           and b.fullname not in ("builtins.object", "abc.ABC", "typing.Generic")]
                if self.is_strsub(info):
                    # A str subclass with nothing of its own (a marker, `NothingStarted`): its objects
                    # are its text tagged with its class, `Py.Value.record cls [("__str__", s)]`.
                    res.lean = ""
                    res.kind = "strsub"
                    res.deq = False
                    res.ok = True
                    return res
                if outside and not self.is_exception(info) and not info.is_named_tuple and info.tuple_type is None \
                        and outside[0] in VALUE_BASES:
                    # A subclass of str, int, tuple …: its objects are values of that builtin, which
                    # the heap does not model.
                    raise Unsupported("outside-base-class", f"{fullname}({outside[0]})")
                fields = []
                for k, t in self.class_fields(info):
                    lt = self.ty(t, f"{fullname}.{k}")
                    if lt.kind == "user":
                        res.uses_types.add(lt.pyname)
                    for sub in _user_types(lt):
                        res.uses_types.add(sub)
                    fields.append((k, lt))
                res.fields = fields
                if self.is_heap(info):
                    # No Lean type: its objects are `Py.Value.ref`s, its attributes on the heap.
                    res.lean = ""
                    res.kind = "object"
                    res.deq = False
                    res.ok = True
                    return res
                ln = lean_name(fullname)
                body = "\n".join(f"  {ident(k)} : {t.lean()}" for k, t in fields) or ""
                res.deq = not any(_has_float(t) for _, t in fields) and all(
                    self.translate_type(u).deq for _, t in fields for u in _user_types(t)
                    if u in self.classes and u != fullname)
                deq = "DecidableEq, " if res.deq else ""
                # (a `tuple[X, ...]` field is a Lean list, and a tuple as a Python value)
                to_fields = ", ".join(
                    f"({lean_str(k)}, Py.Value.tuple (x.{ident(k)}.map Py.toValue))"
                    if t.kind == "list" and t.name == "tuple" else f"({lean_str(k)}, Py.toValue x.{ident(k)})"
                    for k, t in fields)
                from_fields = ", ".join(f"{ident(k)} := (← Py.fieldOf {lean_str(fullname)} fs {lean_str(k)})"
                                        for k, _ in fields)
                # A field renamed for Lean (`default` is a keyword there) keeps its Python name
                # in JSON, which is how the tests read a record back.
                renamed = any(ident(k) != f"«{k}»" for k, _ in fields)
                json_insts = ""
                if renamed:
                    to_json = ", ".join(f"({lean_str(k)}, Lean.toJson x.{ident(k)})" for k, _ in fields)
                    from_json = ", ".join(f"{ident(k)} := (← j.getObjValAs? ({t.lean()}) {lean_str(k)})"
                                          for k, t in fields)
                    json_insts = (f"instance : Lean.ToJson {ln} := ⟨fun x => Lean.Json.mkObj [{to_json}]⟩\n\n"
                                  f"instance : Lean.FromJson {ln} := ⟨fun j => do pure {{ {from_json} }}⟩\n\n")
                derived = "" if renamed else ", Lean.ToJson, Lean.FromJson"
                res.lean = (f"structure {ln} where\n{body}\n  deriving Repr, {deq}BEq, "
                            f"Inhabited{derived}\n\n"
                            f"{json_insts}"
                            f"instance : Py.Opaque {ln} := ⟨⟩\n\n"
                            f"/-- As a dynamic value: field by field. -/\n"
                            f"instance : Py.ToValue {ln} := ⟨fun x => .record {lean_str(fullname)} [{to_fields}]⟩\n\n"
                            f"instance : Py.FromValue {ln} where\n"
                            f"  fromValue\n"
                            f"  | .record _ fs => do pure {{ {from_fields} }}\n"
                            f"  | v => v.castError \"expected {fullname}, got\"\n")
                res.kind = "exception" if self.is_exception(info) else "record"
            res.ok = True
        except Unsupported as e:
            res.ok = False
            res.reason = str(e)
            res.reason_key = e.key
        finally:
            self.uses = saved
            res.uses_types.discard(fullname)
        return res

    # ---------------------------------------------------------------- functions
    def translate_function(self, fullname: str) -> FnResult:
        if fullname in self.fn_results:
            return self.fn_results[fullname]
        f = self.funcs[fullname]
        res = FnResult(fullname, self.func_module[fullname], f.line, f.end_line or f.line, False)
        self.fn_results[fullname] = res
        saved, self.uses = self.uses, res.uses_types
        try:
            FnTranslator(self, f, res).run()
            res.ok = True
        except Unsupported as e:
            res.ok = False
            res.reason = str(e) + (f" (line {e.line})" if e.line else "")
            res.reason_key = e.key
        finally:
            self.uses = saved
        return res


def _user_types(t: LTy) -> set[str]:
    out = set()
    if t.kind in ("user", "ref"):
        out.add(t.pyname)
    for a in t.args:
        out |= _user_types(a)
    return out


def _float_lit(v: float) -> str:
    """A float literal exactly: the double's own decimal expansion via ``Float.ofScientific``."""
    import math
    if math.isinf(v) or math.isnan(v):
        raise Unsupported("float-literal", repr(v))
    m, e = v.as_integer_ratio()
    # m / e with e a power of two: write it as mantissa * 2^-k via OfScientific on the exact decimal.
    k = e.bit_length() - 1
    digits = m * 5 ** k
    return f"(Float.ofScientific {abs(digits)} true {k}{' |>.neg' if digits < 0 else ''})" if k else \
        (f"({m}.0 : Float)" if m >= 0 else f"(-({-m}.0 : Float))")


def lean_lit(v: object) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return f"({v} : Int)" if v < 0 else str(v)
    if isinstance(v, str):
        return lean_str(v)
    raise Unsupported("literal", repr(v))


def lean_str(s: str) -> str:
    out = []
    for c in s:
        o = ord(c)
        if c == '"':
            out.append('\\"')
        elif c == "\\":
            out.append("\\\\")
        elif c == "\n":
            out.append("\\n")
        elif c == "\t":
            out.append("\\t")
        elif c == "\r":
            out.append("\\r")
        elif o < 0x20 or o == 0x7F:
            out.append(f"\\x{o:02x}")
        elif o > 0xFFFF:
            out.append(c)
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


BUILTIN_EXC = {"ValueError", "TypeError", "KeyError", "IndexError", "ZeroDivisionError",
               "AssertionError", "RuntimeError", "LookupError", "Exception", "BaseException",
               "NotImplementedError", "OSError", "FileNotFoundError", "PermissionError",
               "StopIteration", "ArithmeticError", "UnicodeDecodeError", "OverflowError"}


class FnTranslator:
    """One function body."""

    def any_method(self, recv: Tm, m: str, e: N.CallExpr) -> Tm:
        return _any_method(self, recv, m, e)

    # ---------------------------------------------------------------- the outside world
    def ext(self, name: str, kind: str, args: list[Tm], ret: LTy, target: dict | None = None,
            kwargs: list[tuple[str, Tm]] | None = None) -> Tm:
        """A call out of ``src/``: ``Py.ext name args``, answered by the replayed oracle.

        The site is recorded for the tests: what Python must patch (``target``), what the call
        returns, and which exceptions the enclosing ``except`` clauses would catch from it.
        """
        kwargs = kwargs or []
        if ret.kind in ("list", "dict", "tuple", "opt") and _holds_ref(ret):
            # src/ objects inside an outside answer (`for m in weakset`): the tests cannot put
            # objects the outside world made into the model's heap.
            raise Unsupported("ext-returns-objects", name)
        vals = [self.coerce(a, ANY) for a in args] + [self.coerce(v, ANY) for _, v in kwargs]
        names = [k for k, _ in kwargs]
        npos = len(args)

        def build(cs: list[str]) -> str:
            items = list(cs[:npos])
            if names:
                items.append("(Py.Value.dict [" + ", ".join(
                    f"(Py.Value.str {lean_str(k)}, {c})" for k, c in zip(names, cs[npos:], strict=True)) + "])")
            if name == "callable.__call__" and items and not names:
                # A call of a callable value: a src/ function's object runs that function (the
                # function table, Py.Funcs); any other callable is the outside call it was.
                self.res.needs_funcs = True
                return f"Py.callValue {items[0]} [" + ", ".join(items[1:]) + "]"
            if name == "callable.__call__" and cs[:npos]:
                # With keywords: bound by the function's own parameters (Py.callValueKw).
                self.res.needs_funcs = True
                return (f"Py.callValueKw {cs[0]} [" + ", ".join(cs[1:npos]) + "] [" + ", ".join(
                    f"({lean_str(k)}, {c})" for k, c in zip(names, cs[npos:], strict=True)) + "]")
            return f"Py.ext {lean_str(name)} [" + ", ".join(items) + "]"
        r = bind(vals, build, ANY)
        code = _flatten_mon(r) if r.mon else r.code
        site = self.res.ext.setdefault(name, {"kind": kind, "ret": ret.json(), "raises": [], "targets": []})
        draw = self.draw_type() if ret.kind == "any" else None
        if draw is not None and draw.kind != "any":
            site.setdefault("draw", draw.json())  # (the tests draw answers as this: draw_type)
        for cls, mro in (c for frame in self.handlers for c in frame):
            if [cls, mro] not in site["raises"]:
                site["raises"].append([cls, mro])
        if target is not None and target not in site["targets"]:
            site["targets"].append(target)
        self.__dict__.setdefault("_ext_codes", {})[code] = site  # (coerce: what it is taken as)
        return self.typed_as(Tm(code, True, ANY), ret)

    def module_path(self, e: N.Expression) -> tuple[str, list[str], str] | None:
        """``os.path`` as written in this module: (global name, attribute path, module fullname)."""
        if isinstance(e, N.NameExpr) and isinstance(e.node, N.MypyFile):
            return e.name, [], e.node.fullname
        if isinstance(e, N.MemberExpr) and isinstance(e.node, N.MypyFile):
            inner = self.module_path(e.expr)
            if inner is not None:
                return inner[0], inner[1] + [e.name], e.node.fullname
        return None

    def super_outside(self, base: N.TypeInfo, name: str, e: N.CallExpr) -> Tm:
        """`super().m(a, k=v)` into an outside base class: its method, an outside call on `self`,
        positional arguments then keywords as written (`*`/`**` are refused)."""
        me = self.f.arguments[0].variable.name
        if any(k not in (N.ARG_POS, N.ARG_NAMED) for k in e.arg_kinds):
            # `*args` / `**kwargs` spread at run time: the values and keywords as made, in order.
            r = self.ext_kw_spread_call(f"{base.fullname}.{name}", "method", e, None,
                                        recv=Tm(ident(me), False, self.locals[me]))
            return self.coerce(r, self.mtype(e) if name != "__init__" else UNIT) if name != "__init__" else \
                Tm(f"(do let _ ← {r.code}; pure ())", True, UNIT)
        want = self.mtype(e) if name != "__init__" else UNIT
        pos = [self.expr(a) for a, k in zip(e.args, e.arg_kinds, strict=True) if k == N.ARG_POS]
        kws = [(nm, self.expr(a)) for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True)
               if k == N.ARG_NAMED]
        return self.ext(f"{base.fullname}.{name}", "method", [Tm(ident(me), False, self.locals[me])] + pos,
                        want, kwargs=kws)  # type: ignore[arg-type]

    def outside_function_value(self, e: N.MemberExpr, glob: str, path: list[str]) -> Tm:
        """An outside module's function as a value (`clock=time.monotonic`): CPython's function
        object, by the name the calls use; called later (Py.callValue) it is the outside call
        `Py.ext name`, so the site is recorded here, with where the tests put its stand-in."""
        name = e.fullname
        ft = get_proper_type(self.tr.types.get(e)) if self.tr.types.get(e) is not None else None
        if isinstance(ft, T.Overloaded):
            ft = ft.items[0]
        if not isinstance(ft, T.CallableType):
            raise Unsupported("module-attr", f"{name} (untyped)")
        ret = self.tr.ty(ft.ret_type, f"{name} -> ")
        site = self.res.ext.setdefault(name, {"kind": "call", "ret": ret.json(), "raises": [], "targets": []})
        for cls, mro in (c for frame in self.handlers for c in frame):
            if [cls, mro] not in site["raises"]:
                site["raises"].append([cls, mro])
        t = self.target(glob, path + [e.name])
        if t not in site["targets"]:
            site["targets"].append(t)
        return Tm(f'(Py.Value.record "builtins.function" [("__qualname__", Py.Value.str {lean_str(name)})])',
                  False, ANY)

    def target(self, glob: str, path: list[str]) -> dict:
        """Where the tests install the stand-in for ``glob.path…`` as this function reaches it: a
        global of its module, or, for a name a local import bound, the imported module itself."""
        imp = self.local_imports.get(glob)
        if imp is not None:
            mod, attr = imp
            if attr is not None:
                return {"module": mod, "global": attr, "path": path}
            if not path:
                raise Unsupported("local-import", f"the module {mod} itself as a value")
            return {"module": mod, "global": path[0], "path": path[1:]}
        return {"module": self.res.module, "global": glob, "path": path}

    def ext_global(self, glob: str, path: list[str], cls: str) -> Tm:
        """An outside object held in a module global (``os.environ``, a compiled pattern):
        a fixed handle, which the tests install in place of the real object."""
        t = self.target(glob, path)
        key = f"{t['module']}:{t['global']}" + "".join("." + p for p in t["path"])
        self.res.ext_globals[key] = cls
        return Tm(f"(Py.Value.handle {lean_str(cls)} {handle_id(key)})", False, ext_ty(cls))

    def __init__(self, tr: Translator, f: N.FuncDef, res: FnResult) -> None:
        self.tr = tr
        self.f = f
        self.res = res
        self.locals: dict[str, LTy] = {}
        #: Names a local import bound to an outside module (None) or a module's attribute.
        self.local_imports: dict[str, tuple[str, str | None]] = {}
        self.fresh_locals: set[str] = set()
        #: The function's `__qualname__` (a nested one's names its enclosing functions).
        self.qual: str = "" if f is None else \
            f.fullname[len(res.module) + 1:] if f.fullname.startswith(res.module + ".") else f.name
        #: Locals a nested function reads and that are assigned again after it is made, or that it
        #: assigns (`nonlocal`): each also lives in a heap cell (Py.newCell) the closures read.
        self.cells: set[str] = set()
        #: Cells a nested function assigns: read here through the cell too.
        self.cell_reads: set[str] = set()
        self.exc_var: list[str] = []
        self.ret: LTy = UNIT
        #: The exception classes each enclosing ``try`` catches, innermost last.
        self.handlers: list[list[tuple[str, list[str]]]] = []

    # ---------------------------------------------------------------- driver
    def run(self) -> None:
        _counter[0] = 0  # fresh names restart per function, so output is stable
        f, res = self.f, self.res
        if f.is_coroutine or (f.is_generator and f.is_async_generator):
            raise Unsupported("generator/async", f.fullname)
        #: The item type of a generator function (spec/CORE.md, Iteration and generators).
        self.gen_elem: LTy | None = None
        #: What a generator returns (`Generator[Y, None, R]` with R not None), else None.
        self.gen_ret: LTy | None = None
        #: A Protocol's method declaration (`...`): calling it runs the body, which returns None.
        self.stub = f.is_trivial_body and _owner(f) is not None and f.info.is_protocol
        res.stub = self.stub
        inherited = self.outside_signature(f) if f.type is None else None
        if inherited is not None:
            # An unannotated override of an outside base's method (`http_open(self, req)` on an
            # HTTPHandler): called as that method is, with its parameter and result types.
            f.type = inherited
        elif f.type is None and f.arguments and all(a.type_annotation is None for a in f.arguments):
            # An unannotated function: every parameter and the result `Any`, as mypy takes it.
            fallback = next((g.type.fallback for g in self.tr.funcs.values() if isinstance(g.type, T.CallableType)),
                            None)
            if fallback is not None:
                f.type = T.CallableType([T.AnyType(T.TypeOfAny.unannotated) for _ in f.arguments],
                                        [a.kind for a in f.arguments], [a.variable.name for a in f.arguments],
                                        T.AnyType(T.TypeOfAny.unannotated), fallback)
        elif f.type is None and not f.arguments:
            fallback = next((g.type.fallback for g in self.tr.funcs.values() if isinstance(g.type, T.CallableType)),
                            None)
            if fallback is not None:
                f.type = T.CallableType([], [], [], T.AnyType(T.TypeOfAny.unannotated), fallback)
        if not isinstance(f.type, T.CallableType):
            raise Unsupported("unannotated-function", f.fullname)
        ct = f.type
        params: list[tuple[str, LTy]] = []
        self_type = None
        if _owner(f) is not None and f.info.fullname != "builtins.object" and not f.is_static:
            if f.is_class:
                # A classmethod: `cls` is the class it is defined on (subclass calls are refused at
                # the call site when a subclass overrides it).
                self.cls_param = f.arguments[0].variable.name
                self.cls_info = f.info
            info = f.info
            tres = self.tr.translate_type(info.fullname)
            if not tres.ok:
                raise Unsupported("method-of-unsupported-class", f"{info.fullname}: {tres.reason}")
            self_type = ref_ty(info.fullname) if self.tr.is_heap(info) or info.is_protocol else \
                LTy("user", name=lean_name(info.fullname), pyname=info.fullname)
            res.uses_types.add(info.fullname)
            res.is_method_of = info.fullname
        if getattr(self, "cls_param", None):
            self_type = None
            res.kind = "classmethod"
            res.is_method_of = f.info.fullname
        if self_type is not None:
            res.kind = "property" if f.is_property else "method"
        elif _owner(f) is not None and f.is_static:
            res.kind = "staticmethod"
        for i, arg in enumerate(f.arguments):
            name = arg.variable.name
            if i == 0 and getattr(self, "cls_param", None) == name:
                continue
            if i == 0 and self_type is not None:
                lt = self_type
            elif name in self.tr.inout_params(f.fullname):
                # Mutated here or by a callee: a container on the heap, as Python has it.
                lt = self.tr.cref_of(ct.arg_types[i], f"{f.fullname}({name})")
                if lt.pyname == "opt":
                    self.__dict__.setdefault("opt_crefs", set()).add(name)
                res.inout.append(name)
            elif arg.kind == N.ARG_STAR:
                # `*args: T` is a tuple of T: a list here.
                lt = lst(self.tr.ty(ct.arg_types[i], f"{f.fullname}(*{name})"))
            elif arg.kind == N.ARG_STAR2:
                # `**kwargs: T` is a dict from names to T.
                lt = LTy("dict", (STR, self.tr.ty(ct.arg_types[i], f"{f.fullname}(**{name})")))
            else:
                lt = self.tr.ty(ct.arg_types[i], f"{f.fullname}({name})")
            params.append((name, lt))
            if arg.kind in (N.ARG_NAMED, N.ARG_NAMED_OPT):
                res.kwonly.append(name)
            if arg.kind == N.ARG_STAR:
                res.varargs = name
            if arg.kind == N.ARG_STAR2:
                res.varkw = name
            self.locals[name] = lt
            res.uses_types |= _user_types(lt)
        self.ret = self.tr.ret_ty(f.fullname, ct) if not f.is_generator else UNIT
        #: The `self` a record's `__post_init__` rebuilds (`object.__setattr__(self, …)`), returned.
        self.rebuild_self: str | None = None
        if f.name == "__post_init__" and self_type is not None and self_type.kind == "user" and \
                self.tr.rebuilds_self(f.info):
            self.rebuild_self = f.arguments[0].variable.name
            self.ret = self_type
            res.returns_self = True
        if f.is_generator:
            self.gen_elem = self.generator_item(ct.ret_type, f.fullname)
            self.gen_ret = self.generator_result(ct.ret_type, f.fullname)
            res.generator = True
            res.generator_returns = self.gen_ret is not None
            res.uses_types |= _user_types(self.gen_elem)
            if self.gen_ret is not None:
                res.uses_types |= _user_types(self.gen_ret)
        res.uses_types |= _user_types(self.ret)
        res.params = params
        res.param_spec = self.param_spec(f, dict(params))
        res.ret = self.ret if self.gen_elem is None else lst(self.gen_elem) if self.gen_ret is None else \
            LTy("tuple", (lst(self.gen_elem), self.gen_ret))
        self._collect_locals(f.body.body)
        # A name only ever a loop variable (`item: dict[...]` declared, then loops binding it): each
        # loop's own, not a function local (a loop may bind it as a reference: `_Kept.last`).
        for n in [n for n in self.locals if any(isinstance(st_, N.AssignmentStmt) and
                                                isinstance(st_.rvalue, N.TempNode) and
                                                any(isinstance(lv, N.NameExpr) and lv.name == n for lv in st_.lvalues)
                                                for st_ in _all_stmts(f.body.body))]:
            if self._only_loop_var(n) and any(isinstance(st_, N.ForStmt) and isinstance(st_.index, N.NameExpr) and
                                              st_.index.name == n for st_ in _all_stmts(f.body.body)):
                del self.locals[n]
        if self.rebuild_self:
            self.assigned.add(self.rebuild_self)
        self._promote_locals(f.body.body)
        self._cell_locals(f.body.body)
        for _, t in self.locals.items():
            res.uses_types |= _user_types(t)
        body_lines = self.block(f.body.body, 1)
        if self.gen_elem is not None:
            # Iterating the generator runs its body, each yield handing an item to the consumer `__k`
            # (Builtins.lean, Py.Gen); `__acc` is the consumer's loop state.
            header_params = " ".join(f"({ident(n)} : {t.lean()})" for n, t in params)
            mut_params = [n for n, _ in params if n in self.assigned]
            hoisted = [n for n in self.locals if n not in dict(params) and self.locals[n].kind not in ("fn", "gen")]
            pre = ["  let mut __acc := __b"]
            pre += [f"  let mut {ident(n)} := {ident(n)}" for n in mut_params]
            pre += [f"  let mut {ident(n)} : {self.locals[n].lean()} := default" for n in hoisted]
            pre += self.cell_decls()
            if self.gen_ret is not None:
                # Falling off the end returns None.
                end = "  return .finished __acc none" if self.gen_ret.kind == "opt" else \
                    "  return .finished __acc ()" if self.gen_ret.kind == "unit" else \
                    '  Py.builtinRaise "RuntimeError" "fell off the end"'
                src = "\n".join(pre + body_lines + ([] if self.terminates(f.body.body) else [end]))
                res.lean = (f"def {lean_name(f.fullname)} {header_params} : Py.GenR {self.gen_elem.lean()} "
                            f"{self.gen_ret.lean()} :=\n"
                            f"  ⟨fun {{β}} (__k : {self.gen_elem.lean()} → β → Py.M (ForInStep β)) (__b : β) => do\n"
                            f"{src}⟩\n")
                res.lean = "".join(t + "\n" for t in self.__dict__.get("lifted_text", [])) + res.lean
                return
            src = "\n".join(pre + body_lines + ["  return __acc"])
            res.lean = (f"def {lean_name(f.fullname)} {header_params} : Py.Gen {self.gen_elem.lean()} :=\n"
                        f"  ⟨fun {{β}} (__k : {self.gen_elem.lean()} → β → Py.M (ForInStep β)) (__b : β) => do\n"
                        f"{src}⟩\n")
            res.lean = "".join(t + "\n" for t in self.__dict__.get("lifted_text", [])) + res.lean
            return
        if not self.terminates(f.body.body):
            if self.rebuild_self:
                body_lines.append(f"  return {ident(self.rebuild_self)}")
            elif self.ret.kind == "unit":
                body_lines.append("  return ()")
            elif self.ret.kind == "opt":
                body_lines.append("  return none")
            elif self.ret.kind in ("any", "ext", "ref"):
                body_lines.append("  return Py.Value.none")
            elif getattr(self, "stub", False):
                # A Protocol stub's body returns None, which its declared type cannot hold: the
                # model says it does not decide what such a call gives.
                body_lines.append('  Py.Value.castError "a Protocol method body returns None" Py.Value.none')
            else:
                body_lines.append('  Py.builtinRaise "RuntimeError" "fell off the end"')
        header_params = " ".join(f"({ident(n)} : {t.lean()})" for n, t in params)
        mut_params = [n for n, _ in params if n in self.assigned]
        for n in res.inout:
            if any(isinstance(st_, N.AssignmentStmt) and any(isinstance(lv, N.NameExpr) and lv.name == n
                                                             for lv in st_.lvalues)
                   for st_ in _all_stmts(f.body.body)):
                raise Unsupported("inout-rebound", n)
        hoisted = [n for n in self.locals if n not in dict(params) and self.locals[n].kind not in ("fn", "gen")]
        pre = [f"  let mut {ident(n)} := {ident(n)}" for n in mut_params]
        pre += [f"  let mut {ident(n)} : {self.locals[n].lean()} := default" for n in hoisted]
        # A `**kwargs` dict the body pops from: on the heap from the start.
        pre += [f"  let mut {ident(n)} ← Py.box \"builtins.dict\" (Py.toValue {ident(n)})" for n, _ in params
                if self.locals.get(n, UNIT).kind == "cref" and n not in res.inout]
        pre += self.cell_decls()
        src = "\n".join(pre + body_lines)
        memo = self.memo_of(f, params)
        if memo is not None:
            # `@lru_cache`: the body runs only for arguments not already in the cache (Py.memo).
            src = memo + "\n".join("  " + ln for ln in src.splitlines()) + ")"
        res.lean = (f"def {lean_name(f.fullname)} {header_params} : Py.M {self.ret.lean()} := do\n"
                    f"{src}\n")
        # Lambdas and escaping nested defs, lifted: before the function that makes them.
        res.lean = "".join(t + "\n" for t in self.__dict__.get("lifted_text", [])) + res.lean
        res.source_sha = hashlib.sha256(
            "\n".join(self.tr.prog.paths[res.module].read_text().splitlines()[
                f.line - 1: (f.end_line or f.line)]).encode()).hexdigest()[:16]

    def memo_of(self, f: N.FuncDef, params: list[tuple[str, LTy]]) -> str | None:
        """The head of the memo wrapper for an `@lru_cache(maxsize=n)` / `@cache` function, or None.
        Any other decorator that changes what a call does is refused."""
        decs = self.tr.decorators.get(f.fullname, [])
        out = None
        for dec in decs:
            target = dec.callee if isinstance(dec, N.CallExpr) else dec
            name = getattr(target, "fullname", "") or ""
            if name in ("builtins.staticmethod", "builtins.classmethod", "builtins.property", "abc.abstractmethod",
                        "contextlib.contextmanager", "typing.overload", "typing.final", "typing_extensions.override",
                        "typing.override") or name.endswith(".setter"):
                continue
            if name in ("functools.lru_cache", "functools.cache"):
                maxsize: int | None = 128 if name == "functools.lru_cache" else None
                if isinstance(dec, N.CallExpr):
                    if dec.args and not (len(dec.args) == 1 and (dec.arg_names[0] in (None, "maxsize"))):
                        raise Unsupported("decorator", "lru_cache arguments")
                    if dec.args:
                        a = dec.args[0]
                        if isinstance(a, N.IntExpr):
                            maxsize = a.value
                        elif isinstance(a, N.NameExpr) and a.fullname == "builtins.None":
                            maxsize = None
                        else:
                            raise Unsupported("decorator", "lru_cache maxsize")
                if f.fullname != f"{self.tr.func_module[f.fullname]}.{f.name}":
                    raise Unsupported("decorator", "lru_cache on a method")
                key = "Py.Value.tuple [" + ", ".join(_value_of(ident(n), t) for n, t in params) + "]"
                size = "none" if maxsize is None else f"(some {maxsize})"
                out = f"  Py.memo {lean_str(f.fullname + '.__cache__')} {size} ({key}) (do\n"
                continue
            raise Unsupported("decorator", name or type(dec).__name__)
        return out

    def dispatch(self, info: N.TypeInfo, name: str, recv: Tm, e: N.CallExpr) -> Tm:
        """`obj.name(args)` where subclasses override `name`: dynamic dispatch on the object's own
        class (a heap object carries it: Value.typeName), each concrete class calling the method its
        MRO resolves to. The receiver is evaluated once, then the arguments (in the branch taken)."""
        resolved: dict[str, list[str]] = {}
        order: list[str] = []
        proto = info.is_protocol
        for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
            if c.is_abstract or c.is_protocol:
                continue
            if proto:
                # A Protocol is structural: every src/ class mypy finds to satisfy it.
                from mypy.subtypes import is_subtype
                if c.type_vars or not is_subtype(T.Instance(c, []), T.Instance(info, [])):
                    continue
            elif info not in c.mro:
                continue
            owner = next((b for b in c.mro if name in b.names), None)
            if owner is None:
                continue
            node = owner.names[name].node
            fn = node.func if isinstance(node, N.Decorator) else node
            if not isinstance(fn, N.FuncDef):
                if proto:
                    # A structural match whose `name` is not a method (an outside base's attribute):
                    # such an object as this Protocol is outside the model (flagged when reached).
                    resolved.setdefault("", []).append(c.fullname)
                    if "" not in order:
                        order.append("")
                    continue
                raise Unsupported("virtual-call-target", f"{c.fullname}.{name}")
            if fn.fullname not in resolved:
                resolved[fn.fullname] = []
                order.append(fn.fullname)
            resolved[fn.fullname].append(c.fullname)
        if not order and not proto:
            raise Unsupported("virtual-call-no-class", f"{info.fullname}.{name}")
        want = self.mtype(e)
        o = Tm("__o", False, recv.ty)
        arms = []
        for full in order:
            if full == "":
                pats = " | ".join(lean_str(c) for c in resolved[full])
                arms.append(f'| {pats} => Py.Value.castError {lean_str("calling a non-method " + name)} __o')
                continue
            heap = [self.tr.is_heap(self.tr.classes[c]) for c in resolved[full]]
            if self.tr.funcs[full].is_static or self.tr.funcs[full].is_class:
                # A static (class) method a subclass overrides: the class's own, called without the
                # object (with the class, which the translation does not pass).
                r = self.call_function(full, [], e.args, e, kinds=e.arg_kinds, names=e.arg_names,
                                       skip_first=self.tr.funcs[full].is_class)
                r = self.coerce(r, want)
                code = r.code if r.mon else f"pure {par(r.code)}"
            elif all(heap):
                r = self.call_function(full, [o], e.args, e, kinds=e.arg_kinds, names=e.arg_names, bound=True)
                r = self.coerce(r, want)
                code = r.code if r.mon else f"pure {par(r.code)}"
            elif not any(heap):
                # A record class implementing it: the value as that record, then its method.
                owner = self.tr.funcs[full].info.fullname
                uty = LTy("user", name=lean_name(owner), pyname=owner)
                r = self.call_function(full, [Tm("__u", False, uty)], e.args, e, kinds=e.arg_kinds,
                                       names=e.arg_names, bound=True)
                r = self.coerce(r, want)
                body = r.code if r.mon else f"pure {par(r.code)}"
                code = f"(do let __u ← (Py.fromValue __o : Py.M {uty.lean()}); {body})"
            else:
                raise Unsupported("virtual-call-mixed", full)
            pats = " | ".join(lean_str(c) for c in resolved[full])
            arms.append(f"| {pats} => {code}")
        if proto:
            # Any other object implementing the Protocol comes from outside src/: an outside call.
            if any(k not in (N.ARG_POS, N.ARG_NAMED) for k in e.arg_kinds):
                raise Unsupported("protocol-call-kwargs", f"{info.fullname}.{name}")
            # (keywords as the outside call is made: by name, after the positional arguments)
            pos_ = [self.expr(a) for a, k in zip(e.args, e.arg_kinds, strict=True) if k == N.ARG_POS]
            kw_ = [(nm, self.expr(a)) for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True)
                   if k == N.ARG_NAMED]
            outside = self.ext(f"{info.fullname}.{name}", "method", [o] + pos_, want, None, kw_)
            arms.append(f"| _ => {outside.code if outside.mon else 'pure ' + par(outside.code)}")
        else:
            # Every object of these classes was allocated as one of them; the last arm is never taken.
            arms.append(f'| _ => Py.builtinRaise "TypeError" {lean_str("no class of " + info.fullname)}')
        rc = f"(← {recv.code})" if recv.mon else par(recv.code)
        body = " ".join(arms)
        return Tm(f"(do let __o := {rc}; match Py.Value.typeName __o with {body})", True, want)

    # ---------------------------------------------------------------- local functions
    def local_def(self, fdef: N.FuncDef, d: int) -> list[str]:
        """A nested `def`: a Lean closure, `let f : T₁ → … → Py.M R := fun … => do …`. It reads the
        enclosing function's variables as it finds them when it is made, which is Python's late
        binding exactly when none of them is assigned again afterwards (checked); a `nonlocal`
        write, recursion, `*args`/`**kwargs` and non-literal defaults are refused."""
        ind = "  " * d
        if fdef.is_generator or fdef.is_coroutine:
            raise Unsupported("nested-def", "generator")
        if not isinstance(fdef.type, T.CallableType):
            raise Unsupported("nested-def", "unannotated")
        ct = fdef.type
        names_in = _names_deep(fdef.body.body)
        called_here = any(isinstance(x, N.CallExpr) and isinstance(x.callee, N.NameExpr) and
                          x.callee.name == fdef.name
                          for body in [self.f.body.body, *_nested_bodies(self.f.body.body)]
                          for st in _all_stmts(body) for e in _stmt_exprs(st) + _stmt_targets(st)
                          for x in _walk_expr(e))
        simple = all(a.kind in (N.ARG_POS, N.ARG_OPT) and (a.initializer is None or isinstance(
            a.initializer, (N.StrExpr, N.IntExpr)) or (isinstance(a.initializer, N.NameExpr) and
            a.initializer.fullname in ("builtins.None", "builtins.True", "builtins.False")))
            for a in fdef.arguments)
        if not called_here and (not simple or fdef.name in names_in):
            # Only ever used as a value (a handler handed on): its function object is made where it
            # is named (`lift`, CPython's binding of its parameters through the function table).
            self.locals[fdef.name] = LTy("fn", (ANY,))
            return []
        if fdef.name in names_in:
            # Recursive: lifted to a definition of its own (it calls itself by name), called with
            # what it captures from here.
            self.lift(fdef, fdef.name)
            lname, captured, ptys_, ret_ = self.__dict__["lift_alias"][fdef.name]
            self.__dict__.setdefault("local_alias", {})[fdef.name] = (lname, captured, ptys_, ret_)
            self.locals[fdef.name] = LTy("fn", (*ptys_, ret_))
            return []
        params: list[tuple[str, LTy]] = []
        defaults: list[Tm | None] = []
        for i, a in enumerate(fdef.arguments):
            if a.kind not in (N.ARG_POS, N.ARG_OPT):
                raise Unsupported("nested-def", "star or keyword-only parameter")
            lt = self.tr.ty(ct.arg_types[i], f"{fdef.name}({a.variable.name})")
            params.append((a.variable.name, lt))
            if a.kind == N.ARG_OPT:
                init = a.initializer
                if not isinstance(init, (N.StrExpr, N.IntExpr, N.NameExpr)) or \
                        (isinstance(init, N.NameExpr) and init.fullname not in
                         ("builtins.None", "builtins.True", "builtins.False")):
                    raise Unsupported("nested-def", "default")
                defaults.append(self.coerce(self.expr(init), lt))
            else:
                defaults.append(None)
        ret = self.tr.ty(ct.ret_type, f"{fdef.name} -> ")
        sub = FnTranslator(self.tr, fdef, self.res)
        sub.locals = dict(self.locals)
        for n in self.cells:  # read (and `nonlocal`-assigned) through their cells
            sub.locals[n] = LTy("cell", (self.locals[n],))
        sub.local_alias = dict(getattr(self, "local_alias", {}))
        sub.outer_body = getattr(self, "outer_body", None) or self.f.body.body
        sub.fresh_locals = set()
        sub.exc_var = list(self.exc_var)
        for k in ("cls_param", "cls_info"):
            if hasattr(self, k):
                setattr(sub, k, getattr(self, k))
        for n, lt in params:
            sub.locals[n] = lt
        sub.ret = ret
        sub.gen_elem = None
        outer = dict(self.locals)
        sub._collect_locals(fdef.body.body)
        own = (sub.bound | _loop_bound(fdef.body.body)) - {n for n, _ in params} - self.cells
        for n in sorted(own):  # a name the nested function assigns is its own local (Python's rule)
            if n in outer:
                ft = None
                for st in _all_stmts(fdef.body.body):
                    if isinstance(st, N.AssignmentStmt):
                        for lv in st.lvalues:
                            if isinstance(lv, N.NameExpr) and lv.name == n and isinstance(lv.node, N.Var):
                                ft = self.tr.ty(lv.node.type, f"local {n}")
                if ft is None:
                    # Bound only by a `for` / `with` / `except` of its own: that binding's, not the outer one.
                    sub.locals.pop(n, None)
                    continue
                sub.locals[n] = ft
        captured = {n for n in names_in if n in outer and n not in own and n not in dict(params)}
        self.check_late_binding(captured, fdef.line)
        sub.qual = f"{self.qual}.<locals>.{fdef.name}"
        body = sub.block(fdef.body.body, d + 1)
        self.__dict__.setdefault("lifted_text", []).extend(sub.__dict__.get("lifted_text", []))
        if not sub.terminates(fdef.body.body):
            body.append(ind + ("  return ()" if ret.kind == "unit" else
                               "  return none" if ret.kind == "opt" else
                               '  Py.builtinRaise "RuntimeError" "fell off the end"'))
        pre = [ind + f"  let mut {ident(n)} := {ident(n)}" for n, _ in params if n in sub.assigned]
        pre += [ind + f"  let mut {ident(n)} : {sub.locals[n].lean()} := default"
                for n in sub.locals if (n not in outer or n in own) and n not in dict(params)
                and sub.locals[n].kind != "fn"]
        fty = LTy("fn", (*[t for _, t in params], ret))
        self.locals[fdef.name] = fty
        self.__dict__.setdefault("local_defaults", {})[fdef.name] = defaults
        head = " ".join(f"({ident(n)} : {t.lean()})" for n, t in params)
        if params:
            first = ind + f"let {ident(fdef.name)} : {fty.lean()} := fun {head} => do"
        else:
            first = ind + f"let {ident(fdef.name)} : {fty.lean()} := do"
        return [first] + pre + body

    def lift(self, fitem: N.FuncItem, label: str) -> Tm:
        """A lambda, or a nested def used as a value: a top-level definition taking its captured
        variables first, and its value — CPython's function object, `module.qualname` as CPython
        names it — carrying the lifted name and the captured values for the function table."""
        ct = self.tr.types.get(fitem) if isinstance(fitem, N.LambdaExpr) else fitem.type
        ct = get_proper_type(ct) if ct is not None else None
        if not isinstance(ct, T.CallableType):
            raise Unsupported("lambda", "untyped")
        if isinstance(fitem, N.FuncDef) and (fitem.is_generator or fitem.is_coroutine):
            raise Unsupported("lambda", "generator")
        body = fitem.body.body
        names_in = _names_deep(body)
        pnames = [a.variable.name for a in fitem.arguments]
        sub = FnTranslator(self.tr, fitem, self.res)  # type: ignore[arg-type]
        sub.outer_body = getattr(self, "outer_body", None) or self.f.body.body
        sub._collect_locals(body)
        collected = dict(sub.locals)
        own = (sub.bound | _loop_bound(body)) - set(pnames) - self.cells
        aliases = getattr(self, "local_alias", {})
        captured = {n for n in names_in if n in self.locals and n not in pnames and n not in own
                    and self.locals[n].kind != "fn"}
        # A lifted local function this one calls needs what it captures, passed through.
        for n in names_in:
            if n in aliases and n not in pnames:
                captured |= {c for c in aliases[n][1] if c in self.locals}
        captured = sorted(captured)
        if any(self.locals[n].kind == "fn" and n not in aliases for n in names_in
               if n in self.locals and n not in pnames):
            raise Unsupported("lambda", "calls a local function")
        self.check_late_binding(set(captured), fitem.line)
        def pty(i: int, n: str) -> LTy:
            t = self.tr.ty(ct.arg_types[i], f"{label}({n})")
            k = fitem.arguments[i].kind
            return lst(t) if k == N.ARG_STAR else LTy("dict", (STR, t)) if k == N.ARG_STAR2 else t
        ptys = [pty(i, n) for i, n in enumerate(pnames)]
        # Defaults are evaluated when the `def` (or lambda) runs: here, into the function object.
        kwdefaults: list[tuple[str, Tm]] = []
        for i, a in enumerate(fitem.arguments):
            if a.initializer is not None:
                kwdefaults.append((a.variable.name, self.coerce(self.default_value(a.initializer, ptys[i]), ANY)))
        ret = self.tr.ty(ct.ret_type, f"{label} -> ")
        sub.locals = {n: LTy("cell", (self.locals[n],)) if n in self.cells else self.locals[n] for n in captured}
        for n, t in zip(pnames, ptys, strict=True):
            sub.locals[n] = t
        for n in sorted(own):
            if n in collected:
                sub.locals[n] = collected[n]  # (bound by unpacking, `for` and the like too)
            for st in _all_stmts(body):
                if isinstance(st, N.AssignmentStmt):
                    for lv in st.lvalues:
                        if isinstance(lv, N.NameExpr) and lv.name == n and isinstance(lv.node, N.Var):
                            sub.locals[n] = self.tr.ty(lv.node.type, f"local {n}")
        sub.ret = ret
        sub.gen_elem = None
        for k in ("cls_param", "cls_info"):
            if hasattr(self, k):
                setattr(sub, k, getattr(self, k))
        sub.qual = f"{self.qual}.<locals>.{'<lambda>' if label.startswith('<lambda>') else label.split('#')[0]}"
        cap_tys = [LTy("cell", (self.locals[n],)) if n in self.cells else self.locals[n] for n in captured]
        cap_names = [cell_name(n) if n in self.cells else ident(n) for n in captured]
        # The name is fixed before the body is translated, so a recursive call can use it.
        k = len(self.res.lifted)
        self.res.lifted.append(None)  # type: ignore[arg-type]
        lname = f"{lean_name(self.res.fullname)}.«{label.split('#')[0]}{k}»"
        sub.local_alias = dict(aliases)
        for n in names_in:
            if n in aliases:
                sub.locals[n] = self.locals[n]
        recursive = isinstance(fitem, N.FuncDef) and fitem.name in names_in
        if recursive:
            sub.local_alias[fitem.name] = (lname, captured, ptys, ret)
            sub.locals[fitem.name] = LTy("fn", (*ptys, ret))
        self.__dict__.setdefault("lift_alias", {})[label] = (lname, captured, ptys, ret)
        lines = sub.block(body, 1)
        # (what the body lifts in turn comes first: this definition uses it)
        self.__dict__.setdefault("lifted_text", []).extend(sub.__dict__.get("lifted_text", []))
        if not sub.terminates(body):
            lines.append("  return ()" if ret.kind == "unit" else "  return none" if ret.kind == "opt"
                         else '  Py.builtinRaise "RuntimeError" "fell off the end"')
        pre = [f"  let mut {ident(n)} := {ident(n)}" for n in pnames if n in sub.assigned]
        pre += [f"  let mut {ident(n)} : {sub.locals[n].lean()} := default" for n in sorted(own)
                if n in sub.locals and sub.locals[n].kind != "fn"]
        head = " ".join(f"({n} : {t.lean()})" for n, t in
                        [*zip(cap_names, cap_tys, strict=True), *((ident(p), t) for p, t in zip(pnames, ptys, strict=True))])
        self.res.lifted[k] = (lname, [*cap_tys, *ptys], ret)
        kind_of = {N.ARG_POS: "posOrKw", N.ARG_OPT: "posOrKw", N.ARG_STAR: "varPos",
                   N.ARG_NAMED: "kwOnly", N.ARG_NAMED_OPT: "kwOnly", N.ARG_STAR2: "varKw"}
        self.res.lifted_specs[lname] = (
            sub.qual,
            "[" + ", ".join(f"{{ name := {lean_str(a.variable.name)}, kind := .{kind_of[a.kind]}, dflt := none }}"
                            for a in fitem.arguments) + "]")
        self.__dict__.setdefault("lifted_text", []).append(
            f"{'partial def' if recursive else 'def'} {lname} [Py.Funcs] {head} : Py.M {ret.lean()} := do\n"
            + "\n".join(pre + lines) + "\n")
        qual = f"{self.res.module}.{sub.qual}"
        caps = ", ".join(cell_name(n) if n in self.cells else self.coerce(Tm(ident(n), False, self.locals[n]), ANY).code
                         for n in captured)
        kwd = ", ".join(f"(Py.Value.str {lean_str(n)}, {par(t.code)})" for n, t in kwdefaults)
        return Tm(f'(Py.Value.record "builtins.function" [("__qualname__", Py.Value.str {lean_str(qual)}), '
                  f'("__lean__", Py.Value.str {lean_str(lname)}), ("__captured__", Py.Value.list [{caps}]), '
                  f'("__kwdefaults__", Py.Value.dict [{kwd}])])',
                  False, ANY)

    # ---------------------------------------------------------------- closure cells
    def _cell_locals(self, stmts: list[N.Statement]) -> None:
        """The locals that need a cell: read by a nested function or lambda and assigned again
        after it is made (later, or in a loop around it), or assigned by it (`nonlocal`)."""
        for fitem in _nested_funcs(stmts):
            body = fitem.body.body
            pnames = {a.variable.name for a in fitem.arguments}
            nonlocal_ = {n for st_ in _all_stmts(body) if isinstance(st_, N.NonlocalDecl) for n in st_.names}
            assigned: set[str] = set()
            for st_ in _all_stmts(body):
                tg = st_.lvalues if isinstance(st_, N.AssignmentStmt) else \
                    [st_.lvalue] if isinstance(st_, N.OperatorAssignmentStmt) else \
                    [st_.index] if isinstance(st_, N.ForStmt) else []
                assigned |= {n for t in tg for n in _bound_names(t)}
            read = {x.name for st_ in _all_stmts(body) for e_ in _stmt_exprs(st_) + _stmt_targets(st_)
                    for x in _walk_expr(e_) if isinstance(x, N.NameExpr)}
            captured = {n for n in read | nonlocal_ if n in self.locals and n not in pnames
                        and (n not in assigned or n in nonlocal_)
                        and self.locals[n].kind not in ("fn", "cref")}
            late = self._late_rebound(captured, fitem.line)
            for n in captured:
                if n in nonlocal_ or n in late:
                    self.cells.add(n)
                if n in nonlocal_ and n in assigned:
                    self.cell_reads.add(n)

    def cell_decls(self) -> list[str]:
        """Each cell made at the start, from the variable's value then (a parameter's, or the
        default a local starts from: every assignment writes it through, see cell_sync)."""
        return [f"  let {cell_name(n)} ← Py.newCell (Py.toValue {ident(n)})" for n in sorted(self.cells)]

    def cell_sync(self, s: N.Statement, ind: str) -> list[str]:
        """After a statement that assigns cell variables: their new values written to the cells."""
        tg = s.lvalues if isinstance(s, N.AssignmentStmt) else \
            [s.lvalue] if isinstance(s, N.OperatorAssignmentStmt) else []
        names = {n for t in tg for n in _bound_names(t)} & self.cells
        other = [s.index] if isinstance(s, N.ForStmt) else \
            [t for t in s.target if t is not None] if isinstance(s, N.WithStmt) else []
        if {n for t in other for n in _bound_names(t)} & self.cells:
            raise Unsupported("cell-binding", type(s).__name__)
        return [ind + f"let _ ← Py.cellSet {cell_name(n)} (Py.toValue {ident(n)})" for n in sorted(names)]

    def check_late_binding(self, captured: set[str], line: int) -> None:
        captured = {n for n in captured if n not in self.cells}
        self._check_rebinding(captured, line)
        # A captured list, dict or set is the same object in Python, a copy in the Lean closure:
        # the same only when nothing changes it in place after the closure is made.
        held = {n for n in captured if self.locals[n].kind in ("list", "dict", "set")}
        if not held:
            return
        loops = [st for st in _all_stmts(self.f.body.body)
                 if isinstance(st, (N.ForStmt, N.WhileStmt)) and st.line <= line <= (st.end_line or st.line)]
        for st in _all_stmts(self.f.body.body):
            later = st.line > line or any(lp.line <= st.line <= (lp.end_line or lp.line) for lp in loops)
            if not later:
                continue
            for x in _stmt_exprs(st):
                for n in _walk_expr(x):
                    if isinstance(n, N.CallExpr) and isinstance(n.callee, N.MemberExpr) and \
                            isinstance(n.callee.expr, N.NameExpr) and n.callee.expr.name in held and \
                            n.callee.name in MUTATING_METHODS:
                        raise Unsupported("closure-late-binding", n.callee.expr.name)
            tgts = st.lvalues if isinstance(st, N.AssignmentStmt) else \
                [st.lvalue] if isinstance(st, N.OperatorAssignmentStmt) else \
                st.expr if isinstance(st, N.DelStmt) and isinstance(st.expr, list) else \
                [st.expr] if isinstance(st, N.DelStmt) else []
            for t in tgts:
                if isinstance(t, N.IndexExpr) and isinstance(t.base, N.NameExpr) and t.base.name in held:
                    raise Unsupported("closure-late-binding", t.base.name)

    def _check_rebinding(self, captured: set[str], line: int) -> None:
        """A closure reads its captured variables when it is called (Python), a Lean closure when
        it is made: the same exactly when none is assigned again after the closure is made — not
        later in the function, and not in a loop around it."""
        hit = self._late_rebound(captured, line)
        if hit:
            raise Unsupported("closure-late-binding", ", ".join(sorted(hit)))

    def _late_rebound(self, captured: set[str], line: int) -> set[str]:
        """The captured names assigned again after a closure made at `line`."""
        out: set[str] = set()
        loops = [st for st in _all_stmts(self.f.body.body)
                 if isinstance(st, (N.ForStmt, N.WhileStmt)) and st.line <= line <= (st.end_line or st.line)]
        for st in _all_stmts(self.f.body.body):
            targets: list[N.Expression] = []
            if isinstance(st, N.AssignmentStmt):
                targets = list(st.lvalues)
            elif isinstance(st, N.OperatorAssignmentStmt):
                targets = [st.lvalue]
            elif isinstance(st, N.ForStmt):
                targets = [st.index]
            names = {n for t in targets for n in _bound_names(t)}
            hit = names & captured
            if not hit:
                continue
            later = st.line > line
            in_loop = any(lp.line <= st.line <= (lp.end_line or lp.line) for lp in loops)
            if later or in_loop:
                out |= hit
        return out

    def local_call(self, name: str, e: N.CallExpr) -> Tm:
        """A call of a local function: its arguments by position or name, the literal defaults for
        those left out."""
        alias = getattr(self, "local_alias", {}).get(name)
        if alias is not None:
            return self.alias_call(name, alias, e)
        fty = self.locals[name]
        *ptys, ret = fty.args
        defaults = self.__dict__.get("local_defaults", {}).get(name, [None] * len(ptys))
        f = next((st for st in _all_stmts(self.f.body.body)
                  if isinstance(st, N.FuncDef) and st.name == name), None)
        pnames = [a.variable.name for a in f.arguments] if f else []
        slots: list[Tm | None] = [None] * len(ptys)
        pos = 0
        for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True):
            if k == N.ARG_POS:
                if pos >= len(ptys):
                    raise Unsupported("local-call", "too many arguments")
                slots[pos] = self.expr_as(a, ptys[pos])
                pos += 1
            elif k == N.ARG_NAMED and nm in pnames:
                slots[pnames.index(nm)] = self.expr_as(a, ptys[pnames.index(nm)])
            else:
                raise Unsupported("local-call", "argument kind")
        for i, sl in enumerate(slots):
            if sl is None:
                if defaults[i] is None:
                    raise Unsupported("local-call", "missing argument")
                slots[i] = defaults[i]
        args = [self.coerce(t, ptys[i]) for i, t in enumerate(slots)]  # type: ignore[arg-type]
        if not args:
            return self.coerce(Tm(ident(name), True, ret), self.mtype(e))
        r = bind(args, lambda cs: f"{ident(name)} " + " ".join(par(c) for c in cs), ret)
        return self.coerce(Tm(_flatten_mon(r) if r.mon else r.code, True, ret), self.mtype(e))

    def alias_call(self, name: str, alias: tuple, e: N.CallExpr) -> Tm:
        """A call of a lifted local function (a recursive one): its definition, given what it
        captures (from here) and the arguments — by position, or spread from a tuple of known
        length (`f(*pair)`, evaluated once)."""
        lname, captured, ptys, ret = alias
        caps = [cell_name(n) if n in self.cells or self.locals.get(n, ANY).kind == "cell" else ident(n)
                for n in captured]
        pre: list[str] = []
        codes: list[str] = []
        for a, k in zip(e.args, e.arg_kinds, strict=True):
            t = self.expr(a)
            if k == N.ARG_POS:
                i = len(codes)
                if i >= len(ptys):
                    raise Unsupported("local-call", "too many arguments")
                c = self.coerce(t, ptys[i])
                v = f"__la{_fresh()}"
                pre.append(f"let {v} ← {c.code}" if c.mon else f"let {v} := {par(c.code)}")
                codes.append(v)
            elif k == N.ARG_STAR and t.ty.kind == "tuple":
                v = f"__la{_fresh()}"
                pre.append(f"let {v} ← {t.code}" if t.mon else f"let {v} := {par(t.code)}")
                n_ = len(t.ty.args)
                for j in range(n_):
                    i = len(codes)
                    if i >= len(ptys):
                        raise Unsupported("local-call", "too many arguments")
                    c = self.coerce(Tm(_tuple_proj(v, j, n_), False, t.ty.args[j]), ptys[i])
                    w = f"__la{_fresh()}"
                    pre.append(f"let {w} ← {c.code}" if c.mon else f"let {w} := {par(c.code)}")
                    codes.append(w)
            else:
                raise Unsupported("local-call", "argument kind")
        if len(codes) != len(ptys):
            raise Unsupported("local-call", "missing argument")
        self.res.needs_funcs = True
        call = f"{lname} " + " ".join([*caps, *codes]) if caps or codes else lname
        return self.coerce(Tm(f"(do {'; '.join(pre + [call])})", True, ret), self.mtype(e))

    def with_gen(self, s: N.WithStmt, cm: Tm, body_stmts: list[N.Statement], d: int) -> list[str]:
        """`with cm() as x: body` for an `@contextmanager` generator (Builtins.lean, withGen): the
        body is the consumer of the generator's one item. It is a function of the enclosing
        variables it assigns, returning them with how it ended (Flow), so that after the `with`
        they are set and its `return` / `break` / `continue` take effect, as if it were inline."""
        ind = "  " * d
        if self.gen_elem is not None:
            raise Unsupported("with-src-object", "in a generator")
        fdef = self.gen_function(s.expr[0])
        if fdef is None:
            raise Unsupported("with-src-object", "not an @contextmanager generator")
        for st in _all_stmts(fdef.body.body):
            if isinstance(st, N.TryStmt) and st.types and any(
                    isinstance(x, N.ExpressionStmt) and isinstance(x.expr, (N.YieldExpr, N.YieldFromExpr))
                    for x in _all_stmts(st.body.body)):
                # An `except` around the yield can swallow the body's exception (contextlib then
                # suppresses it): not modelled.
                raise Unsupported("with-src-object", "may suppress")
        target = s.target[0]
        if target is not None and not isinstance(target, N.NameExpr):
            raise Unsupported("with-target", type(target).__name__)
        assigned = sorted({n for st in _all_stmts(body_stmts) for lv in
                           (st.lvalues if isinstance(st, N.AssignmentStmt) else
                            [st.lvalue] if isinstance(st, N.OperatorAssignmentStmt) else
                            [st.index] if isinstance(st, N.ForStmt) else [])
                           for n in _bound_names(lv) + _changed_local(lv)
                           if n in self.locals and self.locals[n].kind != "fn"
                           # (a heap container changed in place is the same reference; rebound, a new one)
                           and (self.locals[n].kind != "cref" or n in _bound_names(lv))
                           and (target is None or n != target.name)} |
                          # a local container changed in place (`xs.append(v)`): a new value too
                          {c.callee.expr.name for st in _all_stmts(body_stmts) for x in _stmt_exprs(st)
                           for c in _walk_expr(x) if isinstance(c, N.CallExpr)
                           and isinstance(c.callee, N.MemberExpr) and isinstance(c.callee.expr, N.NameExpr)
                           and c.callee.name in MUTATING_METHODS and c.callee.expr.name in self.locals
                           and self.locals[c.callee.expr.name].kind in ("list", "dict")
                           and (target is None or c.callee.expr.name != target.name)})
        # Inside a try, an exception from the body must keep its assignments (Python's are the
        # function's own variables): the body saves them to a cell on its way out, restored here.
        keep = bool(assigned) and any(isinstance(st, N.TryStmt) and st.line < s.line <= (st.end_line or st.line)
                                      for st in _all_stmts(self.f.body.body))
        elem = cm.ty.args[0]
        state = "(" + ", ".join(ident(n) for n in assigned) + ")" if len(assigned) > 1 else \
            (ident(assigned[0]) if assigned else "()")
        state_ty = " × ".join(self.locals[n].lean() for n in assigned) if assigned else "Unit"
        saved_flow = getattr(self, "flow_ctx", None)
        self.flow_ctx = {"state": state, "depth": getattr(self, "loop_depth", 0)}
        saved_locals = dict(self.locals)
        if target is not None:
            self.locals[target.name] = elem
        try:
            body = self.block(body_stmts, d + (3 if keep else 2))
        finally:
            self.flow_ctx = saved_flow
            self.locals = saved_locals
        n = _fresh()
        r = f"__w{n}"
        x = f"__x{n}"
        ws = f"__ws{n}"
        lines = []
        if keep:
            lines.append(ind + f"let {ws} ← Py.newCell (Py.toValue ({state} : {state_ty}))")
            lines.append(ind + "try")
            ind0 = ind
            ind = ind + "  "
        lines.append(ind + f"let {r} ← Py.withGen {par(cm.code)} (fun ({x} : {elem.lean()}) => (do")
        lines += [ind + f"    let mut {ident(v)} := {ident(v)}" for v in assigned]
        if target is not None:
            lines.append(ind + f"    let mut {ident(target.name)} := {x}")
        if keep:
            lines.append(ind + "    try")
            lines += ["  " + ln if ln.startswith(ind0) else ln for ln in body]
            lines.append(ind + f"      return ((Py.Flow.next : Py.Flow {self.ret.lean()}), {state})")
            lines.append(ind + "    catch __we =>")
            lines.append(ind + f"      Py.cellSet {ws} (Py.toValue ({state} : {state_ty}))")
            lines.append(ind + "      throw __we")
            lines.append(ind + f"    : Py.M (Py.Flow {self.ret.lean()} × ({state_ty}))))")
        else:
            lines += body
            lines.append(ind + f"    return ((Py.Flow.next : Py.Flow {self.ret.lean()}), {state}) : "
                               f"Py.M (Py.Flow {self.ret.lean()} × ({state_ty}))))")
        for i, v in enumerate(assigned):
            lines.append(ind + f"{ident(v)} := {_tuple_proj(r + '.2', i, len(assigned)) if len(assigned) > 1 else r + '.2'}")
        in_loop = getattr(self, "loop_depth", 0) > getattr(self, "flow_ctx", None)["depth"] \
            if getattr(self, "flow_ctx", None) is not None else getattr(self, "loop_depth", 0) > 0
        outer = getattr(self, "flow_ctx", None)
        lines.append(ind + f"match {r}.1 with")
        if outer is not None:
            # (inside another such `with`: handed on as that body's own result)
            lines.append(ind + f"| .ret __v => return ((Py.Flow.ret __v : Py.Flow {self.ret.lean()}), {outer['state']})")
        else:
            lines.append(ind + "| .ret __v => return __v")
        if in_loop:
            lines += [ind + "| .brk => break", ind + "| .cont => continue"]
        elif outer is not None and getattr(self, "loop_depth", 0) == outer["depth"]:
            lines += [ind + f"| .brk => return (Py.Flow.brk, {outer['state']})",
                      ind + f"| .cont => return (Py.Flow.cont, {outer['state']})"]
        lines.append(ind + "| _ => pure ()")
        if keep:
            lines.append(ind0 + "catch __we =>")
            lines.append(ind0 + f"  let __st ← (Py.fromValue (← Py.cellGet {ws}) : Py.M ({state_ty}))")
            for i, v in enumerate(assigned):
                lines.append(ind0 + f"  {ident(v)} := {_tuple_proj('__st', i, len(assigned)) if len(assigned) > 1 else '__st'}")
            lines.append(ind0 + "  throw __we")
        return lines

    def gen_function(self, call: N.Expression) -> N.FuncDef | None:
        """The `@contextmanager` generator function a `with` item calls, or None."""
        if not isinstance(call, N.CallExpr):
            return None
        c = call.callee
        node = c.node if isinstance(c, (N.NameExpr, N.MemberExpr)) else None
        if node is None and isinstance(c, N.MemberExpr):
            recv = get_proper_type(self.tr.types.get(c.expr))
            if isinstance(recv, T.Instance):
                sym = recv.type.get(c.name)
                node = sym.node if sym else None
        if not isinstance(node, N.Decorator):
            return None
        if not any((getattr(dec, "fullname", "") or "") == "contextlib.contextmanager" for dec in node.decorators):
            return None
        return node.func if node.func.is_generator else None

    def drain_try(self, s: N.TryStmt, d: int) -> list[str] | None:
        """`try: while True: next(g)` / `except StopIteration as stop: …stop.value…`: g's items all
        taken (each `next`), then the handler with `stop.value` what g returned (Py.GenR.drain).
        Exceptions from g other than its end go on as they were."""
        body = s.body.body
        if len(body) != 1 or not isinstance(body[0], N.WhileStmt) or s.else_body or s.finally_body or \
                len(s.handlers) != 1 or len(s.types) != 1:
            return None
        loop = body[0]
        if not (isinstance(loop.expr, N.NameExpr) and loop.expr.fullname == "builtins.True") or loop.else_body or \
                len(loop.body.body) != 1 or not isinstance(loop.body.body[0], N.ExpressionStmt):
            return None
        call = loop.body.body[0].expr
        if not (isinstance(call, N.CallExpr) and isinstance(call.callee, N.NameExpr) and
                call.callee.fullname == "builtins.next" and len(call.args) == 1 and
                isinstance(call.args[0], N.NameExpr) and call.args[0].name in self.locals):
            return None
        g = call.args[0].name
        gt = self.locals[g]
        typ = s.types[0]
        if gt.kind != "gen" or len(gt.args) != 2 or not (isinstance(typ, N.NameExpr) and
                                                          typ.fullname == "builtins.StopIteration"):
            return None
        ind = "  " * d
        v = f"__sv{_fresh()}"
        var = s.vars[0]
        saved = dict(getattr(self, "stop_values", {}))
        if var is not None:
            self.__dict__.setdefault("stop_values", {})[var.name] = (v, gt.args[1])
        try:
            handler = self.block(s.handlers[0].body, d)
        finally:
            self.stop_values = saved
        return [ind + f"let {v} ← Py.GenR.drain {ident(g)}"] + handler

    def generator_result(self, t: T.Type, where: str) -> LTy | None:
        """What a `Generator[Y, S, R]` function returns, when R is not None."""
        p = get_proper_type(t)
        if isinstance(p, T.Instance) and p.type.fullname in ("typing.Generator", "collections.abc.Generator") \
                and len(p.args) == 3:
            r = get_proper_type(p.args[2])
            if not isinstance(r, T.NoneType):
                return self.tr.ty(p.args[2], where + " -> ")
        return None

    def generator_item(self, t: T.Type, where: str) -> LTy:
        """The item type of a generator function's `Iterator[T]` / `Iterable[T]` / `Generator[T, …]`."""
        p = get_proper_type(t)
        if isinstance(p, T.AnyType):
            return ANY  # an unannotated generator function: its items are dynamic values
        if isinstance(p, T.Instance) and p.type.fullname in (
                "typing.Iterator", "collections.abc.Iterator", "typing.Iterable", "collections.abc.Iterable",
                "typing.Generator", "collections.abc.Generator") and p.args:
            if p.type.fullname.endswith("Generator") and len(p.args) == 3:
                send = get_proper_type(p.args[1])
                if not isinstance(send, (T.NoneType, T.AnyType)):
                    raise Unsupported("generator-send", where)
            return self.tr.ty(p.args[0], where)
        raise Unsupported("generator-type", where)

    def yield_item(self, value: N.Expression | None, ind: str) -> list[str]:
        """`yield v`: the consumer takes `v`; when it is done (left its loop) the generator stops
        right there, its `finally` blocks running on the way out (GeneratorExit at the yield)."""
        assert self.gen_elem is not None
        v = self.expr_as(value, self.gen_elem) if value is not None else Tm("()", False, UNIT)
        vc = f"(← {v.code})" if v.mon else par(v.code)
        stop = "return .stopped __r" if self.gen_ret is not None else "return __r"
        return [ind + f"match ← __k {vc} __acc with",
                ind + f"  | .done __r => {stop}",
                ind + "  | .yield __r => __acc := __r"]

    # ---------------------------------------------------------------- locals
    def _promote_locals(self, stmts: list[N.Statement]) -> None:
        """A local container this function passes to a callee's in-out parameter lives on the heap
        for its whole life (Python's own model), so the callee's mutations, raise or not, are seen."""
        params = {a.variable.name for a in self.f.arguments}
        # (`**kwargs`: a dict made for the call, which nothing else holds: it may go on the heap)
        star2 = {a.variable.name for a in self.f.arguments if a.kind == N.ARG_STAR2}
        want: set[str] = set()

        def expr(e: N.Expression) -> None:
            if isinstance(e, N.CallExpr):
                callee = self.tr._callee(e)  # noqa: SLF001
                if callee is not None:
                    g, skip = callee
                    io = self.tr.inout_params(g)
                    gargs = self.tr.funcs[g].arguments[skip:]
                    for j, (a, k, nm) in enumerate(zip(e.args, e.arg_kinds, e.arg_names, strict=False)):
                        q = gargs[j].variable.name if k == N.ARG_POS and j < len(gargs) else nm
                        if q in io and isinstance(a, N.NameExpr) and a.name in self.locals and a.name not in params:
                            want.add(a.name)
            for child in _children(e):
                expr(child)

        mutators = {"append", "extend", "insert", "pop", "remove", "clear", "sort", "reverse"}

        def mutates(ss: list[N.Statement], name: str) -> bool:
            """The statements change the list `name` in place."""
            for st_ in _all_stmts(ss):
                for e in _stmt_exprs(st_):
                    for sub in _walk_expr(e):
                        if isinstance(sub, N.CallExpr) and isinstance(sub.callee, N.MemberExpr) and \
                                isinstance(sub.callee.expr, N.NameExpr) and sub.callee.expr.name == name and \
                                sub.callee.name in mutators:
                            return True
                lvs = st_.lvalues if isinstance(st_, N.AssignmentStmt) else \
                    [st_.lvalue] if isinstance(st_, N.OperatorAssignmentStmt) else \
                    [st_.expr] if isinstance(st_, N.DelStmt) else []
                for lv in lvs:
                    if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.NameExpr) and lv.base.name == name:
                        return True
                    if isinstance(st_, N.OperatorAssignmentStmt) and isinstance(lv, N.NameExpr) and lv.name == name:
                        return True
            return False

        def popped(e: N.Expression) -> None:
            """A local list or dict popped (`xs.pop(...)`): on the heap, where pop gives the item
            and changes the container in place, in any expression (Py.cPop)."""
            for sub in _walk_expr(e):
                if isinstance(sub, N.CallExpr) and isinstance(sub.callee, N.MemberExpr) and \
                        sub.callee.name in ("pop", "setdefault") and isinstance(sub.callee.expr, N.NameExpr) and \
                        sub.callee.expr.name in self.locals and \
                        (sub.callee.expr.name not in params or sub.callee.expr.name in star2) and \
                        self.locals[sub.callee.expr.name].kind in ("list", "dict"):
                    want.add(sub.callee.expr.name)

        def walk(ss: list[N.Statement]) -> None:
            for st_ in ss:
                for e_ in _stmt_exprs(st_):
                    popped(e_)
                # A list a `for` iterates while its body changes it: the loop reads it live through
                # its iterator (Builtins.lean), as CPython's list iterator does, so it is on the heap.
                if isinstance(st_, N.ForStmt) and isinstance(st_.expr, N.NameExpr) and \
                        st_.expr.name in self.locals and st_.expr.name not in params and \
                        self.locals[st_.expr.name].kind == "list" and mutates(st_.body.body, st_.expr.name):
                    want.add(st_.expr.name)
                for e in _stmt_exprs(st_):
                    expr(e)
                if isinstance(st_, N.AssignmentStmt):
                    for lv in st_.lvalues:
                        expr(lv)
                    # `x = obj.items`, then `x` changed in place: an alias of the field's object
                    # (Py.fieldRef), so the change is the object's, as in Python.
                    if len(st_.lvalues) == 1 and isinstance(st_.lvalues[0], N.NameExpr) and \
                            (n := st_.lvalues[0].name) in self.locals and n not in params and \
                            self.locals[n].kind in ("list", "dict") and self.locals[n].name != "tuple" and \
                            isinstance(st_.rvalue, N.MemberExpr) and _changed_in_place(stmts, n):
                        want.add(n)
                    # `x = c.setdefault(k, d)` / `x = c[k]` on a container on the heap, then `x`
                    # changed in place: an alias of the item (Py.cSetDefaultRef / cItemRef).
                    rv = st_.rvalue
                    holder = rv.callee.expr if isinstance(rv, N.CallExpr) and isinstance(rv.callee, N.MemberExpr) \
                        and rv.callee.name == "setdefault" else rv.base if isinstance(rv, N.IndexExpr) and \
                        not isinstance(rv.index, N.SliceExpr) else None
                    if len(st_.lvalues) == 1 and isinstance(st_.lvalues[0], N.NameExpr) and \
                            (n := st_.lvalues[0].name) in self.locals and n not in params and \
                            self.locals[n].kind in ("list", "dict") and self.locals[n].name != "tuple" and \
                            isinstance(holder, N.NameExpr) and _changed_in_place(stmts, n):
                        want.add(n)
                for blk in _sub_blocks(st_):
                    walk(blk.body)

        walk(stmts)
        # A container a nested function or lambda reads, changed in place (here or in it): one
        # object both see, as in Python, so it lives on the heap and the closure holds the reference.
        for body in _nested_bodies(stmts):
            seen = {x.name for st_ in _all_stmts(body) for e_ in _stmt_exprs(st_) for x in _walk_expr(e_)
                    if isinstance(x, N.NameExpr)} | \
                {lv.base.name for st_ in _all_stmts(body) if isinstance(st_, N.AssignmentStmt)
                 for lv in st_.lvalues if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.NameExpr)}
            for n in seen:
                if n in self.locals and n not in params and self.locals[n].kind in ("list", "dict") and \
                        self.locals[n].name != "tuple" and \
                        (_changed_in_place(stmts, n) or _changed_in_place(body, n)):
                    want.add(n)
        # `x = f(...)` where f returns references (alias_returns): x holds what f gives.
        for st_ in _all_stmts(stmts):
            if isinstance(st_, N.AssignmentStmt) and len(st_.lvalues) == 1 and \
                    isinstance(st_.lvalues[0], N.NameExpr) and st_.lvalues[0].name in self.locals and \
                    st_.lvalues[0].name not in params and self.alias_result(st_.rvalue):
                c = self.tr._callee(st_.rvalue)  # noqa: SLF001
                assert c is not None
                f_ = self.tr.funcs[c[0]]
                rt = self.tr.ret_ty(c[0], f_.type)  # type: ignore[arg-type]
                self.locals[st_.lvalues[0].name] = rt
                if rt.kind == "cref" and rt.pyname == "opt":
                    self.__dict__.setdefault("opt_crefs", set()).add(st_.lvalues[0].name)
        # `for step in steps` over references: the loop variable holds each reference.
        for st_ in _all_stmts(stmts):
            if isinstance(st_, N.ForStmt) and isinstance(st_.index, N.NameExpr) and \
                    isinstance(st_.expr, N.NameExpr) and st_.index.name in self.locals and \
                    st_.index.name not in params:
                lt = self.locals.get(st_.expr.name)
                if lt is not None and lt.kind == "list" and lt.args and lt.args[0].kind == "cref":
                    self.locals[st_.index.name] = lt.args[0]
        # Aliases by assignment (`found = item`, `known = found`): one object under several names.
        # A group any name of which is changed in place lives on the heap, every name holding the
        # same reference; a loop variable in it reads the container it loops over live.
        self.live_loop_vars: set[str] = set()
        loop_vars = {st_.index.name for st_ in _all_stmts(stmts)
                     if isinstance(st_, N.ForStmt) and isinstance(st_.index, N.NameExpr)}

        def container_like(n: str) -> bool:
            t = self.locals.get(n)
            if t is None:
                return n in loop_vars
            inner = t.args[0] if t.kind == "opt" else t
            return inner.kind in ("list", "dict") and inner.name != "tuple"

        def dynamic(n: str) -> bool:  # a dynamic local, which may hold a container
            return n in self.locals and self.locals[n].kind == "any"
        parent: dict[str, str] = {}

        def find(x: str) -> str:
            while parent.get(x, x) != x:
                x = parent[x]
            return x
        for st_ in _all_stmts(stmts):
            if isinstance(st_, N.AssignmentStmt) and len(st_.lvalues) == 1 and \
                    isinstance(st_.lvalues[0], N.NameExpr) and isinstance(st_.rvalue, N.NameExpr):
                a, b = st_.lvalues[0].name, st_.rvalue.name
                if a != b and a not in params and (container_like(a) or dynamic(a)) and \
                        (container_like(b) or dynamic(b)) and (container_like(a) or container_like(b)):
                    parent[find(a)] = find(b)
        groups: dict[str, set[str]] = {}
        for x in list(parent) + list(parent.values()):
            groups.setdefault(find(x), set()).add(x)
        self.ref_anys: set[str] = set()
        self.deep_crefs: set[str] = set()
        for g in groups.values():
            if not any(_changed_in_place(stmts, m) or m in want for m in g):
                continue
            # A dynamic name in the group (`child = node.get(k)`, then `node = child`): the
            # containers inside are reached through it, so each is its own object (Py.boxDeep).
            deep = any(dynamic(m) for m in g)
            for m in g:
                if dynamic(m):
                    self.ref_anys.add(m)
                elif m in self.locals and m not in params:
                    want.add(m)
                    if deep:
                        self.deep_crefs.add(m)
                elif m in loop_vars and m not in self.locals:
                    self.live_loop_vars.add(m)
        for n in want:
            t = self.locals[n]
            if t.kind == "opt" and t.args[0].kind in ("list", "dict") and t.args[0].name != "tuple":
                # `x: list | None`: on the heap when it is a list, `None` when it is None.
                self.__dict__.setdefault("opt_crefs", set()).add(n)
                t = t.args[0]
                cls = "builtins.dict" if t.kind == "dict" else ("builtins.set" if t.name == "set" else "builtins.list")
                self.locals[n] = LTy("cref", (t,), name=cls)
                continue
            if t.kind not in ("list", "dict"):
                raise Unsupported("inout-arg-type", t.lean())
            cls = "builtins.dict" if t.kind == "dict" else ("builtins.set" if t.name == "set" else "builtins.list")
            self.locals[n] = LTy("cref", (t,), name=cls)

    def outside_signature(self, f: N.FuncDef) -> T.CallableType | None:
        """The signature an unannotated method inherits from the outside base class that declares
        it (the stubs' `HTTPHandler.http_open(self, req: Request)`), when its parameters match."""
        owner = _owner(f)
        if owner is None or any(a.type_annotation is not None for a in f.arguments):
            return None
        for b in owner.mro[1:]:
            if b.fullname in self.tr.classes or f.name not in b.names:
                continue
            node = b.names[f.name].node
            fn = node.func if isinstance(node, N.Decorator) else node
            t = get_proper_type(fn.type) if isinstance(fn, N.FuncDef) and fn.type is not None else None
            if isinstance(t, T.CallableType) and len(t.arg_types) == len(f.arguments) and \
                    list(t.arg_kinds) == [a.kind for a in f.arguments]:
                return t.copy_modified(arg_names=[a.variable.name for a in f.arguments])
            return None
        return None

    def _collect_locals(self, stmts: list[N.Statement]) -> None:
        self.assigned: set[str] = set()  # needs `let mut`: rebound, or changed in place
        self.bound: set[str] = set()  # bound by an assignment: Python's own locals (scoping)
        # Locals assigned a tagged string (a str subclass's object, or a tagged_str function's result).
        tagged = self.tr.tagged_str()
        self.tagged_locals: set[str] = set()
        for st_ in _all_stmts(stmts):
            if isinstance(st_, N.AssignmentStmt) and len(st_.lvalues) == 1 and isinstance(st_.lvalues[0], N.NameExpr):
                rv = st_.rvalue
                p = get_proper_type(self.tr.types.get(rv))
                c = self.tr._callee(rv) if isinstance(rv, N.CallExpr) else None  # noqa: SLF001
                if (c is not None and c[0] in tagged) or (
                        isinstance(p, T.Instance) and p.type.fullname in self.tr.classes and
                        self.tr.is_strsub(self.tr.classes[p.type.fullname])):
                    self.tagged_locals.add(st_.lvalues[0].name)

        def visit_lv(lv: N.Expression) -> None:
            if isinstance(lv, N.NameExpr):
                self.assigned.add(lv.name)
                self.bound.add(lv.name)
                if lv.name not in self.locals:
                    if lv.node is None:
                        return  # in a block mypy finds unreachable (another platform's): never run
                    if not isinstance(lv.node, N.Var):
                        raise Unsupported("assign-non-var", lv.name)
                    if lv.node.fullname and "." in lv.node.fullname and lv.kind == N.GDEF:
                        if lv.node.fullname in self.tr.env_consts:
                            return  # module state, written to the world's globals (assign)
                        raise Unsupported("global-assign", lv.name)
                    # (no type: assigned only in code mypy finds unreachable, which runs as not
                    # modelled, `block`; the variable itself is then a dynamic value)
                    self.locals[lv.name] = self.tr.ty(lv.node.type, f"local {lv.name}") \
                        if lv.node.type is not None else ANY
                    if self.locals[lv.name].kind in ("str", "opt") and lv.name in self.tagged_locals:
                        self.locals[lv.name] = ANY  # it may hold a tagged string (tagged_str)
                    gp = get_proper_type(lv.node.type) if lv.node.type is not None else None
                    if isinstance(gp, T.Instance) and gp.type.fullname in ("typing.Generator",
                                                                            "collections.abc.Generator") \
                            and len(gp.args) == 3 and not isinstance(get_proper_type(gp.args[2]), T.NoneType):
                        # A local holding a generator that returns a value: the generator (Py.GenR).
                        self.locals[lv.name] = LTy("gen", (self.tr.ty(gp.args[0]), self.tr.ty(gp.args[2])))
            elif isinstance(lv, (N.TupleExpr, N.ListExpr)):
                for it in lv.items:
                    visit_lv(it)
            elif isinstance(lv, (N.MemberExpr, N.IndexExpr)):
                base = lv.expr if isinstance(lv, N.MemberExpr) else lv.base
                if isinstance(base, N.NameExpr):
                    self.assigned.add(base.name)

        def walk(ss: list[N.Statement]) -> None:
            for s in ss:
                if isinstance(s, N.AssignmentStmt):
                    for lv in s.lvalues:
                        visit_lv(lv)
                elif isinstance(s, N.OperatorAssignmentStmt):
                    visit_lv(s.lvalue)
                elif isinstance(s, (N.ForStmt, N.WhileStmt)):
                    walk(s.body.body)
                    if s.else_body:
                        walk(s.else_body.body)
                elif isinstance(s, N.IfStmt):
                    for b in s.body:
                        walk(b.body)
                    if s.else_body:
                        walk(s.else_body.body)
                elif isinstance(s, N.TryStmt):
                    walk(s.body.body)
                    for h in s.handlers:
                        walk(h.body)
                    if s.else_body:
                        walk(s.else_body.body)
                    if s.finally_body:
                        walk(s.finally_body.body)
                elif isinstance(s, N.WithStmt):
                    for tg in s.target:
                        if tg is not None:
                            visit_lv(tg)
                    walk(s.body.body)
                elif isinstance(s, N.ExpressionStmt):
                    e = s.expr
                    if isinstance(e, N.CallExpr) and isinstance(e.callee, N.MemberExpr) and \
                            e.callee.name in MUTATING_METHODS and isinstance(e.callee.expr, N.NameExpr):
                        self.assigned.add(e.callee.expr.name)
                elif isinstance(s, N.DelStmt) and isinstance(s.expr, N.IndexExpr) and \
                        isinstance(s.expr.base, N.NameExpr):
                    self.assigned.add(s.expr.base.name)

        walk(stmts)

    # ---------------------------------------------------------------- statements
    def terminates(self, stmts: list[N.Statement]) -> bool:
        if not stmts:
            return False
        last = stmts[-1]
        if isinstance(last, (N.ReturnStmt, N.RaiseStmt)):
            return True
        if isinstance(last, N.IfStmt):
            return all(self.terminates(b.body) for b in last.body) and last.else_body is not None \
                and self.terminates(last.else_body.body)
        return False

    def block(self, stmts: list[N.Statement], depth: int) -> list[str]:
        if self._dead(stmts):
            # Code the type checker finds unreachable (another platform's branch, a test it narrows
            # away): mypy gives it no types. Reaching it is not modelled (the example is set aside).
            return ["  " * depth + 'return (← Py.Value.castError "code the type checker finds unreachable" '
                    "Py.Value.none)"]
        out: list[str] = []
        for i, s in enumerate(stmts):
            if i and self._dead([s]) and self._dead(stmts[i:]):
                # (the rest is unreachable to mypy: after `if sys.platform != "win32": return …`)
                out.append("  " * depth + 'return (← Py.Value.castError "code the type checker finds '
                           'unreachable" Py.Value.none)')
                break
            out += self.stmt(s, depth)
        if not out:
            out.append("  " * depth + "pure ()")
        return out

    def _dead(self, stmts: list[N.Statement]) -> bool:
        """No expression in these statements has a type from mypy (and there is one): code it
        found unreachable and so never checked."""
        seen = False
        for st_ in _all_stmts(stmts):
            for e in _stmt_exprs(st_):
                for x in _walk_expr(e):
                    if id(x) in _GIVEN or isinstance(x, (N.StrExpr, N.IntExpr, N.FloatExpr, N.BytesExpr,
                                                         N.ComplexExpr, N.EllipsisExpr)):
                        continue
                    if isinstance(x, (N.NameExpr, N.MemberExpr)) and isinstance(
                            x.node, (N.MypyFile, N.TypeInfo, N.FuncDef, N.Decorator, N.OverloadedFuncDef)):
                        continue
                    if self.tr.types.get(x) is not None:
                        return False
                    seen = True
        return seen

    def stmt(self, s: N.Statement, d: int) -> list[str]:
        ind = "  " * d
        try:
            out = self._stmt(s, d, ind)
            if self.cells:
                out += self.cell_sync(s, ind)
            return out
        except Unsupported as e:
            if e.line is None:
                e.line = s.line
            raise

    def _stmt(self, s: N.Statement, d: int, ind: str) -> list[str]:
        if isinstance(s, N.PassStmt):
            return [ind + "pure ()"]
        if isinstance(s, N.ExpressionStmt):
            if isinstance(s.expr, (N.StrExpr, N.EllipsisExpr)):
                return []  # docstring
            if isinstance(s.expr, N.YieldExpr) and self.gen_elem is not None:
                return self.yield_item(s.expr.expr, ind)
            if isinstance(s.expr, N.YieldFromExpr) and self.gen_elem is not None:
                # `yield from g`: iterate g, yielding each item (no values are sent in src/).
                it = self.iterable(s.expr.expr, allow_gen=True)
                v = f"__y{_fresh()}"
                head = ind + f"for {v} in " + (f"(← {it.code})" if it.mon else par(it.code)) + " do"
                saved = dict(self.locals)
                self.locals[v] = it.ty.args[0]
                item = N.NameExpr(v)
                item.line = s.line
                _GIVEN[id(item)] = (item, Tm(v, False, it.ty.args[0]))  # (typed: mypy never saw it)
                try:
                    body = self.yield_item(item, ind + "  ")
                finally:
                    self.locals = saved
                return [head] + body
            if isinstance(s.expr, (N.YieldExpr, N.YieldFromExpr)):
                raise Unsupported("yield-outside-generator")
            sa = _setattr_self(s.expr)
            if sa is not None and getattr(self, "rebuild_self", None) == sa[0]:
                # `object.__setattr__(self, "f", v)` on a frozen record: the record, rebuilt.
                field_ty = next((t for n, t in self.tr.translate_type(self.f.info.fullname).fields
                                 if n == sa[1]), None)
                if field_ty is None:
                    raise Unsupported("setattr-unknown-field", sa[1])
                v = self.expr_as(sa[2], field_ty)
                me = ident(sa[0])
                return [ind + f"{me} := {{ {me} with {ident(sa[1])} := " +
                        (f"(← {v.code})" if v.mon else par(v.code)) + " }"]
            if isinstance(s.expr, N.CallExpr) and isinstance(s.expr.callee, N.MemberExpr) and \
                    s.expr.callee.name in MUTATING_METHODS and not self.outside_receiver(s.expr.callee.expr) and \
                    not self.src_object(s.expr.callee.expr) and \
                    not (isinstance(get_proper_type(self.tr.types.get(s.expr.callee.expr)), T.AnyType) and
                         not (isinstance(s.expr.callee.expr, N.NameExpr) and
                              self.locals.get(s.expr.callee.expr.name, ANY).kind in ("cref", "list", "dict"))):
                # (a receiver of type Any: its method by its class at run time, below)
                return self.mutating_call(s.expr, ind)
            t = self.expr(s.expr)
            return [ind + (f"let _ ← {t.code}" if t.mon else "pure ()")]
        flow = getattr(self, "flow_ctx", None)
        if flow is not None and isinstance(s, N.ReturnStmt):
            # In a `with` body run as the context manager's consumer: hand the result out.
            if s.expr is None:
                v = Tm("()" if self.ret.kind == "unit" else "none", False, self.ret)
            else:
                v = self.expr_as(s.expr, self.ret)
            vc = f"(← {v.code})" if v.mon else par(v.code)
            return [ind + f"return ((Py.Flow.ret {vc} : Py.Flow {self.ret.lean()}), {flow['state']})"]
        if flow is not None and isinstance(s, (N.BreakStmt, N.ContinueStmt)) and \
                getattr(self, "loop_depth", 0) == flow["depth"]:
            kind = "brk" if isinstance(s, N.BreakStmt) else "cont"
            return [ind + f"return (Py.Flow.{kind}, {flow['state']})"]
        if isinstance(s, N.ReturnStmt) and self.gen_elem is not None and self.gen_ret is not None:
            # `return v` in a generator: it finishes, `v` its StopIteration's value.
            if s.expr is None:
                v = Tm("none" if self.gen_ret.kind == "opt" else "()", False, self.gen_ret)
            else:
                v = self.expr_as(s.expr, self.gen_ret)
            return [ind + (f"return .finished __acc (← {v.code})" if v.mon else f"return .finished __acc {par(v.code)}")]
        if isinstance(s, N.ReturnStmt) and self.gen_elem is not None:
            if s.expr is not None and not (isinstance(s.expr, N.NameExpr) and s.expr.fullname == "builtins.None"):
                raise Unsupported("generator-return-value")
            return [ind + "return __acc"]
        if isinstance(s, N.ReturnStmt):
            if s.expr is None and getattr(self, "rebuild_self", None):
                return [ind + f"return {ident(self.rebuild_self)}"]
            if s.expr is None:
                return [ind + ("return ()" if self.ret.kind == "unit" else "return none")]
            if self.ret.kind == "cref" or (self.ret.kind == "list" and self.ret.args and
                                           self.ret.args[0].kind == "cref"):
                return [ind + f"return {self.ref_result(s.expr)}"]
            if self.ret.kind == "any" and self.f.fullname in self.tr.tagged_str():
                self.keep_tagged_expr = s.expr
            try:
                t = self.expr_as(s.expr, self.ret)
            finally:
                self.keep_tagged_expr = None
            return [ind + (f"return (← {t.code})" if t.mon else f"return {par(t.code)}")]
        if isinstance(s, N.AssignmentStmt) and isinstance(s.rvalue, N.TempNode) and s.type is not None:
            return []  # `x: T` alone: a declaration, nothing runs
        if isinstance(s, N.AssignmentStmt):
            if len(s.lvalues) != 1:
                raise Unsupported("chained-assign")
            return self.assign(s.lvalues[0], s.rvalue, ind)
        if isinstance(s, N.OperatorAssignmentStmt):
            lv = s.lvalue
            if isinstance(lv, N.MemberExpr) and (fc := self.field_container(lv)) is not None:
                # `obj.items += xs` (a list) and `obj.d |= e` (a dict, a set): in place, on the
                # field's object, as Python's `__iadd__`/`__ior__` do.
                ft = fc[1]
                m = {("+", "list"): "extend", ("|", "dict"): "update"}.get((s.op, "list" if ft.kind == "list" and
                                                                              ft.name != "set" else ft.kind))
                if m is None:
                    raise Unsupported("augassign-container", f"{s.op} on {ft.lean()}")
                r = self.field_op(lv, m, [s.rvalue])
                assert r is not None
                return [ind + f"let _ ← {r.code}"]
            if isinstance(lv, N.MemberExpr):
                cur = self.expr(lv)
                t = self.binop(s.op, cur, self.expr(s.rvalue), cur.ty)
                return self.set_attr(lv.expr, lv.name, self.coerce(t, cur.ty), ind)
            if not isinstance(lv, N.NameExpr):
                raise Unsupported("augassign-target", type(lv).__name__)
            if self.locals[lv.name].kind == "cell":
                # `n += 1` on a `nonlocal` cell: read it, the operator, written back.
                cur = self.expr(lv)
                if cur.ty.kind not in ("int", "float", "str"):
                    raise Unsupported("augassign-cell", cur.ty.lean())
                t = self.coerce(self.coerce(self.binop(s.op, cur, self.expr(s.rvalue), cur.ty), cur.ty), ANY)
                r = Tm(_flatten_mon(bind([t], lambda cs: f"Py.cellSet {cell_name(lv.name)} {par(cs[0])}", UNIT)),
                       True, UNIT)
                return [ind + f"let _ ← {r.code}"]
            if self.locals[lv.name].kind == "cref":
                # `xs += ys` on a list (and `d |= e` on a dict) changes the object in place.
                t = self.locals[lv.name].args[0]
                if s.op == "+" and t.kind == "list":
                    it = self.iterable(s.rvalue)
                    r = Tm(_flatten_mon(bind([it], lambda cs: f"Py.cExtend {ident(lv.name)} ({par(cs[0])}.map Py.toValue)",
                                             UNIT)), True, UNIT)
                    return [ind + f"let _ ← {r.code}"]
                if s.op == "|" and t.kind == "dict":
                    o = self.coerce(self.expr_as(s.rvalue, t), ANY)
                    r = Tm(_flatten_mon(bind([o], lambda cs: f"Py.cUpdate {ident(lv.name)} {par(cs[0])}", UNIT)), True, UNIT)
                    return [ind + f"let _ ← {r.code}"]
                raise Unsupported("cref-augassign", s.op)
            cur = Tm(ident(lv.name), False, self.locals[lv.name])
            t = self.binop(s.op, cur, self.expr(s.rvalue), self.locals[lv.name])
            t = self.coerce(t, self.locals[lv.name])
            return [ind + f"{ident(lv.name)} := " + (f"(← {t.code})" if t.mon else t.code)]
        if isinstance(s, N.IfStmt):
            return self.if_stmt(s, d)
        if isinstance(s, N.ForStmt):
            if s.else_body is not None:
                raise Unsupported("for-else")
            if s.is_async:
                raise Unsupported("generator/async")
            rev = isinstance(s.expr, N.CallExpr) and isinstance(s.expr.callee, N.NameExpr) and \
                s.expr.callee.fullname == "builtins.reversed" and len(s.expr.args) == 1 and \
                s.expr.arg_kinds == [N.ARG_POS]
            over = s.expr.args[0] if rev else s.expr  # type: ignore[union-attr]
            if isinstance(s.index, N.NameExpr) and (_changed_in_place(s.body.body, s.index.name) or
                                                    s.index.name in getattr(self, "live_loop_vars", set()) or
                                                    (self.ret.kind == "cref" and _returns_name(s.body.body,
                                                                                               s.index.name))) and \
                    (fc := self.field_container(over, acquire=True)) is not None and fc[1].kind == "list" and \
                    fc[1].args[0].kind in ("list", "dict") and fc[1].args[0].name != "tuple":
                # `for item in obj.items: item[k] = v`: each item is the object in the field's list
                # (an alias), read live through the list's iterator, as Python's loop does.
                ref, ft = fc
                elem = ft.args[0]
                cls = "builtins.dict" if elem.kind == "dict" else \
                    "builtins.set" if elem.name == "set" else "builtins.list"
                bound = _pattern_names(s.index)
                if any(n in self.locals and not self._only_loop_var(n) for n in bound):
                    raise Unsupported("loop-variable-also-assigned", ", ".join(bound))
                saved = dict(self.locals)
                self.locals[s.index.name] = LTy("cref", (elem,), name=cls)
                self.loop_depth = getattr(self, "loop_depth", 0) + 1
                try:
                    body = self.block(s.body.body, d + 1)
                finally:
                    self.locals = saved
                    self.loop_depth -= 1
                # (`reversed(obj.items)`: the list's reverse iterator, which reads it live too)
                start = f"(← Py.reversed (← {ref.code}))" if rev else f"(← Py.iter (← {ref.code}))"
                return [ind + f"for __item in Py.PyIter.mk {start} do",
                        ind + f"  let {ident(s.index.name)} := __item"] + body
            it = self.iterable(s.expr, allow_gen=True)
            lazy = isinstance(s.expr, N.GeneratorExpr) or (
                isinstance(s.expr, N.CallExpr) and isinstance(s.expr.callee, N.NameExpr) and
                s.expr.callee.fullname == "builtins.map")
            if lazy and it.mon and any(
                    isinstance(x, (N.BreakStmt, N.ReturnStmt, N.RaiseStmt)) for x in _all_stmts(s.body.body)):
                # The generator is built in full first; Python's stops where the loop leaves it.
                raise Unsupported("for-over-lazy-generator")
            if it.ty.kind == "gen" and not it.code.lstrip("(").startswith("Py.rangeOf") and \
                    "Py.rangeOf" not in it.code[:20]:
                self.res.gen_loop = True
            pat = self.pattern(s.index)
            head = ind + f"for {pat} in " + (f"(← {it.code})" if it.mon else par(it.code)) + " do"
            pre: list[str] = []
            if isinstance(s.expr, N.NameExpr) and self.locals.get(s.expr.name, UNIT).kind == "cref":
                # A container on the heap: Python's iterator protocol (iter, then next until
                # StopIteration), which reads the container live, so changes the body makes are seen.
                head = ind + f"for __item in Py.PyIter.mk (← Py.iter {ident(s.expr.name)}) do"
                pre = [ind + f"  let {pat} ← (Py.fromValue __item : Py.M {it.ty.args[0].lean()})"]
            # The loop variable is bound by Lean's ``for``, in the body only. Python's is the
            # function's own local, which keeps the last item after the loop (and its earlier value
            # when there was none): a name the function also uses outside the loop is that local,
            # assigned each pass.
            bound = _pattern_names(s.index)
            # Items from outside (`os.walk(root)`'s `dirnames`): containers made for this caller, which
            # it may change in place (the outside world's later answers are its own either way).
            outside_items = {n for n in bound if n != "_"} if self.outside_source(s.expr) else set()
            if self.outside_source(s.expr) or self.mtype(over).kind == "ext":
                self.__dict__.setdefault("outside_loop_vars", set()).update(bound)
            was_fresh = set(self.fresh_locals)
            self.fresh_locals |= outside_items
            if isinstance(s.index, N.NameExpr) and s.index.name in self.locals and \
                    self.locals[s.index.name].kind != "fn" and not pre and \
                    (self.locals[s.index.name].kind != "cref" or it.ty.args[0].kind == "cref"):
                v = s.index.name
                self.assigned.add(v)
                x = Tm("__it", False, it.ty.args[0])
                xv = self.coerce(x, self.locals[v])
                assign = ind + f"  {ident(v)} := " + (f"(← {xv.code})" if xv.mon else par(xv.code))
                self.loop_depth = getattr(self, "loop_depth", 0) + 1
                try:
                    body = self.block(s.body.body, d + 1)
                finally:
                    self.loop_depth -= 1
                head = ind + "for __it in " + (f"(← {it.code})" if it.mon else par(it.code)) + " do"
                return [head, assign] + body
            if any(n in self.locals for n in bound) and isinstance(s.index, (N.TupleExpr, N.ListExpr)) and \
                    all(isinstance(x, N.NameExpr) for x in s.index.items) and it.ty.args[0].kind == "tuple" and \
                    len(it.ty.args[0].args) == len(s.index.items) and not pre:
                # `for a, b in pairs` where some of the names are the function's own locals: each pass
                # assigns them (Python's loop variables are locals); the others are the loop's.
                et = it.ty.args[0]
                n_ = len(et.args)
                saved = dict(self.locals)
                lines = []
                for i, x in enumerate(s.index.items):
                    proj = _tuple_proj(f"(__it : {et.lean()})", i, n_)
                    if x.name == "_":
                        continue
                    if x.name in saved and saved[x.name].kind not in ("fn", "cref"):
                        self.assigned.add(x.name)
                        cv = self.coerce(Tm(proj, False, et.args[i]), saved[x.name])
                        lines.append(ind + f"  {ident(x.name)} := " + (f"(← {cv.code})" if cv.mon else par(cv.code)))
                    else:
                        self.locals[x.name] = et.args[i]
                        lines.append(ind + f"  let {ident(x.name)} := {proj}")
                self.loop_depth = getattr(self, "loop_depth", 0) + 1
                try:
                    body = self.block(s.body.body, d + 1)
                finally:
                    self.locals = {k: v for k, v in self.locals.items() if k in saved}
                    for k, v in saved.items():
                        self.locals[k] = v
                    self.loop_depth -= 1
                head = ind + "for __it in " + (f"(← {it.code})" if it.mon else par(it.code)) + " do"
                return [head] + lines + body
            if any(n in self.locals for n in bound):
                raise Unsupported("loop-variable-also-assigned", ", ".join(bound))
            saved = dict(self.locals)
            self._bind_pattern(s.index, it.ty.args[0])
            # (a loop variable the body changes in place: a mutable copy of the item, Lean's `for`
            # binding being immutable)
            pre += [ind + f"  let mut {ident(n)} := {ident(n)}" for n in sorted(outside_items)
                    if self.locals.get(n, ANY).kind in ("list", "dict") and _changed_in_place(s.body.body, n)]
            self.loop_depth = getattr(self, "loop_depth", 0) + 1
            try:
                body = self.block(s.body.body, d + 1)
            finally:
                self.locals = saved
                self.loop_depth -= 1
                self.fresh_locals = (self.fresh_locals - outside_items) | (was_fresh & outside_items)
            return [head] + pre + body
        if isinstance(s, N.WhileStmt):
            if s.else_body is not None:
                raise Unsupported("while-else")
            c = self.cond(s.expr)
            # A `while` is a loop over the endless iterable (Builtins.lean: a partial_fixpoint, so
            # proofs see each pass), its test first in each pass.
            test = f"(← {c.code})" if c.mon else par(c.code)
            self.loop_depth = getattr(self, "loop_depth", 0) + 1
            try:
                body = self.block(s.body.body, d + 1)
            finally:
                self.loop_depth -= 1
            return [ind + "for _ in Py.forever do", ind + f"  if !{test} then break"] + body
        if isinstance(s, N.BreakStmt):
            return [ind + "break"]
        if isinstance(s, N.ContinueStmt):
            return [ind + "continue"]
        if isinstance(s, N.RaiseStmt):
            return [ind + self.raise_code(s)]
        if isinstance(s, N.AssertStmt):
            c = self.cond(s.expr)
            msg = self.coerce(self.expr(s.msg), STR) if s.msg is not None else Tm('""', False, STR)
            r = bind([msg], lambda cs: cs[0], STR)
            raise_code = (f'Py.builtinRaise "AssertionError" (← {r.code})' if r.mon
                          else f'Py.builtinRaise "AssertionError" {par(r.code)}')
            cc = f"(← {c.code})" if c.mon else c.code
            return [ind + f"if !{par(cc)} then", ind + "  " + raise_code]
        if isinstance(s, N.TryStmt) and (dr := self.drain_try(s, d)) is not None:
            return dr
        if isinstance(s, N.TryStmt):
            return self.try_stmt(s, d)
        if isinstance(s, N.DelStmt) and isinstance(s.expr, N.IndexExpr) and isinstance(s.expr.base, N.IndexExpr) and \
                isinstance(s.expr.base.base, N.NameExpr) and s.expr.base.base.name in self.locals and \
                self.locals[s.expr.base.base.name].kind == "dict" and \
                self.locals[s.expr.base.base.name].args[1].kind == "any" and \
                not isinstance(s.expr.index, N.SliceExpr):
            # `del d[k1][k2]` on a dict this function holds alone, its items dynamic.
            name = s.expr.base.base.name
            self.check_fresh(name)
            dt = self.locals[name]
            k1 = self.coerce(self.expr(s.expr.base.index), dt.args[0])
            k2 = self.coerce(self.expr(s.expr.index), ANY)
            r = bind([k1, k2], lambda cs: f"(do let __in ← Py.Dict.getItem {ident(name)} {par(cs[0])} "
                     f"(Py.Value.pyRepr (Py.toValue {par(cs[0])})); "
                     f"let __new ← Py.Value.withoutItem __in {par(cs[1])}; "
                     f"pure ({ident(name)}.set {par(cs[0])} __new))", dt)
            return [ind + f"{ident(name)} := (← {_flatten_mon(r) if r.mon else r.code})"]
        if isinstance(s, N.DelStmt):
            if isinstance(s.expr, N.IndexExpr) and isinstance(s.expr.base, N.NameExpr) and \
                    self.locals.get(s.expr.base.name, ANY).kind == "cref":
                t = self.locals[s.expr.base.name].args[0]
                kt = t.args[0] if t.kind == "dict" else INT
                k = self.coerce(self.expr_as(s.expr.index, kt), ANY)
                r = Tm(_flatten_mon(bind([k], lambda cs: f"Py.cDelItem {ident(s.expr.base.name)} {par(cs[0])}", UNIT)),
                       True, UNIT)
                return [ind + f"let _ ← {r.code}"]
            if isinstance(s.expr, N.IndexExpr) and isinstance(s.expr.base, N.NameExpr):
                name = s.expr.base.name
                self.check_fresh(name)
                t = self.locals[name]
                k = self.expr(s.expr.index)
                if t.kind == "dict":
                    kk = self.coerce(k, t.args[0])
                    kv = f"__dk{_fresh()}"
                    return [ind + (f"let {kv} ← {kk.code}" if kk.mon else f"let {kv} := {par(kk.code)}"),
                            ind + f"if !({ident(name)}.contains {kv}) then",
                            ind + f'  Py.builtinRaise "KeyError" (Py.Value.pyRepr (Py.toValue {kv}))',
                            ind + f"{ident(name)} := {ident(name)}.erase {kv}"]
            if isinstance(s.expr, N.IndexExpr) and isinstance(s.expr.base, N.MemberExpr) and \
                    not isinstance(s.expr.index, N.SliceExpr) and \
                    (fc := self.field_container(s.expr.base)) is not None:
                # `del obj.items[k]`: on the field's object, in place.
                ref, ft = fc
                kt = ft.args[0] if ft.kind == "dict" else INT
                k = self.coerce(self.expr_as(s.expr.index, kt), ANY)
                r = Tm(_flatten_mon(bind([ref, k], lambda cs: f"Py.cDelItem {par(cs[0])} {par(cs[1])}", UNIT)),
                       True, UNIT)
                return [ind + f"let _ ← {r.code}"]
            if isinstance(s.expr, N.IndexExpr) and isinstance(s.expr.base, N.MemberExpr) and \
                    isinstance(s.expr.index, N.SliceExpr) and \
                    (fc := self.field_container(s.expr.base)) is not None:
                # `del obj.items[a:b]`: the object's contents replaced, in place (its items keep
                # their identity: plain values; a list of containers is refused).
                ref, ft = fc
                if needs_box(ft.args[0]):
                    raise Unsupported("del-slice-of-containers")
                ix = s.expr.index
                if ix.stride is not None:
                    raise Unsupported("slice-step")
                lo = self.coerce(self.expr(ix.begin_index), INT) if ix.begin_index is not None else None
                hi = self.coerce(self.expr(ix.end_index), INT) if ix.end_index is not None else None
                parts = [ref] + [x for x in (lo, hi) if x is not None]

                def build_del(cs: list[str]) -> str:
                    it = iter(cs[1:])
                    lc = f"(some {next(it)})" if lo is not None else "none"
                    hc = f"(some {next(it)})" if hi is not None else "none"
                    return (f"(do let __xs ← (Py.fromValue (← Py.deref {par(cs[0])}) : Py.M {ft.lean()}); "
                            f"Py.setContents {par(cs[0])} (Py.toValue (Py.List.delSlice __xs {lc} {hc})))")
                r = Tm(_flatten_mon(bind(parts, build_del, UNIT)), True, UNIT)
                return [ind + f"let _ ← {r.code}"]
            if isinstance(s.expr, N.IndexExpr) and isinstance(s.expr.base, N.MemberExpr):
                # A field no function holds an alias to: read, delete, write back (indistinguishable).
                holder = s.expr.base
                cur = self.expr(holder)
                ix = s.expr.index
                if cur.ty.kind == "list" and isinstance(ix, N.SliceExpr) and ix.stride is None:
                    lo = self.coerce(self.expr(ix.begin_index), INT) if ix.begin_index is not None else None
                    hi = self.coerce(self.expr(ix.end_index), INT) if ix.end_index is not None else None
                    parts = [cur] + [x for x in (lo, hi) if x is not None]

                    def build(cs: list[str]) -> str:
                        it = iter(cs[1:])
                        lc = f"(some {next(it)})" if lo is not None else "none"
                        hc = f"(some {next(it)})" if hi is not None else "none"
                        return f"(Py.List.delSlice {par(cs[0])} {lc} {hc})"
                    return self.set_attr(holder.expr, holder.name, bind(parts, build, cur.ty), ind)
                if cur.ty.kind == "list" and not isinstance(ix, N.SliceExpr):
                    i = self.coerce(self.expr(ix), INT)
                    new = Tm(_flatten_mon(bind([cur, i], lambda cs: f"Py.List.delAt {par(cs[0])} {par(cs[1])}",
                                               cur.ty)), True, cur.ty)
                    return self.set_attr(holder.expr, holder.name, new, ind)
                if cur.ty.kind == "dict" and not isinstance(ix, N.SliceExpr):
                    k = self.coerce(self.expr(ix), cur.ty.args[0])
                    new = Tm(_flatten_mon(bind([cur, k], lambda cs: f"(do if !({par(cs[0])}.contains {par(cs[1])}) "
                                               f'then Py.builtinRaise "KeyError" (Py.Value.pyRepr (Py.toValue {par(cs[1])})) '
                                               f'else pure ({par(cs[0])}.erase '
                                               f"{par(cs[1])}))", cur.ty)), True, cur.ty)
                    return self.set_attr(holder.expr, holder.name, new, ind)
            raise Unsupported("del")
        if isinstance(s, N.WithStmt):
            return self.with_stmt(s, d)
        if isinstance(s, N.FuncDef):
            return self.local_def(s, d)
        if isinstance(s, (N.Decorator, N.ClassDef)):
            raise Unsupported("nested-def")
        if isinstance(s, N.NonlocalDecl) and all(self.locals.get(n, UNIT).kind == "cell" for n in s.names):
            return []  # the names are the enclosing function's cells (assigned through them)
        if isinstance(s, N.GlobalDecl) and all(
                f"{self.res.module}.{n}" in self.tr.env_consts for n in s.names):
            return []  # module state: its assignments write the world's globals
        if isinstance(s, (N.GlobalDecl, N.NonlocalDecl)):
            raise Unsupported("global/nonlocal")
        if isinstance(s, (N.Import, N.ImportFrom)):
            # A local import binds names in the function's own scope (its `dir()`), each the
            # module (or the module's attribute) it names. A src/ module is already loaded when a
            # function runs, so the binding is a lookup mypy has resolved; an outside module is the
            # standard library or a declared dependency. Its names are recorded so the tests
            # install their stand-ins on that module itself (`target`), where the lookup finds them.
            if isinstance(s, N.Import):
                for mid, alias in s.ids:
                    if mid.split(".")[0] not in SRC_PACKAGES:
                        self.local_imports[alias or mid.split(".")[0]] = (mid if alias else mid.split(".")[0], None)
            elif s.relative == 0 and s.id.split(".")[0] not in SRC_PACKAGES:
                for name, alias in s.names:
                    self.local_imports[alias or name] = (s.id, name)
            return [ind + "pure ()"]
        if isinstance(s, N.ImportAll):
            raise Unsupported("local-import", "import *")
        if isinstance(s, N.MatchStmt):
            raise Unsupported("match")
        raise Unsupported("stmt:" + type(s).__name__)

    def pattern(self, e: N.Expression) -> str:
        if isinstance(e, N.NameExpr):
            return ident(e.name) if e.name != "_" else "_"
        if isinstance(e, (N.TupleExpr, N.ListExpr)):
            return "(" + ", ".join(self.pattern(i) for i in e.items) + ")"
        raise Unsupported("for-target", type(e).__name__)

    def assign(self, lv: N.Expression, rv: N.Expression, ind: str) -> list[str]:
        if isinstance(rv, N.YieldFromExpr) and self.gen_elem is not None and isinstance(lv, N.NameExpr):
            # `x = yield from g`: g's items go to this generator's consumer, one by one; when the
            # consumer stops, so do both; when g finishes, `x` is what it returned.
            g = self.expr(rv.expr)
            if g.ty.kind in ("any", "iter"):
                # A generator object (or any iterable) held as a value: its items to this generator's
                # consumer, each as the item type; then what it returned (Py.Value.iterGenR).
                self.res.needs_funcs = True
                stop = "return .stopped __r" if self.gen_ret is not None else "return __r"
                v = f"__yv{_fresh()}"
                got = self.coerce(Tm(v, False, ANY), self.locals.get(lv.name, ANY))
                gc = f"(← {g.code})" if g.mon else par(g.code)
                el = self.gen_elem.lean()
                return [ind + f"match ← (Py.Value.iterGenR {gc}).run (fun __y __a => do "
                              f"__k (← (Py.fromValue __y : Py.M {el})) __a) __acc with",
                        ind + f"  | .stopped __r => {stop}",
                        ind + f"  | .finished __r {v} =>",
                        ind + "    __acc := __r",
                        ind + f"    {ident(lv.name)} := " + (f"(← {got.code})" if got.mon else par(got.code))]
            if g.ty.kind != "gen" or len(g.ty.args) != 2:
                raise Unsupported("yield-from-value", g.ty.lean())
            if g.ty.args[0] != self.gen_elem and not _same_shape(g.ty.args[0], self.gen_elem):
                raise Unsupported("yield-from-items", g.ty.lean())
            stop = "return .stopped __r" if self.gen_ret is not None else "return __r"
            v = f"__yv{_fresh()}"
            got = self.coerce(Tm(v, False, g.ty.args[1]), self.locals.get(lv.name, g.ty.args[1]))
            gc = f"(← {g.code})" if g.mon else par(g.code)
            return [ind + f"match ← ({gc}).run __k __acc with",
                    ind + f"  | .stopped __r => {stop}",
                    ind + f"  | .finished __r {v} =>",
                    ind + "    __acc := __r",
                    ind + f"    {ident(lv.name)} := " + (f"(← {got.code})" if got.mon else par(got.code))]
        if isinstance(lv, N.NameExpr) and lv.kind == N.GDEF and isinstance(lv.node, N.Var) and \
                lv.node.fullname in self.tr.env_consts:
            # `global x; x = v`: the module's variable, in the world's globals.
            g = lv.node
            gt = self.tr.ty(g.type, g.fullname)
            v = self.coerce(self.expr_as(rv, gt), ANY)
            self.res.globals_written.add(g.fullname)
            w = bind([v], lambda cs: f"Py.writeGlobal {lean_str(g.fullname)} {par(cs[0])}", UNIT)
            return [ind + (f"let _ ← {_flatten_mon(w)}" if w.mon else w.code)]
        if isinstance(lv, N.NameExpr) and self.locals.get(lv.name, ANY).kind == "cell":
            # A `nonlocal` name assigned in a nested function: the enclosing function's cell.
            t = self.coerce(self.expr_as(rv, self.locals[lv.name].args[0]), ANY)
            r = Tm(_flatten_mon(bind([t], lambda cs: f"Py.cellSet {cell_name(lv.name)} {par(cs[0])}", UNIT)),
                   True, UNIT)
            return [ind + f"let _ ← {r.code}"]
        if isinstance(lv, N.NameExpr) and self.locals.get(lv.name, ANY).kind == "cref":
            # A heap container variable bound anew: a new object, unless it names one already there.
            if isinstance(rv, N.NameExpr) and self.locals.get(rv.name, ANY).kind == "cref":
                return [ind + f"{ident(lv.name)} := {ident(rv.name)}"]
            if (fc := self.field_container(rv, acquire=True)) is not None:
                return [ind + f"{ident(lv.name)} := (← {fc[0].code})"]  # the field's own object
            item = self.item_ref(rv)
            if item is not None:
                return [ind + f"{ident(lv.name)} := (← {item.code})"]  # the item's own object
            ct = self.locals[lv.name]
            if isinstance(rv, N.NameExpr) and self.locals.get(rv.name, ANY).kind == "cref":
                return [ind + f"{ident(lv.name)} := {ident(rv.name)}"]  # an alias: the same object
            if isinstance(rv, N.NameExpr) and rv.name in getattr(self, "ref_anys", set()):
                # `node = child`: the reference the dynamic name holds (it must hold one).
                return [ind + f"{ident(lv.name)} := (← Py.Value.asRef {ident(rv.name)})"]
            if lv.name in getattr(self, "deep_crefs", set()) and self._is_fresh_container(rv):
                t = self.coerce(self.expr_as(rv, ct.args[0]) if ct.args[0].kind != "any" else self.expr(rv), ANY)
                return [ind + f"{ident(lv.name)} := (← Py.boxDeep " + (f"(← {t.code})" if t.mon else par(t.code)) + ")"]
            if isinstance(rv, N.NameExpr) and rv.fullname == "builtins.None" and \
                    lv.name in getattr(self, "opt_crefs", set()):
                return [ind + f"{ident(lv.name)} := Py.Value.none"]
            if lv.name in getattr(self, "opt_crefs", set()):
                # (`x = f()` giving a fresh `list | None`: boxed when a list)
                if not self._is_fresh_container(rv) and not self.alias_result(rv):
                    raise Unsupported("cref-alias", lv.name)
                if self.alias_result(rv):
                    t = self.expr(rv)
                    return [ind + f"{ident(lv.name)} := " + (f"(← {t.code})" if t.mon else par(t.code))]
                t = self.coerce(self.expr_as(rv, opt(ct.args[0])), opt(ct.args[0]))
                tc = f"(← {t.code})" if t.mon else par(t.code)
                return [ind + f"{ident(lv.name)} := (← (match {tc} with | none => pure Py.Value.none "
                        f"| some __x => Py.box {lean_str(ct.name)} (Py.toValue __x)))"]
            if not self._is_fresh_container(rv):
                raise Unsupported("cref-alias", lv.name)
            t = self.coerce(self.expr_as(rv, ct.args[0]), ANY)
            code = f"(← Py.box {lean_str(ct.name)} (← {t.code}))" if t.mon else f"(← Py.box {lean_str(ct.name)} {par(t.code)})"
            return [ind + f"{ident(lv.name)} := {code}"]
        if isinstance(lv, N.NameExpr):
            if lv.name == "_":
                t = self.expr(rv)
                return [ind + (f"let _ ← {t.code}" if t.mon else "pure ()")]
            target = self.locals[lv.name]
            if lv.name in getattr(self, "ref_anys", set()) and self._is_fresh_container(rv):
                # (a dynamic name of an alias group given a new container: its own heap object)
                t = self.coerce(self.expr(rv), ANY)
                return [ind + f"{ident(lv.name)} := (← Py.boxDeep " + (f"(← {t.code})" if t.mon else par(t.code)) + ")"]
            if target.kind == "any" and lv.name in getattr(self, "tagged_locals", set()):
                self.keep_tagged_expr = rv
            try:
                t = self.expr_as(rv, target)
            finally:
                self.keep_tagged_expr = None
            if target.kind == "gen":
                # A generator held in a local (a value of `Type 1`, so not a mutable variable).
                return [ind + f"let {ident(lv.name)} := " + (f"(← {t.code})" if t.mon else t.code)]
            if self._is_fresh_container(rv):
                self.fresh_locals.add(lv.name)
            else:
                self.fresh_locals.discard(lv.name)
            return [ind + f"{ident(lv.name)} := " + (f"(← {t.code})" if t.mon else t.code)]
        if isinstance(lv, (N.TupleExpr, N.ListExpr)):
            t = self.expr(rv)
            v = f"__t{_fresh()}"
            out = [ind + (f"let {v} ← {t.code}" if t.mon else f"let {v} := {t.code}")]
            n = len(lv.items)
            if t.ty.kind in ("any", "list") and not any(isinstance(x, N.StarExpr) for x in lv.items):
                # A dynamic value, or a list: its items at run time, CPython's errors when their
                # number is not the targets'; each target then given its item.
                src = t if t.ty.kind == "any" else self.coerce(t, ANY)
                out = [ind + (f"let {v} ← Py.Value.unpack (← {src.code}) {n}" if src.mon
                              else f"let {v} ← Py.Value.unpack {par(src.code)} {n}")]
                for i, item in enumerate(lv.items):
                    given = N.NameExpr(f"__given{_fresh()}")
                    given.line = rv.line
                    _GIVEN[id(given)] = (given, Tm(f"({v}.getD {i} Py.Value.none)", False, ANY))
                    if isinstance(item, N.NameExpr) and item.name == "_":
                        continue
                    out += self.assign(item, given, ind)
                return out
            if t.ty.kind != "tuple" or len(t.ty.args) != len(lv.items):
                raise Unsupported("unpack-non-tuple", t.ty.kind)
            for i, item in enumerate(lv.items):
                proj = v + "".join([".2"] * i) + (".1" if i < n - 1 else "")
                if not isinstance(item, N.NameExpr):
                    # `obj.f, d[k] = …`: each target assigned its item, left to right, after the
                    # whole right side is evaluated (Reference 7.2).
                    given = N.NameExpr(f"__given{_fresh()}")  # stands for the item, already computed
                    given.line = rv.line
                    _GIVEN[id(given)] = (given, Tm(proj, False, t.ty.args[i]))
                    out += self.assign(item, given, ind)
                    continue
                if item.name == "_":
                    continue
                c = self.coerce(Tm(proj, False, t.ty.args[i]), self.locals[item.name])
                out.append(ind + f"{ident(item.name)} := {c.code}")
                self.fresh_locals.discard(item.name)
            return out
        if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.MemberExpr) and \
                not isinstance(lv.index, N.SliceExpr) and (fc := self.field_container(lv.base)) is not None:
            # `obj.items[k] = v`: on the field's object, in place. Python evaluates the value, then
            # the container, then the subscript, then stores.
            ref, ft = fc
            kt, vt = (ft.args[0], ft.args[1]) if ft.kind == "dict" else (INT, ft.args[0])
            v = self.boxed(self.expr_as(rv, vt), vt)
            k = self.coerce(self.expr_as(lv.index, kt), ANY)
            r = Tm(_flatten_mon(bind([v, ref, k], lambda cs: f"Py.cSetItem {par(cs[1])} {par(cs[2])} {par(cs[0])}",
                                     UNIT)), True, UNIT)
            return [ind + f"let _ ← {r.code}"]
        if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.MemberExpr):
            # A field no function holds an alias to: read, set, write back (indistinguishable).
            cur = self.expr(lv.base)
            if cur.ty.kind != "dict":
                # (a list's item set: in place, the field becomes shared)
                if not isinstance(lv.index, N.SliceExpr) and self.field_container(lv.base, acquire=True) is not None:
                    return self.assign(lv, rv, ind)
                raise Unsupported("setitem", cur.ty.kind)
            k = self.coerce(self.expr(lv.index), cur.ty.args[0])
            v = self.expr_as(rv, cur.ty.args[1])
            new = bind([cur, k, v], lambda cs: f"({par(cs[0])}.set {par(cs[1])} {par(cs[2])})", cur.ty)
            return self.set_attr(lv.base.expr, lv.base.name, new, ind)
        if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.NameExpr) and \
                isinstance(lv.base.node, N.Var) and lv.base.node.fullname in self.tr.env_consts:
            # `REGISTRY[key] = value` on a module's own dict: module state, written back. Python
            # evaluates the value, then the subscript, then stores.
            g = lv.base.node
            gt = self.tr.ty(g.type, g.fullname)
            if gt.kind != "dict" or isinstance(lv.index, N.SliceExpr):
                raise Unsupported("global-setitem", gt.lean())
            v = self.expr_as(rv, gt.args[1])
            k = self.coerce(self.expr(lv.index), gt.args[0])
            cur = self.const_ref(g)
            w = bind([v, k, cur], lambda cs: f"Py.writeGlobal {lean_str(g.fullname)} "
                     f"(Py.toValue (({par(cs[2])}.set {par(cs[1])} {par(cs[0])}) : {gt.lean()}))", UNIT)
            self.res.globals_written.add(g.fullname)
            return [ind + (f"let _ ← {_flatten_mon(w)}" if w.mon else w.code)]
        if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.NameExpr) and \
                self.locals.get(lv.base.name, ANY).kind == "cref":
            t = self.locals[lv.base.name].args[0]
            if isinstance(lv.index, N.SliceExpr):
                if t.kind != "list" or t.name in ("set", "tuple") or lv.index.stride is not None:
                    raise Unsupported("cref-slice-assign")
                # `xs[a:b] = it` on a heap list: the value (its items), then the bounds, then the store.
                it = self.iterable(rv)
                vals = bind([it], lambda cs: f"({par(cs[0])}.map Py.toValue)", lst(ANY)) if it.ty.args[0].kind != "any" \
                    else it
                if needs_box(t.args[0]):
                    vals = Tm(_flatten_mon(bind([vals], lambda cs: f"({par(cs[0])}.mapM (Py.boxAs {shape_of(t.args[0])}))",
                                                lst(ANY))), True, lst(ANY))
                bounds = [self.coerce(self.expr(x), opt(INT)) if x is not None else Tm("none", False, opt(INT))
                          for x in (lv.index.begin_index, lv.index.end_index)]
                r = bind([vals, *bounds], lambda cs: f"Py.cSetSlice {ident(lv.base.name)} {par(cs[1])} {par(cs[2])} "
                         f"{par(cs[0])}", UNIT)
                return [ind + f"let _ ← {_flatten_mon(r) if r.mon else r.code}"]
            kt, vt = (t.args[0], t.args[1]) if t.kind == "dict" else (INT, t.args[0])
            # Python evaluates the value, then the subscript, then stores.
            val = self.coerce(self.expr_as(rv, vt), ANY)
            k = self.coerce(self.expr_as(lv.index, kt), ANY)
            r = Tm(_flatten_mon(bind([val, k], lambda cs: f"Py.cSetItem {ident(lv.base.name)} {par(cs[1])} {par(cs[0])}",
                                     UNIT)), True, UNIT)
            return [ind + f"let _ ← {r.code}"]
        if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.NameExpr):
            name = lv.base.name
            self.check_fresh(name)
            t = self.locals[name]
            if t.kind == "dict":
                k = self.coerce(self.expr(lv.index), t.args[0])
                v = self.coerce(self.expr(rv), t.args[1])
                r = bind([k, v], lambda cs: f"{ident(name)}.set {par(cs[0])} {par(cs[1])}", t)
                return [ind + f"{ident(name)} := " + (f"(← {r.code})" if r.mon else r.code)]
            if t.kind == "opt" and t.args[0].kind == "dict":
                # `d[k] = v` on an `Optional[dict]` nothing else holds (narrowed by a test): set in
                # the dict; on None, CPython's TypeError. Value first, then the key.
                dt = t.args[0]
                v = self.coerce(self.expr(rv), dt.args[1])
                k = self.coerce(self.expr(lv.index), dt.args[0])
                r = Tm(_flatten_mon(bind([v, k], lambda cs: f"(match {ident(name)} with | some __d => "
                       f"pure (some (__d.set {par(cs[1])} {par(cs[0])})) | Option.none => Py.builtinRaise "
                       f"\"TypeError\" \"'NoneType' object does not support item assignment\" : Py.M {t.lean()})", t)),
                       True, t)
                return [ind + f"{ident(name)} := (← {r.code})"]
            if t.kind == "list" and t.name != "set" and not isinstance(lv.index, N.SliceExpr):
                # `xs[i] = v` on a list nothing else holds: the item replaced (Python evaluates the
                # value, then the index); CPython's IndexError out of range.
                v = self.coerce(self.expr(rv), t.args[0])
                i = self.coerce(self.expr(lv.index), INT)
                r = Tm(_flatten_mon(bind([v, i], lambda cs: f"Py.List.setAt {ident(name)} {par(cs[1])} {par(cs[0])}", t)),
                       True, t)
                return [ind + f"{ident(name)} := (← {r.code})"]
            if t.kind == "list" and t.name != "set" and isinstance(lv.index, N.SliceExpr) and \
                    lv.index.stride is None:
                # `xs[a:b] = it` on a list nothing else holds: the value first (its items as a list),
                # then the bounds; the slice replaced by the items (Py.List.setSlice).
                it = self.iterable(rv)
                if it.ty.args[0] != t.args[0]:
                    it = bind([it], lambda cs: f"({par(cs[0])}.map Py.toValue)", lst(ANY)) \
                        if t.args[0].kind == "any" else None
                    if it is None:
                        raise Unsupported("setitem", "slice of another type")
                bounds = [self.coerce(self.expr(x), opt(INT)) if x is not None else Tm("none", False, opt(INT))
                          for x in (lv.index.begin_index, lv.index.end_index)]
                r = bind([it, *bounds], lambda cs: f"Py.List.setSlice {ident(name)} {par(cs[1])} {par(cs[2])} "
                         f"{par(cs[0])}", t)
                return [ind + f"{ident(name)} := " + (f"(← {r.code})" if r.mon else r.code)]
            raise Unsupported("setitem", t.kind)
        if isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.IndexExpr) and \
                isinstance(lv.base.base, N.NameExpr) and lv.base.base.name in self.locals and \
                self.locals[lv.base.base.name].kind == "dict" and \
                self.locals[lv.base.base.name].args[1].kind == "any" and \
                not isinstance(lv.index, N.SliceExpr) and not isinstance(lv.base.index, N.SliceExpr):
            # `d[k1][k2] = v`, `d` a dict this function holds alone, its items dynamic: Python
            # evaluates v, then d[k1] (KeyError when absent), then k2, then stores into that item.
            name = lv.base.base.name
            self.check_fresh(name)
            dt = self.locals[name]
            v = self.coerce(self.expr(rv), ANY)
            k1 = self.coerce(self.expr(lv.base.index), dt.args[0])
            k2 = self.coerce(self.expr(lv.index), ANY)
            parts = [v, k1, k2]
            r = bind(parts, lambda cs: f"(do let __in ← Py.Dict.getItem {ident(name)} {par(cs[1])} "
                     f"(Py.Value.pyRepr (Py.toValue {par(cs[1])})); "
                     f"let __new ← Py.Value.withItem __in {par(cs[2])} {par(cs[0])}; "
                     f"pure ({ident(name)}.set {par(cs[1])} __new))", dt)
            code = r.code if not r.mon else f"(← {_flatten_mon(r)})"
            return [ind + f"{ident(name)} := (← {r.code})" if not r.mon else ind + f"{ident(name)} := {code}"]
        if isinstance(lv, N.MemberExpr):
            if isinstance(rv, N.NameExpr) and self.locals.get(rv.name, ANY).kind == "cref":
                # (a container this function holds by reference: the field keeps that object)
                return self.set_attr(lv.expr, lv.name, Tm(ident(rv.name), False, self.locals[rv.name]), ind)
            return self.set_attr(lv.expr, lv.name, self.expr_as(rv, self.mtype(lv)), ind)
        raise Unsupported("assign-target", type(lv).__name__)

    def _is_fresh_container(self, e: N.Expression) -> bool:
        return self.tr.fresh_expr(e)

    # ---------------------------------------------------------------- containers on the heap
    def field_container(self, holder: N.Expression, acquire: bool = False) -> tuple[Tm, LTy] | None:
        """`obj.attr` naming a list, dict or set field of a heap object that is shared (some
        function holds an alias to it): the container object itself (Py.fieldRef: boxed on first
        sharing), for an alias or an in-place change. `acquire`: this site takes an alias, which
        makes the field shared."""
        if not isinstance(holder, N.MemberExpr):
            return None
        try:
            base = self.expr(holder.expr)
        except Unsupported:
            return None
        if base.ty.kind != "ref":
            return None
        found = self.heap_field(base.ty.pyname, holder.name)
        if found is None or found[0].kind not in ("list", "dict") or found[0].name == "tuple":
            return None
        ft, dflt = found
        key = (base.ty.pyname, holder.name)
        if acquire and key not in self.tr.shared_fields:
            self.tr.shared_fields.add(key)
            self.tr.shared_grew = True
        if key not in self.tr.shared_fields:
            return None
        if dflt is not None:
            # A class-level default is one object every instance shares until it sets its own.
            raise Unsupported("shared-class-default", f"{base.ty.pyname}.{holder.name}")
        r = bind([base], lambda cs: f"Py.fieldRef {par(cs[0])} {lean_str(holder.name)} {shape_of(ft)}", ANY)
        return Tm(_flatten_mon(r), True, LTy("cref", (ft,), name="builtins.dict" if ft.kind == "dict" else
                                             "builtins.set" if ft.name == "set" else "builtins.list")), ft

    def field_op(self, holder: N.MemberExpr, m: str, args: list[N.Expression]) -> Tm | None:
        """`obj.attr.m(args)` on a container field: Python's method on the object, in place."""
        fc = self.field_container(holder)
        if fc is None:
            return None
        ref, ft = fc
        r = self.cref_op("__c", ft, m, args)
        rc = r.code if r.mon else f"pure {par(r.code)}"
        return Tm(f"(do let __c ← {ref.code}; {rc})", True, r.ty)

    def item_ref(self, rv: N.Expression) -> Tm | None:
        """`c.setdefault(k, d)` / `c[k]` on a container on the heap (a local or parameter held by
        reference): the item it holds as the object it is (an alias), boxed on first sharing."""
        if isinstance(rv, N.CallExpr) and isinstance(rv.callee, N.MemberExpr) and rv.callee.name == "setdefault" \
                and len(rv.args) == 2 and isinstance(rv.callee.expr, N.NameExpr):
            base, args = rv.callee.expr, rv.args
        elif isinstance(rv, N.IndexExpr) and isinstance(rv.base, N.NameExpr) and \
                not isinstance(rv.index, N.SliceExpr):
            base, args = rv.base, [rv.index]
        else:
            return None
        t = self.locals.get(base.name)
        if t is None or t.kind != "cref":
            return None
        ct = t.args[0]
        kt, vt = (ct.args[0], ct.args[1]) if ct.kind == "dict" else (INT, ct.args[0])
        k = self.coerce(self.expr_as(args[0], kt), ANY)
        c = ident(base.name)
        if len(args) == 2:
            d = self.boxed(self.expr_as(args[1], vt), vt)
            return Tm(_flatten_mon(bind([k, d], lambda cs: f"Py.cSetDefaultRef {c} {par(cs[0])} {par(cs[1])} "
                                        f"{shape_of(vt)}", ANY)), True, ANY)
        return Tm(_flatten_mon(bind([k], lambda cs: f"Py.cItemRef {c} {par(cs[0])} {shape_of(vt)}", ANY)), True, ANY)

    def snapshot(self, v: Tm) -> Tm:
        """A dynamic value that may hold heap containers, read out as plain values (Py.deref)."""
        return Tm(_flatten_mon(bind([v], lambda cs: f"Py.deref {par(cs[0])}", ANY)), True, ANY)

    def boxed(self, x: Tm, t: LTy) -> Tm:
        """`x` (of type `t`) as a value stored where Python shares it: its lists, sets and dicts
        heap containers — the same object when `x` is one already (an alias), else fresh ones."""
        if x.ty.kind == "cref":
            return Tm(x.code, x.mon, ANY)
        v = self.coerce(self.coerce(x, t), ANY)
        if not needs_box(t):
            return v
        return Tm(_flatten_mon(bind([v], lambda cs: f"Py.boxAs {shape_of(t)} {par(cs[0])}", ANY)), True, ANY)

    def cref_read(self, name: str) -> Tm:
        """A heap container's current contents, as its declared type (a snapshot, every level)."""
        t = self.locals[name].args[0]
        return Tm(f"(do let __v ← Py.deref {ident(name)}; (Py.fromValue __v : Py.M {t.lean()}))", True, t)

    def cref_mutation(self, name: str, m: str, args: list[N.Expression]) -> Tm:
        """`c.m(args)` on a heap container held in a local: Python's method, in place."""
        return self.cref_op(ident(name), self.locals[name].args[0], m, args)

    def cref_op(self, c: str, t: LTy, m: str, args: list[N.Expression]) -> Tm:
        """`c.m(args)` on the heap container `c` (Lean code naming the reference) of type `t`:
        Python's method, in place (Py.cAppend and the rest); what goes in is boxed to the
        element's shape, so a list put in a list is an object of its own, as in Python."""
        elem = t.args[0] if t.kind == "list" else None
        key, val = (t.args[0], t.args[1]) if t.kind == "dict" else (None, None)

        def v(a: N.Expression, ty: LTy | None) -> Tm:
            x = self.expr_as(a, ty) if ty is not None else self.expr(a)
            return self.boxed(x, ty) if ty is not None else self.coerce(x, ANY)

        def act(parts: list[Tm], build: Callable[[list[str]], str], ret: LTy = UNIT) -> Tm:
            return Tm(_flatten_mon(bind(parts, build, ret)), True, ret)

        if m == "append" and len(args) == 1 and elem:
            return act([v(args[0], elem)], lambda cs: f"Py.cAppend {c} {par(cs[0])}")
        if m == "add" and len(args) == 1 and elem:
            return act([v(args[0], elem)], lambda cs: f"Py.cAdd {c} {par(cs[0])}")
        if m == "discard" and len(args) == 1 and elem:
            return act([v(args[0], elem)], lambda cs: f"Py.cDiscard {c} {par(cs[0])}")
        if m == "remove" and len(args) == 1 and elem:
            return act([v(args[0], elem)], lambda cs: f"Py.cRemove {c} {par(cs[0])}")
        if m == "extend" and len(args) == 1 and elem:
            it = self.iterable(args[0])
            if needs_box(elem):
                return act([it], lambda cs: f"Py.cExtend {c} (← ({par(cs[0])}.mapM fun __x => "
                           f"Py.boxAs {shape_of(elem)} (Py.toValue __x)))")
            return act([it], lambda cs: f"Py.cExtend {c} ({par(cs[0])}.map Py.toValue)")
        if m == "insert" and len(args) == 2 and elem:
            i = self.expr_as(args[0], INT)
            return act([i, v(args[1], elem)], lambda cs: f"Py.cInsert {c} {par(cs[0])} {par(cs[1])}")
        if m == "clear" and not args:
            return Tm(f"Py.cClear {c}", True, UNIT)
        if m == "update" and len(args) == 1 and key:
            return act([v(args[0], t)], lambda cs: f"Py.cUpdate {c} {par(cs[0])}")
        if m == "pop" and t.kind == "list" and len(args) <= 1:
            parts = [self.expr_as(args[0], INT)] if args else []
            r = act(parts, lambda cs: f"Py.cPop {c} " + (f"(some (Py.Value.int {par(cs[0])}))" if cs else "Option.none"), ANY)
            return self.coerce(self.snapshot(r), elem)
        if m == "pop" and key and len(args) in (1, 2):
            # The result is the value's type, or wider by the default's (`pop(k, None)`).
            rty = val
            if len(args) == 2:
                dty = self.mtype(args[1])
                if not (dty == val or _same_shape(dty, val)):
                    rty = opt(val) if dty.kind == "unit" and val.kind not in ("any", "ext", "ref", "opt") else ANY
            parts = [v(args[0], key)] + ([v(args[1], val if rty == val else None)] if len(args) == 2 else [])
            r = act(parts, lambda cs: f"Py.cPop {c} (some {par(cs[0])})" + (f" (some {par(cs[1])})" if len(cs) > 1 else ""), ANY)
            return self.coerce(self.snapshot(r), rty)
        if m == "setdefault" and key and len(args) == 2:
            r = act([v(args[0], key), v(args[1], val)], lambda cs: f"Py.cSetDefault {c} {par(cs[0])} {par(cs[1])}", ANY)
            return self.coerce(self.snapshot(r), val)
        raise Unsupported("cref-method:" + m, t.lean())

    def outside_receiver(self, e: N.Expression) -> bool:
        """`e` is an object, not a container: one from outside src/ (rich's `Text`, a `deque`) or a
        src/ object (`self.clear()`). Its `append`, `clear` and the like are its own methods —
        outside calls or src/ methods — not changes to a container of the model."""
        try:
            return self.mtype(e).kind in ("ext", "ref", "user", "exc")
        except Unsupported:
            return False

    def check_fresh(self, name: str) -> None:
        if name not in self.fresh_locals:
            raise Unsupported("mutates-shared-container", name)

    def _only_loop_var(self, name: str) -> bool:
        """`name` is a local only as a loop variable (`item: dict[...]` declared, then each loop
        binding it): nothing reads it outside the loops that bind it."""
        loops = [st_ for st_ in _all_stmts(self.f.body.body)
                 if isinstance(st_, N.ForStmt) and isinstance(st_.index, N.NameExpr) and st_.index.name == name]
        inside = {id(x) for lp in loops for st_ in _all_stmts(lp.body.body) for e_ in _stmt_exprs(st_)
                  for x in _walk_expr(e_)} | {id(lp.index) for lp in loops}
        for st_ in _all_stmts(self.f.body.body):
            if isinstance(st_, N.AssignmentStmt) and isinstance(st_.rvalue, N.TempNode):
                continue  # the declaration
            if isinstance(st_, N.AssignmentStmt) and any(isinstance(lv, N.NameExpr) and lv.name == name
                                                         for lv in st_.lvalues):
                return False
            for e_ in _stmt_exprs(st_):
                for x in _walk_expr(e_):
                    if isinstance(x, N.NameExpr) and x.name == name and id(x) not in inside:
                        return False
        return True

    def ref_result(self, e: N.Expression) -> str:
        """What a function returning references (alias_returns) returns for `e`: the reference a
        name holds; None; an item an outside iterator gave, or a fresh container, on the heap now
        (nothing else in the model holds it); for a list of references, `list(field)` is the
        field's own items, `list(outside)` each item boxed, `a + b` both in order."""
        if isinstance(e, N.CallExpr) and isinstance(e.callee, (N.NameExpr, N.MemberExpr)) and \
                e.callee.fullname == "typing.cast" and len(e.args) == 2:
            return self.ref_result(e.args[1])  # (`cast(T, x)` is `x` itself)
        ret = self.ret
        if ret.kind == "cref":
            if isinstance(e, N.NameExpr) and e.fullname == "builtins.None":
                return "Py.Value.none"
            if isinstance(e, N.NameExpr) and self.locals.get(e.name, ANY).kind == "cref":
                return ident(e.name)
            if (isinstance(e, N.NameExpr) and e.name in getattr(self, "outside_loop_vars", set())) or \
                    self._is_fresh_container(e):
                t = self.coerce(self.expr(e), ret.args[0])
                v = self.coerce(t, ANY)
                return f"(← Py.boxAs {shape_of(ret.args[0])} {'(← ' + v.code + ')' if v.mon else par(v.code)})"
            raise Unsupported("alias-return", type(e).__name__)
        elem = ret.args[0].args[0]
        if isinstance(e, N.OpExpr) and e.op == "+":
            return f"({self.ref_result(e.left)} ++ {self.ref_result(e.right)})"
        if isinstance(e, N.CallExpr) and isinstance(e.callee, N.NameExpr) and e.callee.fullname == "builtins.list" \
                and len(e.args) == 1 and e.arg_kinds == [N.ARG_POS]:
            a = e.args[0]
            fc = self.field_container(a, acquire=True)
            if fc is not None:
                return f"(← Py.Value.listItems (← Py.contents (← {fc[0].code})))"
            t = self.expr(a)
            if t.ty.kind == "ext" or self.outside_source(a):
                # `list(outside)` as Python makes it (its iterator, then the length hint, then the
                # items: builtin_call), each item then on the heap.
                it = self.coerce(self.expr(e), lst(elem))
                ic = f"(← {it.code})" if it.mon else par(it.code)
                return (f"(← ({ic}).mapM (fun __x => Py.boxAs {shape_of(elem)} "
                        f"(Py.toValue (__x : {elem.lean()}))))")
        raise Unsupported("alias-return", type(e).__name__)

    def alias_result(self, e: N.Expression) -> bool:
        """`e` calls a function that returns a reference to a container (see alias_returns)."""
        if not isinstance(e, N.CallExpr):
            return False
        c = self.tr._callee(e)  # noqa: SLF001
        return c is not None and c[0] in self.tr.alias_returns()

    def outside_source(self, e: N.Expression) -> bool:
        """`e` is a call of an outside function (`os.walk(root)`), maybe through `enumerate`."""
        if not isinstance(e, N.CallExpr):
            return False
        c = e.callee
        if isinstance(c, N.NameExpr) and c.fullname == "builtins.enumerate" and e.args:
            return self.outside_source(e.args[0])
        fn = c.fullname if isinstance(c, (N.NameExpr, N.MemberExpr)) else None
        return bool(fn) and fn.split(".")[0] not in SRC_PACKAGES and not fn.startswith("builtins.")

    def src_object(self, e: N.Expression) -> bool:
        """`e` is an object of a src/ class (its `clear`, `update` … are its own methods)."""
        t = get_proper_type(self.tr.types.get(e))
        items = [get_proper_type(x) for x in t.items] if isinstance(t, T.UnionType) else [t]
        objs = [x for x in items if not isinstance(x, T.NoneType)]
        return bool(objs) and all(isinstance(x, T.Instance) and x.type.fullname in self.tr.classes for x in objs)

    def mutating_call(self, e: N.CallExpr, ind: str) -> list[str]:
        callee = e.callee
        assert isinstance(callee, N.MemberExpr)
        if isinstance(callee.expr, N.NameExpr) and isinstance(callee.expr.node, N.Var) and \
                callee.expr.node.fullname in self.tr.env_consts:
            # `_MANAGERS.add(self)` on a module's own container: module state, changed and written
            # back (the arguments first, then the current value, as Python reads it at the call).
            g = callee.expr.node
            cur = self.const_ref(g)
            new = self.container_update(cur, callee.name, [self.expr(a) for a in e.args])
            gt = cur.ty
            w = bind([new], lambda cs: f"Py.writeGlobal {lean_str(g.fullname)} "
                     f"(Py.toValue ({par(cs[0])} : {gt.lean()}))", UNIT)
            self.res.globals_written.add(g.fullname)
            return [ind + (f"let _ ← {_flatten_mon(w)}" if w.mon else w.code)]
        if isinstance(callee.expr, N.MemberExpr):
            # ``self.items.append(x)``: the field's container, changed in place (every alias sees it).
            r = self.field_op(callee.expr, callee.name, e.args)
            if r is not None:
                return [ind + f"let _ ← {r.code}"]
            # A field no function holds an alias to: read, change, write back (indistinguishable).
            # A change that cannot be written so is made in place: the field becomes shared.
            holder = callee.expr
            try:
                cur = self.expr(holder)
                new = self.container_update(cur, callee.name, [self.expr(a) for a in e.args])
                return self.set_attr(holder.expr, holder.name, new, ind)
            except Unsupported:
                if self.field_container(holder, acquire=True) is None:
                    raise
                r = self.field_op(holder, callee.name, e.args)
                assert r is not None
                return [ind + f"let _ ← {r.code}"]
        if isinstance(callee.expr, N.NameExpr) and self.locals.get(callee.expr.name, ANY).kind == "cref" and \
                callee.name == "update" and e.args and all(k == N.ARG_NAMED for k in e.arg_kinds):
            # `d.update(k=v, …)`: the values evaluated in order, then each key set in that order.
            c = ident(callee.expr.name)
            vt = self.locals[callee.expr.name].args[0]
            vals = [self.boxed(self.expr_as(a, vt.args[1]), vt.args[1]) if vt.kind == "dict" else
                    self.coerce(self.expr(a), ANY) for a in e.args]
            out = []
            names = []
            for v in vals:
                n = f"__kv{_fresh()}"
                names.append(n)
                out.append(ind + (f"let {n} ← {v.code}" if v.mon else f"let {n} := {par(v.code)}"))
            for n, k in zip(names, e.arg_names, strict=True):
                out.append(ind + f"let _ ← Py.cSetItem {c} (Py.Value.str {lean_str(k)}) {n}")
            return out
        if isinstance(callee.expr, N.NameExpr) and self.locals.get(callee.expr.name, ANY).kind == "cref":
            r = self.cref_mutation(callee.expr.name, callee.name, e.args)
            return [ind + f"let _ ← {r.code}"]
        if isinstance(callee.expr, N.IndexExpr) and isinstance(callee.expr.base, N.NameExpr) and \
                not isinstance(callee.expr.index, N.SliceExpr) and callee.name in MUTATING_METHODS:
            r = self.item_mutation(callee.expr.base.name, callee.expr.index, callee.name, e.args, ind)
            if r is not None:
                return r
        if not isinstance(callee.expr, N.NameExpr) or callee.expr.name not in self.locals:
            raise Unsupported("mutates-shared-container", callee.name)
        name = callee.expr.name
        self.check_fresh(name)
        t = self.locals[name]
        if callee.name == "sort" and t.kind == "list" and t.name != "set":
            # `xs.sort(key=…, reverse=…)` on a list nothing else holds: Python's keyed, stable
            # sort (the keys once each, in order; TypeError on keys with no order), kept in `xs`.
            call = N.CallExpr(callee.expr, [callee.expr] + list(e.args), [N.ARG_POS] + list(e.arg_kinds),
                              [None] + list(e.arg_names))
            r = self.keyed_order("sorted", call)
            return [ind + f"{ident(name)} := (← {r.code})"]
        args = [self.expr(a) for a in e.args]
        m = callee.name
        n = ident(name)
        if t.kind == "list" and m == "append" and len(args) == 1:
            a = self.coerce(args[0], t.args[0])
            r = bind([a], lambda cs: f"{n} ++ [{cs[0]}]", t)
        elif t.kind == "list" and m == "extend" and len(args) == 1:
            a = self.coerce(args[0], t)
            r = bind([a], lambda cs: f"{n} ++ {par(cs[0])}", t)
        elif t.kind == "list" and t.name == "set" and m == "add" and len(args) == 1:
            a = self.coerce(args[0], t.args[0])
            r = bind([a], lambda cs: f"(if {n}.contains {par(cs[0])} then {n} else {n} ++ [{cs[0]}])", t)
        elif t.kind == "dict" and m == "update" and len(args) == 1:
            a = self.coerce(args[0], t)
            r = bind([a], lambda cs: f"{n}.update {par(cs[0])}", t)
        elif t.kind == "list" and t.name == "set" and m == "update" and len(args) == 1:
            # `s.update(xs)`: each item not already in the set, in order.
            a = self.coerce(args[0], lst(t.args[0]))
            r = bind([a], lambda cs: f"(Py.dedup ({n} ++ {par(cs[0])}))", t)
        elif t.kind == "list" and t.name not in ("set", "tuple") and m == "insert" and len(args) == 2:
            # `xs.insert(i, x)`: clamped to the ends, as Python does (Py.List.pyInsert).
            i = self.coerce(args[0], INT)
            a = self.coerce(args[1], t.args[0])
            r = bind([i, a], lambda cs: f"(Py.List.pyInsert {n} {par(cs[0])} {par(cs[1])})", t)
        elif t.kind in ("list", "dict") and t.name != "tuple" and m == "clear" and not args:
            r = Tm("Py.Dict.empty" if t.kind == "dict" else "[]", False, t)
        else:
            raise Unsupported("method:" + m, t.kind)
        return [ind + f"{n} := " + (f"(← {r.code})" if r.mon else r.code)]

    def item_mutation(self, name: str, index: N.Expression, m: str, args: list[N.Expression],
                      ind: str) -> list[str] | None:
        """`xs[i].append(v)` (any change in place) on a local list nothing else holds whose items
        are each made fresh where they are added (`xs.append([m])`) and never bound to another
        name: no alias can see the item, so it is changed as a value (Py.List.updateAt)."""
        t = self.locals.get(name)
        if t is not None and t.kind == "cref" and t.args[0].kind == "list" and t.name == "builtins.list" and \
                t.args[0].args[0].kind in ("list", "dict") and t.args[0].args[0].name != "tuple" and \
                self.items_unaliased(name):
            # On the heap (captured by a nested function and changed there): the item updated in
            # place in the heap list, its arguments evaluated after the item is fetched.
            elem = t.args[0].args[0]
            i = self.expr_as(index, INT)
            new = self.container_update(Tm("__in", False, elem), m, [self.expr(a) for a in args])
            nv = self.coerce(new, ANY)
            body = nv.code if nv.mon else f"pure {par(nv.code)}"
            ic = f"(← {i.code})" if i.mon else par(i.code)
            return [ind + f"Py.cUpdateAt {ident(name)} {ic} (fun __iv => do let __in ← (Py.fromValue __iv : Py.M {elem.lean()}); "
                          f"{body})"]
        if t is None or t.kind != "list" or t.name in ("set", "tuple") or name not in self.fresh_locals:
            return None
        elem = t.args[0]
        if elem.kind not in ("list", "dict"):
            return None
        if not self.items_unaliased(name):
            return None
        i = self.expr_as(index, INT)
        new = self.container_update(Tm("__in", False, elem), m, [self.expr(a) for a in args])
        body = new.code if new.mon else f"pure {par(new.code)}"
        ic = f"(← {i.code})" if i.mon else par(i.code)
        return [ind + f"{ident(name)} := (← Py.List.updateAt {ident(name)} {ic} (fun __in => {body}))"]

    def items_unaliased(self, name: str) -> bool:
        """Every item of the local list `name` is a fresh container where it is added, and none
        is bound to a name, passed on, or iterated: only changed in place through `name[i]`."""
        def item_of(x: N.Expression) -> bool:
            return isinstance(x, N.IndexExpr) and isinstance(x.base, N.NameExpr) and x.base.name == name

        # (a nested function's view of an enclosing list: the whole enclosing function is checked)
        for st in _all_stmts(getattr(self, "outer_body", None) or self.f.body.body):
            if isinstance(st, N.ForStmt) and isinstance(st.expr, N.NameExpr) and st.expr.name == name:
                return False
            if isinstance(st, N.AssignmentStmt):
                if item_of(st.rvalue):
                    return False  # `x = xs[i]`: an alias of the item
                for lv in st.lvalues:
                    if isinstance(lv, N.NameExpr) and lv.name == name and \
                            not (isinstance(st.rvalue, N.ListExpr) and
                                 all(self._is_fresh_container(x) for x in st.rvalue.items)):
                        return False  # only `xs = []` (or `[[]]`: fresh items)
                    if item_of(lv) and not self._is_fresh_container(st.rvalue):
                        return False
            for x in _stmt_exprs(st):
                for n in _walk_expr(x):
                    if isinstance(n, N.CallExpr):
                        if any(item_of(a) for a in n.args):
                            return False  # an item passed on: the callee may keep it
                        if isinstance(n.callee, N.MemberExpr) and isinstance(n.callee.expr, N.NameExpr) and \
                                n.callee.expr.name == name:
                            mm = n.callee.name
                            if mm in ("append", "insert") and n.args and not self._is_fresh_container(n.args[-1]):
                                return False
                            if mm not in ("append", "insert"):
                                return False
                    if isinstance(n, (N.GeneratorExpr, N.ListComprehension)) and not self._no_iter_of(n, name) \
                            and not self._reads_items_only(n, name):
                        return False
                    if isinstance(n, (N.ListExpr, N.TupleExpr, N.DictExpr)) and any(
                            item_of(y) for y in _children(n)):
                        return False  # an item stored in another container
        return True

    @staticmethod
    def _reads_items_only(n: N.Expression, name: str) -> bool:
        """A comprehension over `name` that only reads its items: none becomes the result's item,
        none is passed to a call (`any(not seg for seg in segments)`)."""
        g = n.generator if isinstance(n, N.ListComprehension) else n
        vars_ = {v for sq, ix in zip(g.sequences, g.indices, strict=True)
                 if isinstance(sq, N.NameExpr) and sq.name == name for v in _pattern_names(ix)}
        if isinstance(g.left_expr, N.NameExpr) and g.left_expr.name in vars_:
            return False
        for x in _walk_expr(g):
            if isinstance(x, N.CallExpr) and any(isinstance(a, N.NameExpr) and a.name in vars_ for a in x.args):
                return False
            if isinstance(x, N.CallExpr) and isinstance(x.callee, N.MemberExpr) and \
                    isinstance(x.callee.expr, N.NameExpr) and x.callee.expr.name in vars_:
                return False  # (a method of the item: it might change it)
        return True

    @staticmethod
    def _no_iter_of(n: N.Expression, name: str) -> bool:
        g = n.generator if isinstance(n, N.ListComprehension) else n
        return not any(isinstance(sq, N.NameExpr) and sq.name == name for sq in g.sequences)

    def container_update(self, cur: Tm, m: str, args: list[Tm]) -> Tm:
        """The new value of a list/dict/set after ``cur.m(*args)``."""
        t = cur.ty
        if t.kind == "list" and m == "append" and len(args) == 1:
            a = self.coerce(args[0], t.args[0])
            return bind([cur, a], lambda cs: f"({cs[0]} ++ [{cs[1]}])", t)
        if t.kind == "list" and m == "extend" and len(args) == 1:
            a = self.coerce(args[0], t)
            return bind([cur, a], lambda cs: f"({cs[0]} ++ {par(cs[1])})", t)
        if t.kind == "list" and m == "clear" and not args:
            return bind([cur], lambda cs: "[]", t)
        if t.kind == "list" and t.name != "set" and m == "remove" and len(args) == 1:
            # The first item equal to it removed; CPython's ValueError when there is none.
            a = self.coerce(args[0], t.args[0])
            return Tm(_flatten_mon(bind([cur, a], lambda cs: f"Py.List.removeFirst {par(cs[0])} {par(cs[1])}", t)),
                      True, t)
        if t.kind == "list" and t.name == "set" and m == "add" and len(args) == 1:
            a = self.coerce(args[0], t.args[0])
            return bind([cur, a], lambda cs: f"(if {par(cs[0])}.contains {par(cs[1])} then {cs[0]} else {cs[0]} ++ [{cs[1]}])", t)
        if t.kind == "list" and t.name == "set" and m == "discard" and len(args) == 1:
            a = self.coerce(args[0], t.args[0])
            return bind([cur, a], lambda cs: f"({par(cs[0])}.filter (· != {par(cs[1])}))", t)
        if t.kind == "dict" and m == "update" and len(args) == 1:
            a = self.coerce(args[0], t)
            return bind([cur, a], lambda cs: f"({par(cs[0])}.update {par(cs[1])})", t)
        if t.kind == "dict" and m == "clear" and not args:
            return bind([cur], lambda cs: "Py.Dict.empty", t)
        if t.kind == "list" and t.name == "set" and m == "update" and len(args) == 1:
            a = self.coerce(args[0], lst(t.args[0]))
            return bind([cur, a], lambda cs: f"(Py.dedup ({cs[0]} ++ {par(cs[1])}))", t)
        raise Unsupported("method:" + m, t.kind)

    def if_stmt(self, s: N.IfStmt, d: int) -> list[str]:
        ind = "  " * d
        out: list[str] = []
        c = self.cond(s.expr[0])
        cc = f"(← {c.code})" if c.mon else c.code
        out.append(ind + f"if {cc} then")
        out += self.branch(s.body[0], d + 1)
        if s.else_body is not None and s.else_body.body:
            out.append(ind + "else")
            out += self.branch(s.else_body, d + 1)
        return out

    def branch(self, b: N.Block, d: int) -> list[str]:
        """A branch of an `if`; one mypy marks unreachable on this platform (`sys.platform`
        tests) is `Py.Value.platformDead`, its statements having no types to translate."""
        if b.is_unreachable:
            return ["  " * d + "Py.Value.platformDead"]
        return self.block(b.body, d)

    def with_stmt(self, s: N.WithStmt, d: int) -> list[str]:
        """``with cm as x: body`` for an outside context manager: ``__enter__``, the body, and
        ``__exit__`` told the class of any exception, which its truthy answer suppresses."""
        if s.is_async:
            raise Unsupported("generator/async")
        if len(s.expr) > 1:
            inner = N.WithStmt(s.expr[1:], s.target[1:], s.body)
            inner.line = s.line
            body_stmts: list[N.Statement] = [inner]
        else:
            body_stmts = s.body.body
        ind = "  " * d
        c0 = s.expr[0]
        if isinstance(c0, N.CallExpr) and isinstance(c0.callee, (N.NameExpr, N.MemberExpr)) and \
                c0.callee.fullname == "contextlib.suppress" and s.target[0] is None and \
                all(k == N.ARG_POS for k in c0.arg_kinds) and c0.args and \
                all(isinstance(a, (N.NameExpr, N.MemberExpr)) and isinstance(a.node, N.TypeInfo) for a in c0.args):
            # `with suppress(E1, …): body` is, by its definition in contextlib,
            # `try: body` / `except (E1, …): pass`.
            body = N.Block(body_stmts)
            handler = N.Block([N.PassStmt()])
            types = c0.args[0] if len(c0.args) == 1 else N.TupleExpr(list(c0.args))
            t = N.TryStmt(body, [None], [types], [handler], None, None)
            t.line = s.line
            return self.try_stmt(t, d)
        cm = self.expr(s.expr[0])
        if cm.ty.kind == "gen":
            return self.with_gen(s, cm, body_stmts, d)
        if cm.ty.kind == "any":
            return self.with_dyn(s, cm, body_stmts, d)
        if cm.ty.kind != "ext":
            raise Unsupported("with-src-object", cm.ty.lean())
        cls = cm.ty.name
        n = _fresh()
        cmv, ev = f"__cm{n}", f"__e{n}"
        out = [ind + (f"let {cmv} ← {cm.code}" if cm.mon else f"let {cmv} := {cm.code}")]
        target = s.target[0]
        entered = self.ext(f"{cls}.__enter__", "method", [Tm(cmv, False, cm.ty)],
                           self.mtype(target) if target is not None else ANY)
        if target is not None:
            if not isinstance(target, N.NameExpr):
                raise Unsupported("with-target", type(target).__name__)
            want = self.locals[target.name]
            got = self.coerce(entered, want)
            out.append(ind + f"{ident(target.name)} := (← {got.code})")
        else:
            out.append(ind + f"let _ ← {entered.code}")
        tok = f"__tok{n}"
        out.append(ind + f"let {tok} ← Py.token")
        # One `try … catch … finally`: `finally` runs after `catch` too, and the token says whether
        # `__exit__` already ran there.
        out.append(ind + "try")
        out += self.block(body_stmts, d + 1)
        out.append(ind + "  pure ()")  # a `try … catch` ending the body must not take this `catch`
        out.append(ind + f"catch {ev} =>")
        out.append(ind + f"  Py.markExited {tok}")
        exit_exc = self.ext(f"{cls}.__exit__", "method",
                            [Tm(cmv, False, cm.ty), Tm(f"(Py.Value.str {ev}.cls)", False, ANY)], ANY)
        out.append(ind + f"  if !(Py.truthy (← {exit_exc.code})) then")
        out.append(ind + f"    throw {ev}")
        out.append(ind + "finally")
        exit_ok = self.ext(f"{cls}.__exit__", "method", [Tm(cmv, False, cm.ty), Tm("Py.Value.none", False, ANY)], ANY)
        out.append(ind + f"  if !(← Py.exitedQ {tok}) then")
        out.append(ind + f"    let _ ← {exit_ok.code}")
        return out

    def with_dyn(self, s: N.WithStmt, cm: Tm, body_stmts: list[N.Statement], d: int) -> list[str]:
        """``with cm as x`` for a dynamic value: as for an outside context manager, by the
        object's own class (Builtins.lean, Py.withEnter / Py.withExit)."""
        ind = "  " * d
        n = _fresh()
        cmv, ev, tok = f"__cm{n}", f"__e{n}", f"__tok{n}"
        out = [ind + (f"let {cmv} ← {cm.code}" if cm.mon else f"let {cmv} := {cm.code}")]
        target = s.target[0]
        if target is not None:
            if not isinstance(target, N.NameExpr):
                raise Unsupported("with-target", type(target).__name__)
            got = self.coerce(Tm(f"Py.withEnter {cmv}", True, ANY), self.locals[target.name])
            out.append(ind + f"{ident(target.name)} := (← {got.code})")
        else:
            out.append(ind + f"let _ ← Py.withEnter {cmv}")
        out.append(ind + f"let {tok} ← Py.token")
        out.append(ind + "try")
        out += self.block(body_stmts, d + 1)
        out.append(ind + "  pure ()")
        out.append(ind + f"catch {ev} =>")
        out.append(ind + f"  Py.markExited {tok}")
        out.append(ind + f"  if !(Py.truthy (← Py.withExit {cmv} (Py.Value.str {ev}.cls))) then")
        out.append(ind + f"    throw {ev}")
        out.append(ind + "finally")
        out.append(ind + f"  if !(← Py.exitedQ {tok}) then")
        out.append(ind + f"    let _ ← Py.withExit {cmv} Py.Value.none")
        return out

    def try_stmt(self, s: N.TryStmt, d: int) -> list[str]:
        ind = "  " * d
        if s.else_body is not None:
            raise Unsupported("try-else")  # desugared before translation (desugar.py)
        if s.finally_body is not None:
            # try/finally (Reference 8.4): the finally block runs however the try block is left
            # (normally, by an exception, or by return/break/continue) and an exception it raises
            # replaces the pending one: Lean's tryFinally, the same rule. A finally block that
            # itself returns, breaks or continues would discard a pending exception: refused.
            fin_block = s.finally_body
            fin = fin_block.body
            if any(isinstance(x, (N.ReturnStmt, N.BreakStmt, N.ContinueStmt)) for x in _all_stmts(fin)):
                raise Unsupported("finally-jumps")
            if s.types:
                # try/except/finally: one Lean `try … catch … finally` (tryFinally around tryCatch:
                # the handlers, then the finally block, as Python runs them).
                s.finally_body = None
                try:
                    head = self.try_stmt(s, d)
                finally:
                    s.finally_body = fin_block
                return head + [ind + "finally"] + self.block(fin, d + 1)
            # The body ends with `pure ()`, so a `try … catch` at its end cannot take this `finally`
            # (Lean's parser would attach it to the inner one).
            inner = self.block(s.body.body, d + 1) + [ind + "  pure ()"]
            return [ind + "try"] + inner + [ind + "finally"] + self.block(fin, d + 1)
        ev = f"__e{_fresh()}"
        out = [ind + "try"]
        frame: list[tuple[str, list[str]]] = []
        for typ in s.types:
            names = [] if typ is None else typ.items if isinstance(typ, N.TupleExpr) else [typ]
            if typ is None:
                frame.append(("Exception", ["Exception", "BaseException"]))
            for nm in names:
                if isinstance(nm, (N.NameExpr, N.MemberExpr)) and isinstance(nm.node, N.TypeInfo):
                    frame.append((nm.node.fullname, [b.name for b in nm.node.mro if b.fullname != "builtins.object"]))
        self.handlers.append(frame)
        try:
            out += self.block(s.body.body, d + 1)
        finally:
            self.handlers.pop()
        out.append(ind + f"catch {ev} =>")
        first = True
        for typ, var, body in zip(s.types, s.vars, s.handlers, strict=False):
            if typ is None:
                test = "true"
            else:
                names = typ.items if isinstance(typ, N.TupleExpr) else [typ]
                tests = []
                for nm in names:
                    if not isinstance(nm, (N.NameExpr, N.MemberExpr)) or not isinstance(nm.node, N.TypeInfo):
                        raise Unsupported("except-type")
                    tests.append(f'{ev}.isa {lean_str(nm.node.name)}')
                test = " || ".join(tests)
            kw = "if" if first else "else if"
            first = False
            out.append(ind + f"  {kw} {test} then")
            if var is not None:
                self.exc_var.append(var.name)
                self.locals[var.name] = EXC
                out.append(ind + f"    let {ident(var.name)} := {ev}")
            self.exc_stack = getattr(self, "exc_stack", []) + [ev]
            out += self.block(body.body, d + 2)
            self.exc_stack.pop()
            if var is not None:
                self.exc_var.pop()
                self.locals.pop(var.name, None)
        out.append(ind + "  else")
        out.append(ind + f"    throw {ev}")
        return out

    def raise_code(self, s: N.RaiseStmt) -> str:
        if s.expr is None:
            stack = getattr(self, "exc_stack", [])
            if not stack:
                raise Unsupported("bare-raise")
            return f"throw {stack[-1]}"
        e = s.expr
        if isinstance(e, N.NameExpr) and e.name in self.exc_var:
            return f"throw {ident(e.name)}"
        info = None
        if isinstance(e, N.CallExpr) and isinstance(e.callee, (N.NameExpr, N.MemberExpr)) and \
                isinstance(e.callee.node, N.TypeInfo):
            info = e.callee.node
        elif isinstance(e, (N.NameExpr, N.MemberExpr)) and isinstance(e.node, N.TypeInfo):
            info = e.node
        if info is None:
            v = self.expr(e)  # an exception held in a variable, a parameter, an attribute
            if v.ty.kind != "exc":
                raise Unsupported("raise-expr", v.ty.lean())
            return f"throw (← {v.code})" if v.mon else f"throw {par(v.code)}"
        call = e if isinstance(e, N.CallExpr) else None
        if info.fullname in self.tr.classes and self.tr.is_heap(info):
            # Built on the heap, then raised (Py.raiseObj): the form DR-033's proofs reason about.
            return self.raise_object(info, call, self.mro_code(info), "Py.raiseObj")
        if info.fullname == "builtins.StopIteration" and self.gen_elem is not None and not any(
                c in ("StopIteration", "Exception", "BaseException") for frame in self.handlers for c, _ in frame):
            # A StopIteration leaving a generator's body is CPython's RuntimeError (PEP 479), raised
            # from it (its arguments still evaluated first).
            return self.exc_build(info, call, lambda m, a: 'Py.raise "RuntimeError" '
                                  '["RuntimeError", "Exception", "BaseException"] '
                                  '"generator raised StopIteration" (some [Py.Value.str "generator raised StopIteration"])')
        if info.fullname.startswith("builtins.") or info.fullname in self.tr.classes:
            return self.exc_build(info, call, lambda m, a: f"Py.raise {lean_str(info.name)} "
                                  f"{self.mro_code(info)} {m} (some {a})")
        raise Unsupported("raise-unknown", info.fullname)

    def exc_build(self, info: N.TypeInfo, call: N.CallExpr | None, finish: Callable[[str, str], str]) -> str:
        """`E(args)` for an exception class without its own `__init__`: each argument evaluated
        once, in order; then `str(e)` and `e.args` as CPython's `BaseException` makes them (no
        argument, ""; one, its `str`, a KeyError's its `repr`; more, the `repr` of the tuple),
        given to `finish` (Lean code for the message and the argument list) — an `M` action."""
        args = call.args if call is not None else []
        if call is not None and any(k != N.ARG_POS for k in call.arg_kinds):
            raise Unsupported("raise-kwargs")
        steps: list[str] = []
        names: list[str] = []
        typed: list[Tm] = []
        for k, a in enumerate(args):
            t = self.expr(a)
            v = f"__x{k}"
            steps.append(f"let {v} ← {t.code}" if t.mon else f"let {v} := {par(t.code)}")
            names.append(v)
            typed.append(Tm(v, False, t.ty))
        vals = "[" + ", ".join(self.coerce(t, ANY).code for t in typed) + "]"
        if not typed:
            msg = Tm('""', False, STR)
        elif len(typed) > 1:
            msg = Tm(f"(Py.Value.pyRepr (Py.Value.tuple {vals}))", False, STR)
        elif any(b.fullname == "builtins.KeyError" for b in info.mro):
            msg = Tm(f"(Py.Value.pyRepr {par(self.coerce(typed[0], ANY).code)})", False, STR)
        else:
            msg = self.to_str(typed[0])
        steps.append(f"let __m ← {msg.code}" if msg.mon else f"let __m := {par(msg.code)}")
        steps.append(finish("__m", vals))
        return "(do " + "; ".join(steps) + ")"

    @staticmethod
    def mro_code(info: N.TypeInfo) -> str:
        return "[" + ", ".join(lean_str(b.name) for b in info.mro if b.fullname != "builtins.object") + "]"

    def exc_value(self, info: N.TypeInfo, call: N.CallExpr | None) -> Tm:
        """`E(args)`, an exception object as a value (`Py.Exc`): its class's MRO by name and its
        message; for a `src/` class with its own `__init__`, the object on the heap besides."""
        mro_code = self.mro_code(info)
        ty = LTy("exc", name=info.fullname)
        if info.fullname in self.tr.classes and self.tr.is_heap(info):
            return Tm(self.raise_object(info, call, mro_code, "Py.excOfObj"), True, ty)
        if info.fullname.startswith("builtins.") or info.fullname in self.tr.classes:
            code = self.exc_build(info, call, lambda m, a: f"pure ({{ cls := {lean_str(info.name)}, "
                                  f"mro := {mro_code}, msg := {m}, args := some {a} }} : Py.Exc)")
            return Tm(code, True, ty)
        raise Unsupported("raise-unknown", info.fullname)

    def raise_object(self, info: N.TypeInfo, call: N.CallExpr | None, mro_code: str, finish: str) -> str:
        """``raise E(args)`` for an exception class with its own ``__init__``: the object on the heap
        (``args`` set from the call, as ``BaseException.__new__`` does), then ``__init__``."""
        self.res.uses_types.add(info.fullname)
        pos: list[Tm] = []
        named: dict[str, Tm] = {}
        for a, k, nm in zip(call.args if call else [], call.arg_kinds if call else [],
                            call.arg_names if call else [], strict=True):
            if k == N.ARG_POS:
                pos.append(self.expr(a))
            elif k == N.ARG_NAMED:
                named[nm] = self.expr(a)
            else:
                raise Unsupported("raise-star-args")
        steps = [f"let __o ← Py.alloc {lean_str(info.fullname)}"]
        bound: list[Tm] = []
        for i, t in enumerate(pos):
            v = f"__a{i}"
            steps.append(f"let {v} ← {t.code}" if t.mon else f"let {v} := {t.code}")
            bound.append(Tm(v, False, t.ty))
        nbound: dict[str, Tm] = {}
        for i, (nm, t) in enumerate(named.items()):
            v = f"__k{i}"
            steps.append(f"let {v} ← {t.code}" if t.mon else f"let {v} := {t.code}")
            nbound[nm] = Tm(v, False, t.ty)
        args_val = "[" + ", ".join(self.coerce(b, ANY).code for b in bound) + "]"
        steps.append(f"Py.setAttr __o \"args\" (Py.Value.tuple {args_val})")
        init = info.get("__init__")
        if init is not None and isinstance(init.node, N.FuncDef) and init.node.fullname in self.tr.funcs:
            obj = Tm("__o", False, ref_ty(info.fullname))
            call_tm = self.call_function(init.node.fullname, [obj] + bound, [], call or init.node,
                                         bound=True, coerce_result=False, named_pre=nbound)
            steps.append(f"let _ ← {call_tm.code}")
        # `Py.raiseObj` never returns, so the statement takes the type its place needs; `Py.excOfObj`
        # gives the object as an exception value.
        steps.append(f"{finish} {lean_str(info.name)} {mro_code} __o")
        return "(do " + "; ".join(steps) + ")"

    # ---------------------------------------------------------------- expressions
    # ---------------------------------------------------------------- the data model
    def has_instance(self, t: LTy, _seen: frozenset[str] = frozenset()) -> bool:
        """Whether values of ``t`` have a ``Py.PyObject`` instance (spec/PyExtracted/Object.lean):
        the builtins, dynamic values, containers of such, and ``src/`` records and enums (whose
        instance is generated; using one makes it a dependency, checked by the closure)."""
        k = t.kind
        if k in ("str", "int", "bool", "float", "bytes", "unit", "any", "ext", "ref", "exc"):
            return True
        if k == "opt":
            return self.has_instance(t.args[0], _seen)
        if k == "list":
            return t.name != "set" and self.has_instance(t.args[0], _seen)
        if k == "tuple":
            return len(t.args) == 2 and all(self.has_instance(a, _seen) for a in t.args)
        if k == "dict":
            return all(self.has_instance(a, _seen) for a in t.args)
        if k == "user" and t.pyname in self.tr.classes:
            if t.pyname in _seen:
                return False  # a recursive record: no instance generated for it
            info = self.tr.classes[t.pyname]
            if self.tr.is_exception(info) or not (info.is_enum or self.tr.is_record(info)):
                return False
            seen = _seen | {t.pyname}
            if not all(self.has_instance(ft, seen) for _, ft in (self.tr.translate_type(t.pyname).fields or [])):
                return False
            self.res.uses_instances.add(t.pyname)
            return True
        return False

    def dunder(self, fn: str, args: list[Tm], ret: LTy) -> Tm:
        """A call through the class: ``Py.__repr__ x``, ``Py.__eq__ a b``, ``Py.len x``…"""
        return Tm(_flatten_mon(bind(args, lambda cs: f"{fn} " + " ".join(par(c) for c in cs), ret)), True, ret)

    def cond(self, e: N.Expression) -> Tm:
        if isinstance(e, N.OpExpr) and e.op in ("and", "or"):
            # As a condition only truthiness matters: each operand tested in turn, short-circuiting
            # as Python does (the value `a or b` would have is not needed).
            a = self.cond(e.left)
            b = self.cond(e.right)
            op = "&&" if e.op == "and" else "||"
            if not b.mon:
                return bind([a], lambda cs: f"({par(cs[0])} {op} {par(b.code)})", BOOL)
            ac = f"(← {a.code})" if a.mon else par(a.code)
            if e.op == "and":
                return Tm(f"(do if {ac} then {b.code} else pure false)", True, BOOL)
            return Tm(f"(do if {ac} then pure true else {b.code})", True, BOOL)
        if isinstance(e, N.UnaryExpr) and e.op == "not":
            c = self.cond(e.expr)
            return bind([c], lambda cs: f"(!{par(cs[0])})", BOOL)
        return self.cond_of(self.expr(e))

    def cond_of(self, t: Tm) -> Tm:
        """Python's truthiness: ``Py.__bool__`` through the value's class."""
        if t.ty.kind == "bool":
            return t
        if self.has_instance(t.ty):
            return self.dunder("Py.__bool__", [t], BOOL)
        return bind([t], lambda cs: f"Py.truthy {par(cs[0])}", BOOL)

    def str_call(self, t: Tm) -> Tm:
        """``str(x)``: ``Py.__str__`` through the value's class."""
        if t.ty.kind in ("str", "any", "ext", "exc"):
            return self.to_str(t)  # a str is itself; dynamic and outside values have their own
        if self.has_instance(t.ty):
            return self.dunder("Py.__str__", [t], STR)
        return self.to_str(t)

    def repr_call(self, t: Tm) -> Tm:
        """``repr(x)``: ``Py.__repr__`` through the value's class."""
        if t.ty.kind == "ext":
            return self.ext(f"{t.ty.name}.__repr__", "method", [t], STR)
        if self.has_instance(t.ty):
            return self.dunder("Py.__repr__", [t], STR)
        raise Unsupported("repr-of", t.ty.lean())

    def to_str(self, t: Tm) -> Tm:
        if t.ty.kind == "str":
            return t
        if t.ty.kind == "any":
            # A dynamic value may be an outside object, whose ``str`` is its own ``__str__``.
            return Tm(_flatten_mon(bind([t], lambda cs: f"Py.Value.strM {par(cs[0])}", STR)), True, STR)
        if t.ty.kind == "ext":
            return self.ext(f"{t.ty.name}.__str__", "method", [t], STR)
        if t.ty.kind == "exc":
            return bind([t], lambda cs: f"{par(cs[0])}.msg", STR)
        if t.ty.kind in ("int", "bool", "unit", "bytes") or (t.ty.kind == "opt" and t.ty.args[0].kind in ("str", "int", "bool")):
            return bind([t], lambda cs: f"Py.PyStr.str {par(cs[0])}", STR)
        if t.ty.kind == "user":
            info = self.tr.classes.get(t.ty.pyname)
            if info is not None and info.is_enum and any(b.fullname == "builtins.str" for b in info.mro):
                return bind([t], lambda cs: f"{par(cs[0])}.value", STR)
        if self.has_instance(t.ty) and not (t.ty.kind == "user" and self.tr.classes[t.ty.pyname].is_enum):
            # `format(x, "")` is `str(x)` for everything but enums with a mixed-in type, whose
            # `__format__` differs between Python versions.
            return self.dunder("Py.__str__", [t], STR)
        raise Unsupported("str-of", t.ty.lean())

    def iterable(self, e: N.Expression, allow_gen: bool = False) -> Tm:
        if isinstance(e, N.CallExpr) and isinstance(e.callee, N.NameExpr) and e.callee.fullname == "builtins.iter" \
                and len(e.args) == 2 and all(k == N.ARG_POS for k in e.arg_kinds):
            # `iter(f, sentinel)`: f() for each item until it gives the sentinel (Py.iterCall), lazily.
            self.res.needs_funcs = True
            f = self.coerce(self.expr(e.args[0]), ANY)
            sv = self.coerce(self.expr(e.args[1]), ANY)
            el = self.iter_elem(e)
            if f.mon or sv.mon:
                fc = f"(← {f.code})" if f.mon else par(f.code)
                sc = f"(← {sv.code})" if sv.mon else par(sv.code)
                g = Tm(f"(Py.Gen.after (do pure ({fc}, {sc})) (fun __p => Py.iterCall __p.1 __p.2))", False,
                       LTy("gen", (ANY,)))
            else:
                g = Tm(f"(Py.iterCall {par(f.code)} {par(sv.code)})", False, LTy("gen", (ANY,)))
            gc = g.code
            if el.kind != "any":
                g = Tm(f"(Py.Gen.mapM (fun __v => (Py.fromValue __v : Py.M {el.lean()})) {g.code if not g.mon else '(← ' + gc + ')'})",
                       g.mon, LTy("gen", (el,)))
            if allow_gen:
                return g
            return Tm(f"(Py.Gen.toList {g.code if not g.mon else '(← ' + _flatten_mon(g) + ')'})", True, lst(el))
        if allow_gen and isinstance(e, N.CallExpr) and isinstance(e.callee, N.NameExpr) and \
                e.callee.fullname == "builtins.range" and 1 <= len(e.args) <= 3 and \
                all(k == N.ARG_POS for k in e.arg_kinds):
            # A `for` over range(...): Python's lazy range (Builtins.lean, Py.Range), one value at a
            # time; nothing is built, so an early exit over a huge range costs one step.
            ints = [self.expr_as(a, INT) for a in e.args]

            def lazy(cs: list[str]) -> str:
                start, stop, step = ("0", cs[0], "1") if len(cs) == 1 else \
                    (cs[0], cs[1], "1") if len(cs) == 2 else cs
                return f"Py.rangeOf {par(start)} {par(stop)} {par(step)}"
            return Tm(_flatten_mon(bind(ints, lazy, LTy("gen", (INT,)))), True, LTy("gen", (INT,)))
        if isinstance(e, N.CallExpr) and isinstance(e.callee, N.NameExpr) and e.callee.fullname == "builtins.range" \
                and len(e.args) == 3 and all(k == N.ARG_POS for k in e.arg_kinds):
            # Iterated directly, a range is the values it takes (its arguments evaluated once).
            ints = [self.expr_as(a, INT) for a in e.args]
            def build(cs: list[str]) -> str:
                start, stop, step = ("0", cs[0], "1") if len(cs) == 1 else (cs[0], cs[1], "1") if len(cs) == 2 else cs
                return f"Py.rangeStep {par(start)} {par(stop)} {par(step)}"
            return Tm(_flatten_mon(bind(ints, build, lst(INT))), True, lst(INT))
        t = self.expr(e)
        if t.ty.kind == "gen":
            # A generator, iterated by a `for` through its ForIn instance; other consumers say how.
            if not allow_gen:
                raise Unsupported("generator-consumer")
            if len(t.ty.args) == 2:
                return Tm(f"(Py.GenR.toGen {par(t.code)})", False, LTy("gen", t.ty.args[:1]))
            return Tm(t.code, False, LTy("gen", t.ty.args))
        if t.ty.kind == "iter":
            self.res.needs_funcs = True
            el = t.ty.args[0]
            if allow_gen:
                # Lazily: a generator object runs as the loop takes its items (Py.genObjRun).
                g = Tm(f"(Py.Gen.after {par(t.code)} (fun __x => Py.Value.iterGen __x))" if t.mon else
                       f"(Py.Value.iterGen {par(t.code)})", False, LTy("gen", (ANY,)))
                if el.kind == "any":
                    return g
                return Tm(f"(Py.Gen.mapM (fun __v => (Py.fromValue __v : Py.M {el.lean()})) {g.code if not g.mon else '(← ' + g.code + ')'})",
                          g.mon, LTy("gen", (el,)))
            return self.coerce(t, lst(el))
        if t.ty.kind == "list":
            return t
        if t.ty.kind == "dict":
            return bind([t], lambda cs: f"{par(cs[0])}.keys", lst(t.ty.args[0]))
        if t.ty.kind == "str":
            return bind([t], lambda cs: f"({par(cs[0])}.toList.map String.singleton)", lst(STR))
        if t.ty.kind == "bytes":
            # Iterating bytes gives each byte as an int.
            return bind([t], lambda cs: f"({par(cs[0])}.data.map (fun (__b : UInt8) => (__b.toNat : Int)))", lst(INT))
        if t.ty.kind == "any":
            return Tm(_flatten_mon(bind([t], lambda cs: f"Py.Value.iter {par(cs[0])}", lst(ANY))), True, lst(ANY))
        if t.ty.kind == "ext":
            elem = self.iter_elem(e)
            return self.ext(f"{t.ty.name}.__iter__", "method", [t], lst(elem))
        if t.ty.kind == "tuple" and len(set(t.ty.args)) == 1:
            n = len(t.ty.args)
            return bind([t], lambda cs: _tuple_to_list(cs[0], n), lst(t.ty.args[0]))
        if t.ty.kind == "ref" and t.ty.pyname in self.tr.classes:
            # A src/ object: its class's `__iter__` (a generator method here), run as the loop goes.
            info = self.tr.classes[t.ty.pyname]
            sym = info.get("__iter__")
            f = sym.node.func if sym is not None and isinstance(sym.node, N.Decorator) else \
                (sym.node if sym is not None else None)
            if isinstance(f, N.FuncDef) and f.is_generator and f.fullname in self.tr.funcs and \
                    not self.tr.overridden(info, "__iter__") and isinstance(f.type, T.CallableType):
                elem = self.generator_item(f.type.ret_type, f.fullname)
                self.res.calls.add(f.fullname)
                g = f"(Py.Gen.after {t.code} (fun __o => {lean_name(f.fullname)} __o))" if t.mon else \
                    f"({lean_name(f.fullname)} {par(t.code)})"
                if self.generator_result(f.type.ret_type, f.fullname) is not None:
                    g = f"(Py.GenR.toGen {g})"
                if allow_gen:
                    return Tm(g, False, LTy("gen", (elem,)))
                return Tm(f"(Py.Gen.toList {g})", True, lst(elem))
        if t.ty.kind == "tuple":
            # Items of different types: each as a value, in order.
            n = len(t.ty.args)
            tl = t.ty.lean()
            return bind([t], lambda cs: "[" + ", ".join(
                f"(Py.toValue {_tuple_proj(f'({cs[0]} : {tl})', i, n)})" for i in range(n)) + "]", lst(ANY))
        raise Unsupported("iterate", t.ty.lean())

    def expr_as(self, e: N.Expression, want: LTy) -> Tm:
        """Translate ``e`` where a ``want`` is expected (a tuple literal can be a list)."""
        if isinstance(e, N.TupleExpr) and want.kind == "list":
            items = [self.expr_as(i, want.args[0]) for i in e.items]
            return bind(items, lambda cs: "[" + ", ".join(cs) + "]", want)
        return self.coerce(self.expr(e), want)

    def iter_elem(self, e: N.Expression) -> LTy:
        """What iterating an outside object yields, from mypy's view of ``iter(e)``."""
        p = get_proper_type(self.tr.types.get(e))
        if isinstance(p, T.Instance):
            for base in p.type.mro:
                if base.fullname in ("typing.Iterable", "collections.abc.Iterable", "typing.Iterator",
                                     "collections.abc.Iterator"):
                    from mypy.maptype import map_instance_to_supertype
                    sup = map_instance_to_supertype(p, base)
                    return self.tr.ty(sup.args[0]) if sup.args else ANY
            # An iterator by protocol only (os._ScandirIterator: __iter__ returning itself and
            # __next__): what its __next__ returns, for this instance's type arguments.
            nxt = p.type.get("__next__")
            it = p.type.get("__iter__")
            if nxt is not None and it is not None and isinstance(nxt.node, N.FuncDef) and \
                    isinstance(nxt.node.type, T.CallableType) and isinstance(it.node, N.FuncDef) and \
                    isinstance(it.node.type, T.CallableType) and \
                    isinstance(get_proper_type(it.node.type.ret_type), (T.Instance, T.TypeVarType)):
                from mypy.expandtype import expand_type_by_instance
                ret = expand_type_by_instance(nxt.node.type.ret_type, p)
                return self.tr.ty(ret)
        return ANY

    def mtype(self, e: N.Expression) -> LTy:
        if id(e) in _GIVEN:
            return _GIVEN[id(e)][1].ty
        return self.tr.ty(self.tr.types.get(e), f"expr line {e.line}")

    def expr(self, e: N.Expression) -> Tm:
        if id(e) in _GIVEN:
            return _GIVEN[id(e)][1]
        calls = self.__dict__.setdefault("_calls", [])
        if isinstance(e, N.CallExpr):
            calls.append(e)  # (the call being translated: ext reads what it is declared to return)
        try:
            return self._expr(e)
        except Unsupported as ex:
            if ex.line is None:
                ex.line = e.line
            raise
        finally:
            if isinstance(e, N.CallExpr):
                calls.pop()

    def draw_type(self) -> LTy | None:
        """What the call being translated is declared to return when that is one type or `Any`
        (typeshed's `str | MaybeNone`, `re.Match.group`): the tests draw its answers as that type
        (the model takes the answer as a dynamic value all the same)."""
        calls = self.__dict__.get("_calls") or []
        if not calls:
            return None
        p = get_proper_type(self.tr.types.get(calls[-1]))
        if not isinstance(p, T.UnionType):
            return None
        items = [get_proper_type(i) for i in p.items]
        rest = [i for i in items if not isinstance(i, T.AnyType)]
        if len(rest) != 1 or len(rest) == len(items):
            return None
        try:
            return self.tr.ty(rest[0], "draw")
        except Unsupported:
            return None

    def _expr(self, e: N.Expression) -> Tm:
        if isinstance(e, N.StrExpr):
            return Tm(lean_str(e.value), False, STR)
        if isinstance(e, N.BytesExpr):
            # mypy keeps a bytes literal as its repr's inside; read back as CPython reads it.
            try:
                b = ast.literal_eval("b'" + e.value + "'")
            except SyntaxError:
                b = ast.literal_eval('b"' + e.value + '"')
            return Tm(f"(⟨[{', '.join(str(x) for x in b)}]⟩ : Py.Bytes)", False, BYTES)
        if isinstance(e, N.IntExpr):
            return Tm(lean_lit(e.value), False, INT)
        if isinstance(e, N.FloatExpr):
            return Tm(_float_lit(e.value), False, FLOAT)
        if isinstance(e, N.NameExpr):
            return self.name(e)
        if isinstance(e, N.MemberExpr):
            return self.member(e)
        if isinstance(e, N.CallExpr):
            return self.call(e)
        if isinstance(e, N.OpExpr):
            if e.op in ("and", "or"):
                return self.boolop(e)
            want = self.mtype(e)
            return self.coerce(self.binop(e.op, self.expr(e.left), self.expr(e.right), want), want)
        if isinstance(e, N.ComparisonExpr):
            return self.compare(e)
        if isinstance(e, N.UnaryExpr):
            t = self.expr(e.expr)
            if e.op == "not":
                c = t if t.ty.kind == "bool" else bind([t], lambda cs: f"Py.truthy {par(cs[0])}", BOOL)
                return bind([c], lambda cs: f"!{par(cs[0])}", BOOL)
            if e.op == "-" and t.ty.kind in ("int", "float"):
                return bind([t], lambda cs: f"(-{par(cs[0])})", t.ty)
            raise Unsupported("unary:" + e.op)
        if isinstance(e, N.ConditionalExpr):
            want = self.mtype(e)
            c = self.cond(e.cond)
            a = self.coerce(self.expr(e.if_expr), want)
            b = self.coerce(self.expr(e.else_expr), want)
            if not (a.mon or b.mon):
                return bind([c], lambda cs: f"(if {cs[0]} then {a.code} else {b.code})", want)
            am = a.code if a.mon else f"pure {par(a.code)}"
            bm = b.code if b.mon else f"pure {par(b.code)}"
            cc = f"(← {c.code})" if c.mon else c.code
            return Tm(f"(do if {cc} then {am} else {bm})", True, want)
        if isinstance(e, N.TupleExpr) and not e.items:
            return Tm("[]", False, LTy("list", (UNIT,), name="tuple"))  # `()`: an empty tuple, not None
        if isinstance(e, N.TupleExpr):
            want = self.mtype(e)
            items = [self.expr(i) for i in e.items]
            if want.kind == "tuple":
                items = [self.coerce(i, w) for i, w in zip(items, want.args, strict=False)]
                return bind(items, lambda cs: "(" + ", ".join(cs) + ")", want)
            if want.kind == "list":
                items = [self.coerce(i, want.args[0]) for i in items]
                return bind(items, lambda cs: "[" + ", ".join(cs) + "]", want)
            raise Unsupported("tuple-literal", want.lean())
        if isinstance(e, (N.ListExpr, N.SetExpr)):
            want = self.mtype(e)
            items = [self.expr_as(i, want.args[0]) for i in e.items]
            if isinstance(e, N.SetExpr):
                return bind(items, lambda cs: "Py.dedup [" + ", ".join(cs) + "]", want)
            return bind(items, lambda cs: "[" + ", ".join(cs) + "]", want)
        if isinstance(e, N.DictExpr):
            want = self.mtype(e)
            if any(k is None for k, _ in e.items):
                # `{**a, "k": v, **b}`: each piece in order, a later key overwriting in place.
                pieces: list[Tm] = []
                for k, v in e.items:
                    if k is None:
                        d = self.expr(v)
                        if d.ty.kind != "dict":
                            raise Unsupported("dict-splat-of", d.ty.lean())
                        pieces.append(self.coerce(d, want))
                    else:
                        kv = [self.expr_as(k, want.args[0]), self.expr_as(v, want.args[1])]
                        pieces.append(bind(kv, lambda cs: f"(Py.Dict.ofList [({cs[0]}, {cs[1]})])", want))
                return bind(pieces, lambda cs: "(" + " |>.update ".join(par(c) for c in cs) + ")"
                            if len(cs) > 1 else cs[0], want)
            parts = []
            for k, v in e.items:
                parts += [self.expr_as(k, want.args[0]), self.expr_as(v, want.args[1])]
            return bind(parts, lambda cs: "(Py.Dict.ofList [" + ", ".join(
                f"({cs[i]}, {cs[i + 1]})" for i in range(0, len(cs), 2)) + "])", want)
        if isinstance(e, N.IndexExpr):
            return self.index(e)
        if isinstance(e, (N.ListComprehension, N.SetComprehension)):
            g = e.generator
            want = self.mtype(e)
            r = self.comprehension(g, want.args[0])
            if isinstance(e, N.SetComprehension):
                return bind([r], lambda cs: f"(Py.dedup {par(cs[0])})", want)
            return Tm(r.code, r.mon, want)
        if isinstance(e, N.DictionaryComprehension):
            want = self.mtype(e)
            pair_ty = LTy("tuple", (want.args[0], want.args[1]))

            def make() -> Tm:
                k = self.coerce(self.expr(e.key), want.args[0])
                v = self.coerce(self.expr(e.value), want.args[1])
                return bind([k, v], lambda cs: f"({cs[0]}, {cs[1]})", pair_ty)
            r = self.comprehension_parts(e.indices, e.sequences, e.condlists, make, pair_ty)
            return bind([r], lambda cs: f"(Py.Dict.ofList {par(cs[0])})", want)
        if isinstance(e, N.GeneratorExpr):
            want = self.mtype(e)
            r = self.comprehension(e, want.args[0])
            # (consumed at once by what it is given to: its items, a list)
            return Tm(r.code, r.mon, lst(want.args[0]) if want.kind == "iter" else want)
        if isinstance(e, N.LambdaExpr):
            return self.lift(e, f"<lambda>#{e.line}:{e.column}")
        if isinstance(e, N.AssignmentExpr):
            raise Unsupported("walrus")
        if isinstance(e, N.SliceExpr):
            raise Unsupported("slice-value")
        if isinstance(e, N.StarExpr):
            raise Unsupported("star-expr")
        raise Unsupported("expr:" + type(e).__name__)

    def quantifier(self, name: str, g: N.GeneratorExpr) -> Tm | None:
        """`any(e for x in s if c …)` / `all(…)` with effects in the generator: element by element,
        stopping at the deciding one (Py.anyM / Py.allM), as Python's lazy generator does. None
        when the generator is pure (then the list and List.any are the same thing)."""
        saved = dict(self.locals)
        try:
            code, mon = self._quant_level(name, 0, g)
        finally:
            self.locals = saved
        return Tm(code, True, BOOL) if mon else None

    def _quant_level(self, name: str, i: int, g: N.GeneratorExpr) -> tuple[str, bool]:
        """One `for` clause of the generator as Py.anyM/allM over its sequence; whether any part
        of it (or of the clauses inside it) has effects."""
        seq = self.iterable(g.sequences[i])
        pat = self.pattern(g.indices[i])
        self._bind_pattern(g.indices[i], seq.ty.args[0])
        conds = [self.cond(c) for c in g.condlists[i]]
        if i == len(g.sequences) - 1:
            val = self.cond(g.left_expr)
            body, mon = (val.code if val.mon else f"pure {par(val.code)}"), val.mon
        else:
            body, mon = self._quant_level(name, i + 1, g)
        mon = mon or seq.mon or any(c.mon for c in conds)
        skip = "false" if name == "any" else "true"
        for c in reversed(conds):
            cc = f"(← {c.code})" if c.mon else c.code
            body = f"(do if {cc} then {body} else pure {skip})"
        fn = "Py.anyM" if name == "any" else "Py.allM"
        if seq.mon:
            return f"(do {fn} (← {seq.code}) (fun {pat} => {body}))", mon
        return f"({fn} {par(seq.code)} (fun {pat} => {body}))", mon

    def comprehension(self, g: N.GeneratorExpr, elem: LTy) -> Tm:
        return self.comprehension_parts(g.indices, g.sequences, g.condlists,
                                        lambda: self.coerce(self.expr(g.left_expr), elem), elem)

    def comprehension_parts(self, indices: list[N.Expression], sequences: list[N.Expression],
                            condlists: list[list[N.Expression]], make: Callable[[], Tm], elem: LTy) -> Tm:
        """``[make() for i1 in s1 if c1 for i2 in s2 if c2 ...]``: one level per ``for`` clause, each
        later sequence and condition seeing the earlier loop variables, as Python's do."""
        saved = dict(self.locals)
        try:
            return self._comp_level(0, indices, sequences, condlists, make, elem)
        finally:
            self.locals = saved

    def _comp_level(self, i: int, indices: list[N.Expression], sequences: list[N.Expression],
                    condlists: list[list[N.Expression]], make: Callable[[], Tm], elem: LTy) -> Tm:
        seq = self.iterable(sequences[i])
        ix = indices[i]
        unpacked = False
        if seq.ty.args[0].kind == "any" and isinstance(ix, (N.TupleExpr, N.ListExpr)) and \
                all(isinstance(x, N.NameExpr) for x in ix.items) and len(ix.items) > 1:
            # `for a, b in xs` over dynamic items: each unpacked (Py.Value.unpack, CPython's errors)
            # ahead of the body — the same run exactly when the body and conditions have no effects
            # (checked below), so nothing can tell the order apart.
            n = len(ix.items)
            tt = LTy("tuple", (ANY,) * n)
            tup = "(" + ", ".join(f"__xs.getD {k} Py.Value.none" for k in range(n)) + ")"
            conv = f"(fun __v => do let __xs ← Py.Value.unpack __v {n}; pure {tup})"
            bind_l = f"let __l ← {seq.code}" if seq.mon else f"let __l := {par(seq.code)}"
            seq = Tm(f"(do {bind_l}; __l.mapM {conv})", True, lst(tt))
            unpacked = True
        pat = self.pattern(indices[i])
        self._bind_pattern(indices[i], seq.ty.args[0])
        conds = [self.cond(c) for c in condlists[i]]
        if unpacked and any(c.mon for c in conds):
            raise Unsupported("unpack-non-tuple", "any, with effects")
        last = i == len(sequences) - 1
        if last:
            val = make()
            if len(sequences) == 1 and not (seq.mon or val.mon or any(c.mon for c in conds)):
                code = par(seq.code)
                if conds:
                    code = f"({code}.filter (fun {pat} => " + " && ".join(par(c.code) for c in conds) + "))"
                return Tm(f"({code}.map (fun {pat} => {val.code}))", False, lst(elem))
            inner = Tm(f"[{val.code}]", val.mon, lst(elem)) if not val.mon else \
                Tm(f"((fun __x => [__x]) <$> {val.code})", True, lst(elem))
        else:
            inner = self._comp_level(i + 1, indices, sequences, condlists, make, elem)
        if unpacked and inner.mon:
            raise Unsupported("unpack-non-tuple", "any, with effects")
        if not (seq.mon or inner.mon or any(c.mon for c in conds)):
            body = inner.code
            if conds:
                body = "(if " + " && ".join(par(c.code) for c in conds) + f" then {inner.code} else [])"
            return Tm(f"({par(seq.code)}.flatMap (fun {pat} => {body}))", False, lst(elem))
        # With effects: one element at a time, conditions short-circuiting.
        body = inner.code if inner.mon else f"pure {par(inner.code)}"
        for c in reversed(conds):
            cc = f"(← {c.code})" if c.mon else c.code
            body = f"(do if {cc} then {body} else pure [])"
        if seq.mon and i > 0:
            # (bound here, not lifted: an inner level sits under the outer level's `fun`)
            sv = f"__s{_fresh()}"
            return Tm(f"(do let {sv} ← {seq.code}; List.flatten <$> {sv}.mapM (fun {pat} => {body}))",
                      True, lst(elem))
        sc = f"(← {seq.code})" if seq.mon else par(seq.code)
        return Tm(f"(List.flatten <$> ({sc}).mapM (fun {pat} => {body}))", True, lst(elem))

    def _bind_pattern(self, e: N.Expression, t: LTy) -> None:
        if isinstance(e, N.NameExpr):
            self.locals[e.name] = t
        elif isinstance(e, (N.TupleExpr, N.ListExpr)):
            if t.kind != "tuple" or len(t.args) != len(e.items):
                raise Unsupported("unpack-non-tuple")
            for i, a in zip(e.items, t.args, strict=False):
                self._bind_pattern(i, a)

    def name(self, e: N.NameExpr) -> Tm:
        if e.name in self.exc_var and self.locals.get(e.name, UNIT).kind == "exc":
            return Tm(ident(e.name), False, self.locals[e.name])
        if e.name in self.locals and self.locals[e.name].kind == "cref":
            return self.coerce(self.cref_read(e.name), self.mtype(e))
        if self.locals.get(e.name, UNIT).kind == "fn" and isinstance(e.node, N.FuncDef):
            # A nested def used as a value (`Thread(target=finish)`, `pool.map(one, …)`): lifted,
            # like a lambda, into CPython's function object.
            fdef = next((st for st in _all_stmts(self.f.body.body)
                         if isinstance(st, N.FuncDef) and st.name == e.name), None)
            if fdef is not None:
                return self.lift(fdef, e.name)
        if e.name in self.locals and isinstance(e.node, N.Var) and e.kind != N.GDEF and \
                (self.locals[e.name].kind == "cell" or e.name in self.cell_reads):
            # A variable held in a closure cell: its value now (Python's late binding).
            lt = self.locals[e.name]
            t = lt.args[0] if lt.kind == "cell" else lt
            return self.coerce(Tm(f"(do let __v ← Py.cellGet {cell_name(e.name)}; (Py.fromValue __v : Py.M {t.lean()}))",
                                  True, t), self.mtype(e))
        if (e.name in self.locals and e.kind == N.LDEF) or (e.name in self.locals and e.node is None):
            t = Tm(ident(e.name), False, self.locals[e.name])
            want = self.mtype(e)
            if t.ty.kind == "ref" and want.kind == "exc":
                return t  # an exception object on the heap (`self` in its own methods): the object
            if t.ty.kind == "list" and t.ty.args and t.ty.args[0].kind == "cref":
                return t  # references (alias_returns): as they are; each use reads them as it needs
            return self.coerce(t, want)
        if e.name in self.locals and isinstance(e.node, N.Var) and e.kind != N.GDEF:
            t = Tm(ident(e.name), False, self.locals[e.name])
            return self.coerce(t, self.mtype(e))
        if e.fullname == "builtins.True":
            return Tm("true", False, BOOL)
        if e.fullname == "builtins.False":
            return Tm("false", False, BOOL)
        if e.fullname == "builtins.None":
            return Tm("()", False, UNIT)
        if e.name in self.exc_var:
            return Tm(ident(e.name), False, EXC)
        node = e.node
        if isinstance(node, N.Var) and node.fullname in self.tr.consts and self.is_ext_const(node):
            return self.ext_global(e.name, [], self.tr.ty(node.type).name)
        if isinstance(node, N.Var) and node.fullname in self.tr.consts:
            return self.const_ref(node)
        if isinstance(node, N.Var) and e.kind == N.GDEF and node.type is not None and \
                node.fullname.split(".")[0] not in SRC_PACKAGES:
            t = self.mtype(e)
            if t.kind == "ext":
                return self.ext_global(e.name, [], t.name)
        if isinstance(node, N.Var) and e.name in self.locals:
            t = Tm(ident(e.name), False, self.locals[e.name])
            return self.coerce(t, self.mtype(e))
        fv = self.function_value(e)
        if fv is not None:
            return fv
        if self.locals.get(e.name, UNIT).kind == "fn":
            # A nested def used as a value (passed, stored): lifted, like a lambda.
            fdef = next((st for st in _all_stmts(self.f.body.body)
                         if isinstance(st, N.FuncDef) and st.name == e.name), None)
            if fdef is not None:
                return self.lift(fdef, e.name)
        if isinstance(node, N.MypyFile) and node.fullname.split(".")[0] not in SRC_PACKAGES:
            # An outside module as a value (`if termios is None`, an optional import): the global
            # as the running interpreter has it, an input like `sys.platform`.
            g = f"{self.res.module}.{e.name}"
            self.res.globals_read.add(g)
            return self.coerce(Tm(f"(Py.readGlobal {lean_str(g)})", True, ANY), self.mtype(e))
        raise Unsupported("name", e.fullname or e.name)

    def function_value(self, e: N.NameExpr) -> Tm | None:
        """A function or class named as a value (`default=str`, `handler=read_file`): CPython's
        object for it, identified as CPython does by `module.qualname` — a `builtins.function` or
        `builtins.type` record. Calling one is the function table's (not yet: refused)."""
        node = e.node
        fn = e.fullname or ""
        top = fn.split(".")[0]
        if top not in SRC_PACKAGES and isinstance(node, (N.TypeInfo, N.FuncDef, N.OverloadedFuncDef, N.Decorator)):
            # An outside class or function (`type=Path`, `print`): CPython's object, named as it
            # names itself (its `__module__` and `__qualname__`, `os.path.join` being posixpath's).
            mod, _, attr = fn.rpartition(".")
            try:
                obj = getattr(importlib.import_module(mod), attr)
            except Exception:  # noqa: BLE001 - not importable here: not a value the model can name
                return None
            if inspect.ismethod(obj) or not (isinstance(obj, type) or inspect.isroutine(obj)):
                return None
            kind = "builtins.type" if isinstance(obj, type) else "builtins.function"
            name = f"{obj.__module__}.{obj.__qualname__}"
            return Tm(f'(Py.Value.record "{kind}" [("__qualname__", Py.Value.str {lean_str(name)})])', False, ANY)
        if not (top in SRC_PACKAGES or top == "builtins"):
            return None
        if isinstance(node, N.Decorator):
            node = node.func
        if isinstance(node, N.FuncDef) and _owner(node) is None:
            kind = "builtins.function"
        elif isinstance(node, N.TypeInfo):
            kind = "builtins.type"
        else:
            return None
        if top in SRC_PACKAGES and fn not in self.tr.funcs and fn not in self.tr.classes:
            return None
        if kind == "builtins.function":
            self.res.fn_values.add(fn)
        return Tm(f'(Py.Value.record "{kind}" [("__qualname__", Py.Value.str {lean_str(fn)})])', False, ANY)

    def is_ext_const(self, node: N.Var) -> bool:
        """A module constant holding an outside object (``re.compile(...)``): not translated as a
        constant; read as a fixed handle."""
        try:
            return node.type is not None and self.tr.ty(node.type).kind == "ext"
        except Unsupported:
            return False

    def const_ref(self, node: N.Var) -> Tm:
        lt = self.tr.ty(node.type, node.fullname)
        if node.fullname in self.tr.env_consts:
            self.res.globals_read.add(node.fullname)
            return self.coerce(Tm(f"(Py.readGlobal {lean_str(node.fullname)})", True, ANY), lt)
        self.res.calls.add(node.fullname)
        return Tm(lean_name(node.fullname), False, lt)

    def member(self, e: N.MemberExpr) -> Tm:
        sv = getattr(self, "stop_values", {})
        if e.name == "value" and isinstance(e.expr, N.NameExpr) and e.expr.name in sv:
            v, t = sv[e.expr.name]
            return self.coerce(Tm(v, False, t), self.mtype(e))  # a drained generator's StopIteration
        if e.name == "__name__" and isinstance(e.expr, N.CallExpr) and isinstance(e.expr.callee, N.NameExpr) \
                and e.expr.callee.fullname == "builtins.type" and len(e.expr.args) == 1:
            # `type(x).__name__`: an exception's class, as it was raised or built.
            x = self.expr(e.expr.args[0])
            if x.ty.kind == "exc":
                return bind([x], lambda cs: f"{par(cs[0])}.cls", STR)
            if x.ty.kind in ("any", "ref", "ext"):
                return bind([self.coerce(x, ANY)], lambda cs: f"(Py.Value.className {par(cs[0])})", STR)
            if x.ty.kind in ("str", "int", "float", "bool", "bytes", "unit", "list", "dict", "tuple"):
                return bind([self.coerce(x, ANY)], lambda cs: f"(Py.Value.className {par(cs[0])})", STR)
            raise Unsupported("type-name-of", x.ty.lean())
        # Enum members and module constants.
        if isinstance(e.expr, N.NameExpr) and isinstance(e.expr.node, N.TypeInfo) and e.expr.node.is_enum:
            info = e.expr.node
            if info.fullname not in self.tr.classes:
                # A member of an outside enum mixed with int or str (`HTTPStatus.NOT_FOUND`): the
                # int or str it is, read from the enum itself.
                mod, _, cls = info.fullname.rpartition(".")
                member = getattr(getattr(importlib.import_module(mod), cls), e.name)
                if isinstance(member, int) and not isinstance(member, bool):
                    return Tm(f"({int(member)} : Int)", False, INT)
                if isinstance(member, str):
                    return Tm(lean_str(str.__str__(member)), False, STR)
                raise Unsupported("outside-enum", info.fullname)
            self.res.uses_types.add(info.fullname)
            return Tm(f"{lean_name(info.fullname)}.{ident(e.name)}", False,
                      LTy("user", name=lean_name(info.fullname), pyname=info.fullname))
        if isinstance(e.expr, N.NameExpr) and isinstance(e.expr.node, N.TypeInfo) \
                and e.expr.node.fullname in self.tr.classes:
            # A class constant read through the class (`_Tail.NEW`).
            sym = e.expr.node.get(e.name)
            if sym is not None and isinstance(sym.node, N.Var) and sym.node.fullname in self.tr.consts:
                return self.const_ref(sym.node)
        mp = self.module_path(e.expr)
        if mp is not None:
            glob, path, modname = mp
            node = e.node
            if isinstance(node, N.Var) and node.fullname in self.tr.consts and not self.is_ext_const(node):
                return self.const_ref(node)
            if modname.split(".")[0] not in SRC_PACKAGES and isinstance(node, N.Var):
                t = self.mtype(e)
                if t.kind == "ext":
                    return self.ext_global(glob, path + [e.name], t.name)
                # `sys.platform`, `os.name`: values of the running interpreter, an input.
                self.res.globals_read.add(f"{modname}.{e.name}")
                return self.coerce(Tm(f"(Py.readGlobal {lean_str(modname + '.' + e.name)})", True, ANY), t)
            fnode = node.impl if isinstance(node, N.OverloadedFuncDef) and node.impl is not None else node
            if modname.split(".")[0] not in SRC_PACKAGES and isinstance(fnode, (N.FuncDef, N.OverloadedFuncDef)):
                return self.outside_function_value(e, glob, path)
            raise Unsupported("module-attr", e.fullname)
        base = self.expr(e.expr)
        if base.ty.kind == "ext" and self.tr.is_outside_exception(base.ty.name):
            # An outside exception's attribute: read from the exception value (its arguments), or,
            # from an outside exception object (`HTTPError` the outside world made), an outside read
            # (Py.Value.excAttr): its site recorded, so the tests answer it as declared.
            self.res.ext.setdefault(f"{base.ty.name}.{e.name}", {"kind": "attr", "ret": self.mtype(e).json(),
                                                                "raises": [], "targets": []})
            r = Tm(_flatten_mon(bind([base], lambda cs: f"Py.Value.excAttr {par(cs[0])} {lean_str(e.name)}", ANY)),
                   True, ANY)
            return self.coerce(r, self.mtype(e))
        if base.ty.kind == "ext":
            return self.ext(f"{base.ty.name}.{e.name}", "attr", [base], self.mtype(e))
        if base.ty.kind == "ref":
            return self.ref_attr(base, e)
        if base.ty.kind == "exc":
            return self.coerce(Tm(_flatten_mon(bind([base], lambda cs: f"Py.Exc.attr {par(cs[0])} {lean_str(e.name)}",
                                                    ANY)), True, ANY), self.mtype(e))
        if base.ty.kind == "user":
            info = self.tr.classes.get(base.ty.pyname)
            if info is not None and info.is_enum and e.name == "value":
                return bind([base], lambda cs: f"{par(cs[0])}.value", self.mtype(e))
            if info is not None and info.is_enum and e.name == "name":
                raise Unsupported("enum-name")
            tres = self.tr.translate_type(base.ty.pyname)
            if not tres.ok:
                raise Unsupported("class:" + base.ty.pyname, tres.reason)
            names = [k for k, _ in tres.fields]
            if e.name in names:
                ft = dict(tres.fields)[e.name]
                t = bind([base], lambda cs: f"{par(cs[0])}.{ident(e.name)}", ft)
                return self.coerce(t, self.mtype(e))
            sym = info.get(e.name) if info else None
            if sym is not None and isinstance(sym.node, N.Decorator) and sym.node.func.is_property:
                return self.call_function(sym.node.func.fullname, [base], [], e, bound=True)
            if sym is not None and isinstance(sym.node, N.Var) and sym.node.is_initialized_in_class \
                    and sym.node.fullname in self.tr.consts:
                return self.const_ref(sym.node)
            raise Unsupported("attr", f"{base.ty.pyname}.{e.name}")
        if base.ty.kind == "any":
            return self.dyn_attr(base, e)
        if True:
            raise Unsupported("attr-of", f"{base.ty.lean()}.{e.name}")

    # ---------------------------------------------------------------- heap objects
    def heap_field(self, cls: str, attr: str) -> tuple[LTy, Tm | None] | None:
        """The declared type of ``attr`` on a heap class, and its class-level default if any."""
        tres = self.tr.translate_type(cls)
        if not tres.ok:
            raise Unsupported("class:" + cls, tres.reason)
        fields = dict(tres.fields)
        if attr not in fields:
            return None
        info = self.tr.classes[cls]
        sym = info.get(attr)
        dflt = None
        if sym is not None and isinstance(sym.node, N.Var) and sym.node.is_initialized_in_class:
            for base in info.mro:
                if base.fullname in self.tr.classes:
                    for st_ in base.defn.defs.body:
                        if isinstance(st_, N.AssignmentStmt) and any(
                                isinstance(lv, N.NameExpr) and lv.name == attr for lv in st_.lvalues) \
                                and not isinstance(st_.rvalue, N.TempNode):
                            dflt = self.coerce(self.expr_as(st_.rvalue, fields[attr]), ANY)
                            break
                if dflt is not None:
                    break
        return fields[attr], dflt

    def ref_attr(self, base: Tm, e: N.MemberExpr) -> Tm:
        cls = base.ty.pyname
        info = self.tr.classes[cls]
        found = self.heap_field(cls, e.name)
        if found is not None:
            ft, dflt = found
            if dflt is not None and self.tr.overridden(info, e.name):
                # The class-level value a subclass redefines: the object's own class decides it.
                arms = []
                for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
                    if info not in c.mro or c.is_abstract or c.is_protocol:
                        continue
                    owner = next((b for b in c.mro if e.name in b.names), None)
                    st_ = next((x for x in (owner.defn.defs.body if owner else [])
                                if isinstance(x, N.AssignmentStmt) and not isinstance(x.rvalue, N.TempNode)
                                and any(isinstance(lv, N.NameExpr) and lv.name == e.name for lv in x.lvalues)),
                               None)
                    if st_ is None:
                        raise Unsupported("attr", f"{c.fullname}.{e.name}")
                    v = self.coerce(self.expr_as(st_.rvalue, ft), ANY)
                    if v.mon:
                        raise Unsupported("attr", f"{c.fullname}.{e.name}")
                    arms.append(f"| {lean_str(c.fullname)} => Py.getAttrOr __o {lean_str(e.name)} {par(v.code)}")
                arms.append(f'| _ => Py.getAttr __o {lean_str(e.name)}')
                rc = f"(← {base.code})" if base.mon else par(base.code)
                got = Tm(f"(do let __o := {rc}; match Py.Value.typeName __o with {' '.join(arms)})", True, ANY)
                return self.coerce(self.typed_as(got, ft), self.mtype(e))
            if dflt is not None and not dflt.mon:
                r = bind([base], lambda cs: f"Py.getAttrOr {par(cs[0])} {lean_str(e.name)} {par(dflt.code)}", ANY)
            else:
                r = bind([base], lambda cs: f"Py.getAttr {par(cs[0])} {lean_str(e.name)}", ANY)
            got = Tm(_flatten_mon(r) if r.mon else r.code, True, ANY)
            if needs_box(ft) and (cls, e.name) in self.tr.shared_fields:
                got = self.snapshot(got)  # a shared container field: its contents now, every level
            return self.coerce(self.typed_as(got, ft), self.mtype(e))
        owner = self.tr.outside_owner(info, e.name)
        if owner is not None:
            # An attribute of the outside base class: the outside object's own, read by an outside call.
            return self.ext(f"{owner}.{e.name}", "attr", [base], self.mtype(e))
        sym = info.get(e.name)
        if sym is not None and isinstance(sym.node, N.Decorator) and sym.node.func.is_property:
            return self.call_function(sym.node.func.fullname, [base], [], e, bound=True)
        if sym is not None and isinstance(sym.node, N.Var) and sym.node.fullname in self.tr.consts:
            if not self.tr.overridden(info, e.name):
                return self.const_ref(sym.node)
            # A class attribute a subclass redefines: the object's own class decides.
            want = self.mtype(e)
            arms = []
            for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
                if info not in c.mro or c.is_abstract or c.is_protocol:
                    continue
                owner = next((b for b in c.mro if e.name in b.names), None)
                node = owner.names[e.name].node if owner else None
                if not isinstance(node, N.Var) or node.fullname not in self.tr.consts:
                    raise Unsupported("attr", f"{c.fullname}.{e.name}")
                v = self.coerce(self.const_ref(node), want)
                arms.append(f"| {lean_str(c.fullname)} => {v.code if v.mon else 'pure ' + par(v.code)}")
            arms.append(f'| _ => Py.builtinRaise "AttributeError" {lean_str(e.name)}')
            rc = f"(← {base.code})" if base.mon else par(base.code)
            return Tm(f"(do let __o := {rc}; match Py.Value.typeName __o with {' '.join(arms)})", True, want)
        node = sym.node.func if sym is not None and isinstance(sym.node, N.Decorator) else \
            (sym.node if sym is not None else None)
        if isinstance(node, N.FuncDef) and not (node.is_static or node.is_class or node.is_property) and \
                node.fullname in self.tr.funcs:
            # `obj.method` as a value (`target=self._loop`): a bound method — the method the
            # object's class gives that name (a subclass overriding it: by the object's class).
            if self.tr.overridden(info, e.name):
                raise Unsupported("bound-method-virtual", f"{cls}.{e.name}")
            self.res.fn_values.add(node.fullname)
            return bind([base], lambda cs: f"(Py.methodValue {par(cs[0])} {lean_str(node.fullname)})", ANY)
        owner = self.tr.outside_owner(info, e.name)
        if owner is not None:
            # An attribute the outside base class keeps (`self._context`, set by its `__init__`):
            # read from the outside world, on the object.
            return self.ext(f"{owner}.{e.name}", "attr", [base], self.mtype(e))
        raise Unsupported("attr", f"{cls}.{e.name}")

    def dyn_attr(self, base: Tm, e: N.Expression, name: str | None = None, want: LTy | None = None) -> Tm:
        """`x.name` on a dynamic value: by the object's own class, as Python looks it up — each
        src/ class with that name: a field of its object (heap or record), its property called, its
        method as a bound method. Any other value: CPython's AttributeError for a builtin value; an
        outside object's attribute is not modelled here (flagged)."""
        # (`name`, `want`: for `getattr(x, "name", d)`, where `e` is the call)
        name = name if name is not None else e.name  # type: ignore[attr-defined]
        want = want if want is not None else self.mtype(e)
        arms: list[str] = []
        for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
            if c.is_protocol or not self.tr.translate_type(c.fullname).ok:
                continue
            tres = self.tr.translate_type(c.fullname)
            fields = dict(tres.fields)
            sym = c.get(name)
            node = sym.node.func if sym is not None and isinstance(sym.node, N.Decorator) else \
                (sym.node if sym is not None else None)
            if name in fields and self.tr.is_heap(c):
                arms.append(f"| .ref {lean_str(c.fullname)} _ => Py.getAttr __o {lean_str(name)}")
            elif name in fields:
                arms.append(f"| .record {lean_str(c.fullname)} __fs => (match __fs.lookup {lean_str(name)} with "
                            f'| some __v => pure __v | none => Py.builtinRaise "AttributeError" {lean_str(name)})')
            elif isinstance(node, N.FuncDef) and node.is_property and node.fullname in self.tr.funcs:
                if self.tr.is_heap(c):
                    call = self.call_function(node.fullname, [Tm("__o", False, ref_ty(c.fullname))], [], e,
                                              bound=True, coerce_result=False)
                    pat = f".ref {lean_str(c.fullname)} _"
                else:
                    uty = LTy("user", name=lean_name(c.fullname), pyname=c.fullname)
                    call = self.call_function(node.fullname, [Tm("__u", False, uty)], [], e,
                                              bound=True, coerce_result=False)
                    call = Tm(f"(do let __u ← (Py.fromValue __o : Py.M {uty.lean()}); {call.code})", True, call.ty)
                    pat = f".record {lean_str(c.fullname)} _"
                val = self.coerce(call, ANY)
                arms.append(f"| {pat} => {val.code if val.mon else 'pure ' + par(val.code)}")
            elif isinstance(node, N.FuncDef) and not (node.is_static or node.is_class) and \
                    node.fullname in self.tr.funcs and self.tr.is_heap(c):
                self.res.fn_values.add(node.fullname)
                arms.append(f"| .ref {lean_str(c.fullname)} _ => pure (Py.methodValue __o {lean_str(node.fullname)})")
            elif sym is not None and isinstance(sym.node, N.Var) and sym.node.fullname in self.tr.consts and \
                    not sym.node.is_property:
                # A class constant (`CHARS_PER_TOKEN = 4`), by the object's class.
                v = self.coerce(self.const_ref(sym.node), ANY)
                pat = f".ref {lean_str(c.fullname)} _" if self.tr.is_heap(c) else f".record {lean_str(c.fullname)} _"
                arms.append(f"| {pat} => {v.code if v.mon else 'pure ' + par(v.code)}")
        # A src/ class as a value (`type(obj)`): its method `name` as a plain function, its class
        # constant; a class without it raises AttributeError (below).
        for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
            sym = c.get(name)
            node = sym.node.func if sym is not None and isinstance(sym.node, N.Decorator) else \
                (sym.node if sym is not None else None)
            if isinstance(node, N.FuncDef) and node.fullname in self.tr.funcs and not node.is_property:
                self.res.fn_values.add(node.fullname)
                arms.append(f'| .record "builtins.type" [("__qualname__", .str {lean_str(c.fullname)})] => '
                            f'pure (Py.Value.record "builtins.function" [("__qualname__", Py.Value.str {lean_str(node.fullname)})])')
        # Outside classes the value may be of (`IPv4Address | IPv6Address`): each one's attribute,
        # read from the outside world by the object's class.
        holder = e.expr if isinstance(e, N.MemberExpr) else e.args[0] if isinstance(e, N.CallExpr) else None
        st = self.tr.types.get(holder) if holder is not None else None
        st = get_proper_type(st) if st is not None else None
        items = st.items if isinstance(st, T.UnionType) else [st] if st is not None else []
        for it in (get_proper_type(x) for x in items):
            if isinstance(it, T.Instance) and it.type.fullname.split(".")[0] not in SRC_PACKAGES and \
                    not it.type.fullname.startswith("builtins."):
                cls = it.type.fullname
                read = self.coerce(self.ext(f"{cls}.{name}", "attr", [Tm("__o", False, ext_ty(cls))], want), ANY)
                arms.append(f"| .handle {lean_str(cls)} _ => {read.code if read.mon else 'pure ' + par(read.code)}")
        if name == "close":
            # A generator object's `close`, bound (called: Py.callValueKw).
            arms.append('| __g@(.ref "builtins.generator" _) => pure (Py.Value.record "builtins.generator.close" '
                        '[("__self__", __g)])')
        # A record of a class outside these arms (a dataclass `Field`, a function object): its field.
        arms.append(f'| __r@(.record _ __fs) => (match __fs.lookup {lean_str(name)} with | some __v => pure __v '
                    f'| none => Py.builtinRaise "AttributeError" ("\'" ++ __r.className ++ "\' object has no '
                    f'attribute \'{name}\'"))')
        # Any other outside object: its attribute by its class at run time, an outside read.
        self.res.ext.setdefault(f"*.{name}", {"kind": "attr", "ret": ANY.json(), "raises": [], "targets": []})
        arms.append(f'| __v@(.handle __c _) => Py.ext (__c ++ {lean_str("." + name)}) [__v]')
        arms.append(f'| __v => Py.builtinRaise "AttributeError" ("\'" ++ __v.typeName ++ "\' object has no '
                    f'attribute \'{name}\'")')
        bc = f"(← {base.code})" if base.mon else par(base.code)
        got = Tm(f"(do let __o := {bc}; match __o with {' '.join(arms)})", True, ANY)
        return self.coerce(got, want)

    def set_attr(self, obj: N.Expression, attr: str, value: Tm, ind: str) -> list[str]:
        """`obj.attr = value`: Python evaluates the value, then the object, then stores (7.2)."""
        base = self.expr(obj)
        if base.ty.kind == "ext":
            # An outside object's attribute set: an outside call (its `__setattr__`).
            v = self.coerce(value, ANY)
            r = self.ext(f"{base.ty.name}.__setattr__", "method",
                         [Tm("__o", False, base.ty), Tm(lean_str(attr), False, STR), Tm("__v", False, ANY)], UNIT)
            vc = f"let __v ← {v.code}" if v.mon else f"let __v := {par(v.code)}"
            bc = f"let __o ← {base.code}" if base.mon else f"let __o := {par(base.code)}"
            return [ind + f"let _ ← (do {vc}; {bc}; {r.code if r.mon else 'pure ' + par(r.code)})"]
        if base.ty.kind == "any":
            # By the object's class at run time: a src/ object's attribute on the heap, an outside
            # object's through its `__setattr__`; a builtin value has none to set (AttributeError).
            # A class with `__slots__` lacking the name refuses it (AttributeError); one whose `attr`
            # is a property or which defines `__setattr__` decides itself (refused here).
            slot_arms: list[str] = []
            for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
                if not self.tr.is_heap(c):
                    continue
                bases = [b for b in c.mro if b.fullname != "builtins.object"]
                sym = c.get(attr)
                prop = sym is not None and (
                    (isinstance(sym.node, N.Decorator) and sym.node.func.is_property) or
                    (isinstance(sym.node, N.OverloadedFuncDef) and any(
                        isinstance(it, N.Decorator) and it.func.is_property for it in sym.node.items)))
                if prop or any("__setattr__" in b.names for b in bases):
                    raise Unsupported("attribute-assign", f"dynamic .{attr}: {c.fullname} decides it itself")
                slotted = [b for b in bases if "__slots__" in b.names]
                if slotted and len(slotted) == len([b for b in bases if b.fullname in self.tr.classes]) and \
                        all(b.fullname in self.tr.classes for b in bases) and not any(
                            attr in _slot_names(b) for b in slotted):
                    slot_arms.append(f"| .ref {lean_str(c.fullname)} _ => Py.builtinRaise \"AttributeError\" "
                                     f"{lean_str(chr(39) + c.name + chr(39) + ' object has no attribute ' + chr(39) + attr + chr(39))}")
            v = self.coerce(value, ANY)
            vc = f"let __v ← {v.code}" if v.mon else f"let __v := {par(v.code)}"
            bc = f"let __o ← {base.code}" if base.mon else f"let __o := {par(base.code)}"
            return [ind + f"let _ ← (do {vc}; {bc}; match __o with " + " ".join(slot_arms) + " "
                    f"| .ref _ _ => Py.setAttr __o {lean_str(attr)} __v "
                    f"| .handle __c _ => do let _ ← Py.ext (__c ++ \".__setattr__\") [__o, Py.Value.str {lean_str(attr)}, __v]; pure () "
                    f"| .record _ _ => Py.Value.castError \"setting an attribute of an immutable object\" __o "
                    f"| _ => Py.builtinRaise \"AttributeError\" (\"'\" ++ __o.typeName ++ \"' object has no "
                    f"attribute '{attr}'\"))"]
        if base.ty.kind != "ref":
            raise Unsupported("attribute-assign", f"{base.ty.lean()}.{attr}")
        found = self.heap_field(base.ty.pyname, attr)
        if found is None:
            info = self.tr.classes.get(base.ty.pyname)
            if info is None or any("__slots__" in b.names for b in info.mro if b.fullname != "builtins.object"):
                raise Unsupported("attribute-assign-undeclared", f"{base.ty.pyname}.{attr}")
            # An attribute the class does not declare (one an outside base class reads, such as
            # `close_connection`): set on the object all the same, as Python does without slots.
            found = (self.mtype_of_value(value), None)
        # A container held elsewhere (an alias) is stored as that object; a fresh one as its value
        # (boxed when first shared: Py.fieldRef).
        v = Tm(value.code, value.mon, ANY) if value.ty.kind == "cref" else \
            self.coerce(self.coerce(value, found[0]), ANY)
        r = bind([v, base], lambda cs: f"Py.setAttr {par(cs[1])} {lean_str(attr)} {par(cs[0])}", UNIT)
        return [ind + (f"let _ ← {_flatten_mon(r)}" if r.mon else r.code)]

    @staticmethod
    def mtype_of_value(value: Tm) -> LTy:
        return value.ty

    def index(self, e: N.IndexExpr) -> Tm:
        base = self.expr(e.base)
        want = self.mtype(e)
        if isinstance(e.index, N.SliceExpr):
            sl = e.index
            if sl.stride is not None:
                if base.ty.kind not in ("str", "list"):
                    raise Unsupported("slice-step")
                lo_, hi_ = (self.coerce(self.expr(x), opt(INT)) if x is not None else Tm("none", False, opt(INT))
                            for x in (sl.begin_index, sl.end_index))
                st_ = self.coerce(self.expr(sl.stride), INT)
                fn = "Py.Str.sliceStep" if base.ty.kind == "str" else "Py.List.sliceStep"
                return Tm(_flatten_mon(bind([base, lo_, hi_, st_], lambda cs: f"{fn} {par(cs[0])} {par(cs[1])} "
                                            f"{par(cs[2])} {par(cs[3])}", base.ty)), True, base.ty)
            # Each bound as an `Option Int`: absent, `None` (`s[:limit]` with `limit: int | None`)
            # and an int are all Python's, the first two meaning "no bound".
            def bound(x: N.Expression | None) -> Tm | None:
                return self.coerce(self.expr(x), opt(INT)) if x is not None else None
            lo, hi = bound(sl.begin_index), bound(sl.end_index)
            parts = [base] + [x for x in (lo, hi) if x is not None]

            def build(cs: list[str]) -> str:
                it = iter(cs[1:])
                lc = par(next(it)) if lo is not None else "none"
                hc = par(next(it)) if hi is not None else "none"
                if base.ty.kind == "bytes":
                    return f"(⟨Py.List.slice ({par(cs[0])}).data {lc} {hc}⟩ : Py.Bytes)"
                if base.ty.kind == "any":
                    return f"Py.Value.slice {par(cs[0])} {lc} {hc}"
                fn = "Py.Str.slice" if base.ty.kind == "str" else "Py.List.slice"
                return f"({fn} {par(cs[0])} {lc} {hc})"
            if base.ty.kind not in ("str", "list", "bytes", "any"):
                raise Unsupported("slice-of", base.ty.kind)
            if base.ty.kind == "any":
                return self.coerce(Tm(_flatten_mon(bind(parts, build, ANY)), True, ANY), want)
            return bind(parts, build, base.ty)
        idx = self.expr(e.index)
        if base.ty.kind == "any":
            k = self.coerce(idx, ANY)
            r = bind([base, k], lambda cs: f"Py.Value.getItem {par(cs[0])} {par(cs[1])}", ANY)
            return self.coerce(Tm(_flatten_mon(r), True, ANY), want)
        if base.ty.kind == "dict":
            k = self.coerce(idx, base.ty.args[0])
            # (CPython's KeyError carries the key, its message the key's repr)
            r = bind([base, k], lambda cs: f"Py.Dict.getItem {par(cs[0])} {par(cs[1])} "
                     f"(Py.Value.pyRepr (Py.toValue ({cs[1]} : {base.ty.args[0].lean()})))", base.ty.args[1])
            return self.coerce(Tm(_flatten_mon(r), True, base.ty.args[1]), want)
        if base.ty.kind in ("list", "str"):
            i = self.coerce(idx, INT)
            fn = "Py.List.getItem" if base.ty.kind == "list" else "Py.Str.getItem"
            ety = base.ty.args[0] if base.ty.kind == "list" else STR
            r = bind([base, i], lambda cs: f"{fn} {par(cs[0])} {par(cs[1])}", ety)
            return self.coerce(Tm(_flatten_mon(r), True, ety), want)
        if base.ty.kind == "tuple" and isinstance(e.index, N.IntExpr):
            n = len(base.ty.args)
            i = e.index.value if e.index.value >= 0 else n + e.index.value
            if not 0 <= i < n:
                raise Unsupported("tuple-index")
            return bind([base], lambda cs: _tuple_proj(cs[0], i, n), base.ty.args[i])
        if base.ty.kind == "ext":
            # An outside object indexed (`match["n"]`, `os.environ[key]`): its own `__getitem__`.
            return self.ext(f"{base.ty.name}.__getitem__", "method", [base, idx], want)
        raise Unsupported("index", base.ty.kind + ":" + base.ty.lean())

    def compare(self, e: N.ComparisonExpr) -> Tm:
        if len(e.operators) == 1 and e.operators[0] in ("is", "is not") and \
                isinstance(e.operands[0], N.NameExpr) and e.operands[0].name in getattr(self, "opt_crefs", set()) and \
                isinstance(e.operands[1], N.NameExpr) and e.operands[1].fullname == "builtins.None":
            # `x is None` for a `list | None` on the heap: the reference itself is None.
            c = f"{ident(e.operands[0].name)}.isNone"
            return Tm(c if e.operators[0] == "is" else f"!{c}", False, BOOL)
        dyn = [False]  # a containment test on an ``Any`` (it can raise, so it is an action)

        def pc(code: str, have: LTy, want: LTy) -> str:
            c = self.coerce(Tm(code, False, have), want)
            if c.mon:
                dyn[0] = True
                return f"(← {c.code})"
            return c.code
        terms = [self.expr(o) for o in e.operands]
        pieces = []
        for op, a, b, an, bn in zip(e.operators, terms, terms[1:], e.operands, e.operands[1:], strict=False):
            pieces.append((op, a, b, an, bn))
        allt = terms

        def one(op: str, a: str, b: str, at: LTy, bt: LTy, bn: N.Expression) -> str:
            if op in ("is", "is not"):
                if isinstance(bn, N.NameExpr) and bn.fullname == "builtins.None":
                    if at.kind == "opt":
                        return f"{par(a)}.isNone" if op == "is" else f"{par(a)}.isSome"
                    if at.kind in ("any", "ext", "ref", "cref"):
                        return f"{par(a)}.isNone" if op == "is" else f"!{par(a)}.isNone"
                    if at.kind == "unit":
                        return "true" if op == "is" else "false"
                    return "false" if op == "is" else "true"
                neg = op == "is not"
                if isinstance(bn, N.NameExpr) and bn.fullname in ("builtins.True", "builtins.False"):
                    # True and False are singletons: `x is True` is x being that bool (1 is not True).
                    lit = "true" if bn.fullname == "builtins.True" else "false"
                    if at.kind == "bool":
                        r = f"({a} == {lit})"
                    elif at.kind == "opt" and at.args[0].kind == "bool":
                        r = f"({a} == some {lit})"
                    elif at.kind in ("any", "ext", "ref"):
                        r = f"(match {a} with | .bool {lit} => true | _ => false)"
                    else:
                        r = "false"  # no other type holds a bool
                    return f"!{r}" if neg else r
                # Objects by identity (a heap object's address, an outside object's handle, the
                # singletons). A value the model holds without an identity (a number, a string, a
                # frozen record, a container held by value): two that differ are not the same
                # object; two equal ones may or may not be, which is not decided (Builtins.lean,
                # Value.identical?).
                try:
                    pa, pb = pc(a, at, ANY), pc(b, bt, ANY)
                except Unsupported:
                    raise Unsupported("is-compare", f"{at.lean()} is {bt.lean()}") from None
                dyn[0] = True
                r = f"(← Py.isIdentical {par(pa)} {par(pb)})"
                return f"!{r}" if neg else r
            if op in ("in", "not in"):
                neg = "!" if op == "not in" else ""
                if bt.kind == "any" or (at.kind == "any" and bt.kind in ("list", "dict", "str")):
                    if _user_types(at):
                        raise Unsupported("in-Any-object")
                    av = a if at.kind == "any" else f"(Py.toValue ({a} : {at.lean()}))"
                    bv = b if bt.kind == "any" else f"(Py.toValue ({b} : {bt.lean()}))"
                    dyn[0] = True
                    if bt.kind == "list" and bt.name == "set":
                        # A set hashes what it is asked about: CPython's TypeError for a list.
                        return f"{neg}(← (do Py.Value.hashCheck {par(av)}; Py.Value.contains {par(bv)} {par(av)}))"
                    return f"{neg}(← Py.Value.contains {par(bv)} {par(av)})"
                if bt.kind == "str" and at.kind == "str":
                    return f"{neg}(Py.Str.contains {par(b)} {par(a)})"
                if at.kind == "any" and bt.kind in ("list", "tuple") and bt.args[0].kind != "any" and \
                        (bt.kind == "list" or len(set(bt.args)) == 1):
                    # `x in (…)` with `x: Any`: Python compares values with `==`, so a value of
                    # another type is simply absent; no cast.
                    items = par(b) if bt.kind == "list" else _tuple_to_list(b, len(bt.args))
                    return f"{neg}({items}.any (fun __i => Py.Value.pyEq {par(a)} (Py.toValue __i)))"
                if bt.kind == "list":
                    aa = pc(a, at, bt.args[0])
                    return f"{neg}({par(b)}.contains {par(aa)})"
                if bt.kind == "dict":
                    aa = pc(a, at, bt.args[0])
                    return f"{neg}({par(b)}.contains {par(aa)})"
                if bt.kind == "tuple" and len(set(bt.args)) == 1:
                    aa = pc(a, at, bt.args[0])
                    return f"{neg}({_tuple_to_list(b, len(bt.args))}.contains {par(aa)})"
                if bt.kind == "tuple":
                    # Items of different types: compared as values (`==`, which is False across
                    # types that never equal), as Python's tuple.__contains__ does.
                    n = len(bt.args)
                    bb = f"({b} : {bt.lean()})"  # (typed: a literal `[]` or `{{}}` has no element type of its own)
                    items = "[" + ", ".join(f"(Py.toValue {_tuple_proj(bb, i, n)})" for i in range(n)) + "]"
                    aa = pc(a, at, ANY)
                    return f"{neg}({items}.any (fun __i => Py.Value.pyEq {par(aa)} __i))"
                if bt.kind == "bytes" and at.kind == "bytes":
                    return f"{neg}(Py.Bytes.contains {par(b)} {par(a)})"
                raise Unsupported("in", bt.lean())
            lop = {"==": "==", "!=": "!=", "<": "<", "<=": "≤", ">": ">", ">=": "≥"}[op]
            if "any" in (at.kind, bt.kind) and lop in ("==", "!="):
                if _user_types(at) or _user_types(bt):
                    raise Unsupported("compare-Any-object")
                a = a if at.kind == "any" else f"(Py.toValue ({a} : {at.lean()}))"
                b = b if bt.kind == "any" else f"(Py.toValue ({b} : {bt.lean()}))"
                return f"({a} {lop} {b})"
            if {at.kind, bt.kind} == {"int", "float"}:
                a = a if at.kind == "float" else f"(Float.ofInt {par(a)})"
                b = b if bt.kind == "float" else f"(Float.ofInt {par(b)})"
                at = bt = FLOAT
            if op in ("<", "<=", ">", ">=") and "any" in (at.kind, bt.kind) and \
                    not (_user_types(at) or _user_types(bt)):
                # An ordering with a dynamic value: Python's, by what each value is (Py.Value.cmpOp).
                dyn[0] = True
                av = a if at.kind == "any" else f"(Py.toValue ({a} : {at.lean()}))"
                bv = b if bt.kind == "any" else f"(Py.toValue ({b} : {bt.lean()}))"
                return f"(← Py.Value.cmpOp {lean_str(op)} {par(av)} {par(bv)})"
            if at != bt:
                if at.kind == "opt" and at.args[0] == bt:
                    b = f"(some {par(b)})"
                    bt = at
                elif bt.kind == "opt" and bt.args[0] == at:
                    a = f"(some {par(a)})"
                    at = bt
                elif at.kind == "unit" and bt.kind == "opt":
                    return f"{par(b)}.isNone" if op == "==" else f"{par(b)}.isSome"
                elif bt.kind == "unit" and at.kind == "opt":
                    return f"{par(a)}.isNone" if op == "==" else f"{par(a)}.isSome"
                elif {at.kind, bt.kind} <= {"list"} and at.args == bt.args:
                    pass
                else:
                    raise Unsupported("compare-types", f"{at.lean()} {op} {bt.lean()}")
            if lop in ("<", "≤", ">", "≥") and at.kind in ("int", "str", "float"):
                return f"decide ({a} {lop} {b})"
            if lop in ("<", "≤", ">", "≥") and at.kind == "ext" and bt.kind == "ext":
                # An ordering of outside objects (two datetimes): the left one's own method, an
                # outside call, as CPython calls it first.
                dyn[0] = True
                dunder = {"<": "lt", "≤": "le", ">": "gt", "≥": "ge"}[lop]
                t = self.ext(f"{at.name}.__{dunder}__", "method", [Tm(a, False, at), Tm(b, False, bt)], BOOL)
                return f"(← {t.code})" if t.mon else t.code
            if at == bt and self.has_instance(at) and at.kind not in ("unit", "any"):
                # Through the class: `__eq__`, `__lt__` (Python's `<=` on these types is `<` or `==`).
                dyn[0] = True
                pa, pb = par(a), par(b)
                return {"==": f"(← Py.__eq__ {pa} {pb})", "!=": f"!(← Py.__eq__ {pa} {pb})",
                        "<": f"(← Py.__lt__ {pa} {pb})", ">": f"(← Py.__lt__ {pb} {pa})",
                        "≤": f"((← Py.__lt__ {pa} {pb}) || (← Py.__eq__ {pa} {pb}))",
                        "≥": f"((← Py.__lt__ {pb} {pa}) || (← Py.__eq__ {pa} {pb}))"}[lop]
            if lop in ("<", "≤", ">", "≥"):
                raise Unsupported("order-compare", at.lean())
            return f"({a} {lop} {b})"

        if len(pieces) == 1:
            op, a, b, an, bn = pieces[0]
            r = bind([a, b], lambda cs: one(op, cs[0], cs[1], a.ty, b.ty, bn), BOOL)
        else:
            def build(cs: list[str]) -> str:
                return "(" + " && ".join(one(op, cs[i], cs[i + 1], allt[i].ty, allt[i + 1].ty, e.operands[i + 1])
                                         for i, op in enumerate(e.operators)) + ")"
            r = bind(allt, build, BOOL)
        if dyn[0] and not r.mon:
            c = r.code
            if c.startswith("(← ") and c.endswith(")") and _balanced(c[3:-1]):
                return Tm(c[3:-1], True, BOOL)  # one call through the class: the call itself
            return Tm(f"(do pure {par(c)})", True, BOOL)
        return r

    def boolop(self, e: N.OpExpr) -> Tm:
        want = self.mtype(e)
        a = self.expr(e.left)
        b = self.expr(e.right)
        if want.kind == "bool" and a.ty.kind == "bool" and b.ty.kind == "bool":
            op = "&&" if e.op == "and" else "||"
            if not b.mon:
                return bind([a], lambda cs: f"({cs[0]} {op} {b.code})", BOOL)
            ac = f"(← {a.code})" if a.mon else a.code
            if e.op == "and":
                return Tm(f"(do if {ac} then {b.code} else pure false)", True, BOOL)
            return Tm(f"(do if {ac} then pure true else {b.code})", True, BOOL)
        # Value-returning ``or``/``and``: the right side runs only when Python would run it.
        def lazy(cond: Tm, then_: Tm, else_: Tm) -> Tm:
            """``then_`` or ``else_`` by Python's truthiness ``cond`` (an action through
            ``__bool__`` when the value has a class)."""
            if not (then_.mon or else_.mon or cond.mon):
                return Tm(f"(if {cond.code} then {then_.code} else {else_.code})", False, want)
            tm = then_.code if then_.mon else f"pure {par(then_.code)}"
            em = else_.code if else_.mon else f"pure {par(else_.code)}"
            c = f"(← {cond.code})" if cond.mon else cond.code
            return Tm(f"(do if {c} then {tm} else {em})", True, want)

        def with_a(build: Callable[[str], Tm]) -> Tm:
            if not a.mon:
                return build(a.code)
            v = f"__b{_fresh()}"
            inner = build(v)
            body = inner.code if inner.mon else f"pure {par(inner.code)}"
            return Tm(f"(do let {v} ← {a.code}; {body})", True, want)
        if want.kind in ("any", "ext") and not _same_shape(a.ty, want):
            # A union result: both sides as dynamic values; Python's truthiness is the left value's.
            bb = self.coerce(b, want)

            def union(x: str) -> Tm:
                xa = Tm(x, False, a.ty)
                a_dyn = self.coerce(xa, want)
                truth = self.cond_of(xa)
                if a_dyn.mon:
                    raise Unsupported("boolop-value", "effectful conversion into a union")
                then_, else_ = (a_dyn, bb) if e.op == "or" else (bb, a_dyn)
                return lazy(truth, then_, else_)
            return with_a(union)
        if e.op == "or":
            if a.ty == want or _same_shape(a.ty, want):
                bb = self.coerce(b, want)
                return with_a(lambda x: lazy(self.cond_of(Tm(x, False, a.ty)), Tm(x, False, want), bb))
            if a.ty.kind == "opt" and (a.ty.args[0] == want or _same_shape(a.ty.args[0], want)):
                bb = self.coerce(b, want)
                return with_a(lambda x: lazy(self.cond_of(Tm(x, False, a.ty)),
                                             Tm(f"(Py.narrow {par(x)})", False, want), bb))
        if e.op == "and" and (a.ty == want or _same_shape(a.ty, want)):
            bb = self.coerce(b, want)
            return with_a(lambda x: lazy(self.cond_of(Tm(x, False, a.ty)), bb, Tm(x, False, want)))
        # Any other: each side converted to the expression's type; which one, by the left's truth.
        def general(x: str) -> Tm:
            xa = Tm(x, False, a.ty)
            a_w = self.coerce(xa, want)
            bw = self.coerce(b, want)
            then_, else_ = (a_w, bw) if e.op == "or" else (bw, a_w)
            return lazy(self.cond_of(xa), then_, else_)
        return with_a(general)

    def binop(self, op: str, a: Tm, b: Tm, want: LTy) -> Tm:
        if op in ("|", "&", "-", "^"):
            # A set with a dynamic value (an empty `frozenset()` mypy left untyped): the value read
            # as that set (anything else is CPython's TypeError there, and flagged here).
            if a.ty.kind == "list" and a.ty.name == "set" and b.ty.kind == "any":
                b = self.coerce(b, a.ty)
            elif b.ty.kind == "list" and b.ty.name == "set" and a.ty.kind == "any":
                a = self.coerce(a, b.ty)
        k = (a.ty.kind, b.ty.kind)
        dunder = {"+": "add", "-": "sub", "*": "mul", "/": "truediv", "//": "floordiv", "%": "mod",
                  "|": "or", "&": "and"}.get(op)
        if dunder and k[0] == "ext":
            return self.ext(f"{a.ty.name}.__{dunder}__", "method", [a, b], want)
        if dunder and k[1] == "ext":
            return self.ext(f"{b.ty.name}.__r{dunder}__", "method", [b, a], want)
        if ("float" in k and set(k) <= {"float", "int", "bool"}) or (k == ("int", "int") and op == "/"):
            fa = self.coerce(a, FLOAT)
            fb = self.coerce(b, FLOAT)
            if op in ("+", "-", "*"):
                return bind([fa, fb], lambda cs: f"({cs[0]} {op} {cs[1]})", FLOAT)
            fn = {"/": "Py.fdiv", "//": "Py.ffloordiv", "%": "Py.fmod"}.get(op)
            if fn:
                return Tm(_flatten_mon(bind([fa, fb], lambda cs: f"{fn} {par(cs[0])} {par(cs[1])}", FLOAT)),
                          True, FLOAT)
        if k == ("int", "int"):
            if op in ("+", "-", "*"):
                return bind([a, b], lambda cs: f"({cs[0]} {op} {cs[1]})", INT)
            if op == "//":
                return Tm(_flatten_mon(bind([a, b], lambda cs: f"Py.floordiv {par(cs[0])} {par(cs[1])}", INT)), True, INT)
            if op == "%":
                return Tm(_flatten_mon(bind([a, b], lambda cs: f"Py.mod {par(cs[0])} {par(cs[1])}", INT)), True, INT)
        if k == ("bytes", "bytes") and op == "+":
            return bind([a, b], lambda cs: f"({par(cs[0])} ++ {par(cs[1])})", BYTES)
        if k == ("str", "str") and op == "+":
            return bind([a, b], lambda cs: f"({cs[0]} ++ {cs[1]})", STR)
        if k == ("str", "int") and op == "*":
            return bind([a, b], lambda cs: f"(Py.Str.mul {par(cs[0])} {par(cs[1])})", STR)
        if k == ("list", "list") and op == "+" and a.ty.args[0] != b.ty.args[0] and want.kind == "list" and \
                not _same_shape(a.ty.args[0], b.ty.args[0]) and "any" not in (a.ty.args[0].kind, b.ty.args[0].kind):
            # `xs + [None]`: both as the result's items (`int | None`).
            try:
                a, b = self.coerce(a, want), self.coerce(b, want)
            except Unsupported:
                pass
        if k == ("list", "list") and op in ("+", "|") and a.ty.args[0] != b.ty.args[0] and \
                "any" in (a.ty.args[0].kind, b.ty.args[0].kind) and a.ty.name == b.ty.name:
            # Items of a static type with dynamic ones: all as values, as the result's type says.
            wide = LTy("list", (ANY,), name=a.ty.name)
            a, b = self.coerce(a, wide), self.coerce(b, wide)
        if k == ("list", "list") and op == "+":
            return bind([a, b], lambda cs: f"({cs[0]} ++ {cs[1]})", a.ty)
        if k == ("tuple", "tuple") and op == "+":
            raise Unsupported("tuple-concat")
        if (k == ("str", "tuple") and op == "%") or (k[0] == "str" and op == "%"):
            raise Unsupported("percent-format")
        if op == "|" and k == ("list", "list") and a.ty.name == "set":
            return bind([a, b], lambda cs: f"(Py.dedup ({cs[0]} ++ {cs[1]}))", a.ty)
        if op == "|" and k == ("dict", "dict"):
            return bind([a, b], lambda cs: f"({par(cs[0])}.update {par(cs[1])})", a.ty)
        if k in (("int", "int"), ("int", "bool"), ("bool", "int"), ("bool", "bool")) and \
                op in ("|", "&", "^", "<<", ">>", "**"):
            # Integers, two's complement as CPython has them (Builtins.lean).
            ia, ib = self.coerce(a, INT), self.coerce(b, INT)
            fn = {"|": "Py.ior", "&": "Py.iand", "^": "Py.ixor"}.get(op)
            if fn:
                return bind([ia, ib], lambda cs: f"({fn} {par(cs[0])} {par(cs[1])})", INT)
            fn = {"<<": "Py.ishl", ">>": "Py.ishr", "**": "Py.ipow"}[op]
            return Tm(_flatten_mon(bind([ia, ib], lambda cs: f"{fn} {par(cs[0])} {par(cs[1])}", INT)), True, INT)
        if k == ("list", "tuple") and op == "+" and len(set(b.ty.args)) == 1:
            # list + tuple: Python has tuple + tuple here (a list-typed tuple); the items in order.
            return self.binop(op, a, self.coerce(b, LTy("list", (b.ty.args[0],), name=a.ty.name)), want)
        if k == ("list", "list") and (a.ty.name == "set" or b.ty.name == "set") and op in ("-", "&", "^", "|"):
            # Set difference, intersection, symmetric difference, union (the left's order kept;
            # sets compare unordered). Items of two different types compare as values.
            if a.ty.args[0] != b.ty.args[0]:
                def as_values(t: Tm) -> Tm:
                    if t.ty.args[0].kind in ("any", "ext", "ref"):
                        return Tm(t.code, t.mon, lst(ANY))
                    return bind([t], lambda cs, el=t.ty.args[0]: f"({par(cs[0])}.map (fun (x : {el.lean()}) => "
                                f"Py.toValue x))", lst(ANY))
                a, b = as_values(a), as_values(b)
                eq = "(fun x y => Py.Value.pyEq x y)"
                ty = LTy("list", (ANY,), name="set")
            else:
                eq = "(fun x y => x == y)"
                ty = LTy("list", a.ty.args, name="set")
            build = {"-": "Py.setDiff", "&": "Py.setInter", "^": "Py.setSymDiff", "|": "Py.setUnion"}[op]
            return self.coerce(bind([a, b], lambda cs: f"({build} {eq} {par(cs[0])} {par(cs[1])})", ty), want)
        if op in ("+", "-", "*") and "any" in k and all(x in ("any", "int", "float", "bool", "str", "list")
                                                        for x in k):
            # A dynamic operand: CPython's arithmetic on what it turns out to be (Value.arith).
            va, vb = self.coerce(a, ANY), self.coerce(b, ANY)
            r = Tm(_flatten_mon(bind([va, vb], lambda cs: f"Py.Value.arith {lean_str(op)} {par(cs[0])} {par(cs[1])}",
                                     ANY)), True, ANY)
            return self.coerce(r, want) if want.kind != "unit" else r
        if "any" in k and all(x in ("any", "int", "float", "bool", "str", "list", "tuple", "bytes") for x in k) \
                and op in ("/", "//", "%", "|", "&", "^"):
            # A dynamic operand: by what it turns out to be (Builtins.lean, Py.Value.binop).
            va, vb = self.coerce(a, ANY), self.coerce(b, ANY)
            r = Tm(_flatten_mon(bind([va, vb], lambda cs: f"Py.Value.binop {lean_str(op)} {par(cs[0])} {par(cs[1])}",
                                     ANY)), True, ANY)
            return self.coerce(r, want) if want.kind != "unit" else r
        raise Unsupported("binop", f"{a.ty.lean()} {op} {b.ty.lean()}")

    # ---------------------------------------------------------------- coercions
    def typed_as(self, t: Tm, want: LTy) -> Tm:
        """`t`, a value whose type is known by construction (an outside call's declared result, a
        field's declared type), as that type: an outside object is one without a check (the
        outside world answers with outside objects); anything else as `coerce`."""
        if want.kind == "ext" and t.ty.kind == "any":
            return Tm(t.code, t.mon, want)
        return self.coerce(t, want)

    def coerce(self, t: Tm, want: LTy) -> Tm:
        have = t.ty
        site = self.__dict__.get("_ext_codes", {}).get(t.code) if have.kind == "any" else None
        if site is not None and want.kind in ("ref", "str", "int", "bool", "bytes", "float") and \
                not (want.kind == "ref" and want.pyname in self.tr.classes and self.tr.classes[want.pyname].is_protocol):
            # An outside answer taken at once as one type (`self.server.bridge` returned as the
            # SessionBridge it is): the tests draw its answers as that type.
            site.setdefault("draw", want.json())
        if want.kind == "ref" and have.kind == "any" and want.pyname in self.tr.classes and \
                not self.tr.classes[want.pyname].is_protocol:
            # (a Protocol's values may be outside objects: no such check)
            # A dynamic value (an outside answer, a dict item) taken as a src/ object: checked to
            # be one of the class, as Python would find when it uses it.
            info = self.tr.classes[want.pyname]
            subs = sorted(c.fullname for c in self.tr.classes.values() if info in c.mro)
            lst_ = "[" + ", ".join(lean_str(c) for c in subs) + "]"
            return Tm(_flatten_mon(bind([t], lambda cs: f"Py.Value.asObject {par(cs[0])} {lst_}", want)), True, want)
        if want.kind == "ext" and have.kind == "any" and want.name != "callable":
            # A dynamic value taken as an outside object: one it must be (anything else, such as
            # None, would fail at its first use in Python, in a way the outside world decides).
            return Tm(_flatten_mon(bind([t], lambda cs: f"Py.Value.asOutside {par(cs[0])}", want)), True, want)
        if have == want or _same_shape(have, want):
            return Tm(t.code, t.mon, want)
        if have.kind == "gen" and want.kind in ("iter", "any"):
            # A generator kept as a value: the object its call made (Py.newGenObj).
            obj = self.__dict__.get("gen_objs", {}).get(t.code)
            if obj is None:
                raise Unsupported("generator-object", have.lean())
            return Tm(obj.code, obj.mon, want)
        if have.kind == "list" and want.kind == "iter":
            v = self.coerce(t, ANY)
            return Tm(v.code, v.mon, want)
        if have.kind in ("iter", "any") and want.kind == "iter":
            return Tm(t.code, t.mon, want)
        if have.kind == "iter" and want.kind == "any":
            return Tm(t.code, t.mon, want)
        if have.kind == "iter" and want.kind == "list":
            # Taken whole: every item, in order (a generator object run to its end).
            self.res.needs_funcs = True
            el = want.args[0]
            r = Tm(_flatten_mon(bind([t], lambda cs: f"Py.Gen.toList (Py.Value.iterGen {par(cs[0])})", lst(ANY))),
                   True, lst(ANY))
            return self.coerce(r, want)
        if want.kind == "opt" and have.kind == "unit":
            return bind([t], lambda cs: "none", want) if t.mon else Tm("none", False, want)
        if want.kind == "opt" and have.kind in ("any", "ext") and want.args[0].kind in ("any", "ext"):
            # ``re.Match | None`` arrives as a Value: its None is Lean's ``none``.
            return bind([t], lambda cs: f"(Py.Value.toOption {par(cs[0])})", want)
        if want.kind == "opt" and (have == want.args[0] or _same_shape(have, want.args[0])):
            return bind([t], lambda cs: f"(some {cs[0]})", want)
        if have.kind == "opt" and (have.args[0] == want or _same_shape(have.args[0], want)):
            return bind([t], lambda cs: f"(Py.narrow {par(cs[0])})", want)
        if want.kind == "exc" and have.kind == "ref" and have.pyname in self.tr.classes and \
                self.tr.is_exception(self.tr.classes[have.pyname]):
            # An exception object on the heap, as an exception value: its message, and the object.
            info = self.tr.classes[have.pyname]
            return Tm(_flatten_mon(bind([t], lambda cs: f"Py.excOfObj {lean_str(info.name)} {self.mro_code(info)} "
                                        f"{par(cs[0])}", want)), True, want)
        if want.kind == "ext" and have.kind == "exc" and self.tr.is_outside_exception(want.name):
            # A caught exception taken as an outside exception class (`URLError`): the exception
            # as a value; its attributes are read from it (member: Py.Value.excAttr).
            return bind([t], lambda cs: f"(Py.Value.exc {par(cs[0])})", want)
        if want.kind in ("any", "ext", "ref") and have.kind in ("any", "ext", "ref"):
            return Tm(t.code, t.mon, want)
        if want.kind in ("ext", "ref") and have.kind == "unit":
            return bind([t], lambda cs: "Py.Value.none", want)
        if want.kind == "ext":
            raise Unsupported("coerce", f"{have.lean()} → outside object {want.name}")
        if have.kind == "ext":
            raise Unsupported("coerce", f"outside object {have.name} → {want.lean()}")
        if have.kind == "cref" and want.kind not in ("cref", "any"):
            # A heap container read as a value: what it holds now (every level).
            inner = opt(have.args[0]) if have.pyname == "opt" else have.args[0]
            snap = Tm(_flatten_mon(bind([t], lambda cs: f"(do let __d ← Py.deref {par(cs[0])}; "
                                        f"(Py.fromValue __d : Py.M {inner.lean()}))", inner)), True, inner)
            return self.coerce(snap, want) if inner != want else snap
        if want.kind == "any" and have.kind == "list" and have.name == "tuple":
            return bind([t], lambda cs: f"(Py.Value.tuple (({cs[0]} : {have.lean()}).map Py.toValue))", ANY)
        if want.kind == "any" and have.kind != "any":
            return bind([t], lambda cs: f"(Py.toValue ({cs[0]} : {have.lean()}))", ANY)
        if have.kind == "any" and want.kind != "any":
            return Tm(_flatten_mon(bind([t], lambda cs: f"(Py.fromValue {par(cs[0])} : Py.M {want.lean()})", want)),
                      True, want)
        if want.kind == "float" and have.kind in ("int", "bool"):
            ii = self.coerce(t, INT) if have.kind == "bool" else t
            return bind([ii], lambda cs: f"(Float.ofInt {par(cs[0])})", FLOAT)
        if want.kind == "int" and have.kind == "bool":
            return bind([t], lambda cs: f"(if {cs[0]} then 1 else 0)", INT)
        if want.kind == "list" and have.kind == "list" and have.args[0].kind == "unit":
            return Tm(t.code, t.mon, want)  # []
        if want.kind == "dict" and have.kind == "dict" and have.args and \
                (have.args[0].kind == "unit" or have.args[1].kind == "unit"):
            return Tm(t.code, t.mon, want)  # `{}`: mypy gave it no element types
        if want.kind == "list" and have.kind == "tuple" and all(
                a == want.args[0] or _same_shape(a, want.args[0]) for a in have.args):
            n = len(have.args)
            return bind([t], lambda cs: _tuple_to_list(cs[0], n), want)
        if want.kind == "tuple" and have.kind == "list" and len(want.args) >= 2 and all(
                a == have.args[0] or _same_shape(a, have.args[0]) for a in want.args):
            # A sequence where a fixed tuple is declared (`tuple(...)` of a generator): its items,
            # when there are that many; another length is outside what the declared type states.
            xs = [f"__x{_fresh()}" for _ in want.args]
            src = f"(← {t.code})" if t.mon else par(t.code)
            return Tm(f"(do match {src} with | [{', '.join(xs)}] => pure ({', '.join(xs)}) "
                      f"| _ => Py.Value.castError \"a sequence of another length than declared\" Py.Value.none)",
                      True, want)
        if want.kind == "opt" and have.kind == "opt" and have.args[0].kind == "unit":
            return Tm("none", t.mon, want) if not t.mon else bind([t], lambda cs: "none", want)
        if have.kind == "unit" and want.kind == "unit":
            return t
        if want.kind == "tuple" and have.kind == "tuple" and len(want.args) == len(have.args):
            # Part by part (`(None, why)` where `(str | None, str)` is wanted).
            n, v = len(have.args), f"__t{_fresh()}"
            parts = [self.coerce(Tm(_tuple_proj(v, i, n), False, have.args[i]), want.args[i]) for i in range(n)]
            inner = bind(parts, lambda cs: "(" + ", ".join(cs) + ")", want)
            body = inner.code if inner.mon else f"pure {par(inner.code)}"
            head = f"let {v} ← {t.code}" if t.mon else f"let {v} := {par(t.code)}"
            if not (t.mon or inner.mon):
                return Tm(f"(let {v} := {par(t.code)}; {inner.code})", False, want)
            return Tm(f"(do {head}; {body})", True, want)
        if have.kind == want.kind and want.kind in ("list", "opt"):
            # Element by element (`List Int` where `List (Option Int)` is wanted; `Option Int` to
            # `Option Float`).
            x = f"__x{_fresh()}"
            el = self.coerce(Tm(x, False, have.args[0]), want.args[0])
            src = f"(← {t.code})" if t.mon else par(t.code)
            if not el.mon:
                code = f"({src}.map (fun {x} => {el.code}))"
                return Tm(f"(do pure {code})", True, want) if t.mon else Tm(code, False, want)
            if want.kind == "list":
                return Tm(f"(do ({src}).mapM (fun {x} => {el.code}))", True, want)
            return Tm(f"(do match {src} with | some {x} => some <$> {el.code} | none => pure none)", True, want)
        if want.kind == "opt" and have.kind not in ("opt", "unit", "any"):
            # A value where an Optional is wanted: converted, then `some`.
            inner = self.coerce(t, want.args[0])
            return bind([inner], lambda cs: f"(some {cs[0]})", want)
        if _dynamic(have) or _dynamic(want):
            # Containers with dynamic parts: through `Py.Value`, which checks each element.
            return Tm(_flatten_mon(bind([t], lambda cs: f"(Py.fromValue (Py.toValue ({cs[0]} : {have.lean()})) : "
                                        f"Py.M {want.lean()})", want)), True, want)
        raise Unsupported("coerce", f"{have.lean()} → {want.lean()}")

    def format_spec(self, v: Tm, spec: Tm) -> Tm:
        """`format(v, spec)`: CPython's format mini-language (Builtins.lean, `Py.Fmt`)."""
        fn = {"int": "Py.formatInt", "bool": "Py.formatBool", "float": "Py.formatFloat",
              "str": "Py.formatStr", "any": "Py.Value.format"}.get(v.ty.kind)
        if fn is None and v.ty.kind == "opt" and v.ty.args[0].kind in ("int", "bool", "float", "str"):
            v, fn = self.coerce(v, ANY), "Py.Value.format"  # None's own: TypeError for a spec
        if fn is None:
            raise Unsupported("format-spec", v.ty.lean())
        return Tm(_flatten_mon(bind([v, spec], lambda cs: f"{fn} {par(cs[0])} {par(cs[1])}", STR)), True, STR)

    # ---------------------------------------------------------------- calls
    def call(self, e: N.CallExpr) -> Tm:
        callee = e.callee
        # f-string pieces: '{:{}}'.format(value, spec) and ''.join([...]).
        if isinstance(callee, N.MemberExpr) and isinstance(callee.expr, N.StrExpr):
            fmt = callee.expr.value
            if callee.name == "format" and fmt in ("{:{}}", "{!r:{}}", "{!s:{}}") and len(e.args) == 2:
                spec = e.args[1]
                v = self.expr(e.args[0])
                if fmt == "{!r:{}}":
                    v = self.repr_call(v)
                elif fmt == "{!s:{}}":
                    v = self.str_call(v)
                if isinstance(spec, N.StrExpr) and spec.value == "":
                    return self.to_str(v)
                return self.format_spec(v, self.expr_as(spec, STR))
            if callee.name == "join" and len(e.args) == 1:
                arg = e.args[0]
                if fmt == "" and isinstance(arg, N.ListExpr):
                    parts = [self.to_str(self.expr(a)) for a in arg.items]
                    return bind(parts, lambda cs: "(" + " ++ ".join(cs) + ")" if cs else '""', STR)
        if isinstance(callee, N.MemberExpr) and isinstance(callee.expr, N.NameExpr) and \
                callee.expr.name == getattr(self, "cls_param", None):
            # `cls.other(...)` in a classmethod: the class's own classmethod or staticmethod (a
            # subclass that overrides it would make it a dispatch: refused).
            info = self.cls_info
            sym = info.get(callee.name)
            node = sym.node.func if sym is not None and isinstance(sym.node, N.Decorator) else \
                (sym.node if sym is not None else None)
            if isinstance(node, N.FuncDef) and (node.is_class or node.is_static) and \
                    node.fullname in self.tr.funcs and not self.tr.overridden(info, callee.name):
                return self.call_function(node.fullname, [], e.args, e, kinds=e.arg_kinds, names=e.arg_names,
                                          skip_first=node.is_class)
            raise Unsupported("cls-call", f"{info.fullname}.{callee.name}")
        if isinstance(callee, N.NameExpr) and callee.name == getattr(self, "cls_param", None):
            return self.construct(self.cls_info, e)
        if isinstance(callee, N.NameExpr) and self.locals.get(callee.name, UNIT).kind == "fn":
            return self.local_call(callee.name, e)
        if isinstance(callee, N.NameExpr) and callee.name in self.locals and \
                self.locals[callee.name].kind in ("any", "ext") and \
                (self.locals[callee.name].kind == "any" or self.locals[callee.name].name == "callable"):
            # A callable held in a local (`handler(event)`): called as a value (Py.callValue).
            return self.ext_call_expr("callable.__call__", e, None, recv=self.expr(callee))
        if isinstance(callee, (N.NameExpr, N.MemberExpr)) and callee.fullname == "dataclasses.replace":
            return self.dataclass_replace(e)
        if isinstance(callee, N.NameExpr):
            node = callee.node
            fn = callee.fullname
            if fn == "typing.cast" and len(e.args) == 2 and e.arg_kinds == [N.ARG_POS, N.ARG_POS]:
                # `cast(T, x)`: x itself (nothing is checked or converted at run time).
                return self.coerce(self.expr(e.args[1]), self.mtype(e))
            if fn and fn.startswith("builtins.") and not (isinstance(node, N.TypeInfo) and self.tr.is_exception(node)):
                try:
                    return self.builtin_call(fn[len("builtins."):], e)
                except Unsupported as ex:
                    if not ex.key.startswith(("builtin:", "builtin-kwargs:")) or fn not in EFFECTFUL_BUILTINS:
                        raise
                    return self.ext_call_expr(fn, e, self.target(callee.name, []))
            if isinstance(node, N.TypeInfo) and node.fullname == "types.MappingProxyType" and \
                    len(e.args) == 1 and e.arg_kinds == [N.ARG_POS]:
                # A read-only view of a dict nothing else holds: reads see exactly the dict.
                d = self.expr(e.args[0])
                if d.ty.kind == "dict":
                    return d
            if isinstance(node, N.TypeInfo) and node.fullname.startswith("builtins.") and \
                    self.tr.is_exception(node):
                return self.exc_value(node, e)
            if isinstance(node, N.TypeInfo) and node.fullname not in self.tr.classes:
                return self.ext_call_expr(node.fullname, e, self.target(callee.name, []), kind="new")
            if isinstance(node, N.TypeInfo) and node.fullname in self.tr.classes and self.tr.is_strsub(node):
                # `NothingStarted(x)`: str(x), tagged with the class.
                if len(e.args) > 1 or any(k != N.ARG_POS for k in e.arg_kinds):
                    raise Unsupported("strsub-arguments", node.fullname)
                txt = self.str_call(self.expr(e.args[0])) if e.args else Tm('""', False, STR)
                return bind([txt], lambda cs: f'(Py.Value.record {lean_str(node.fullname)} [("__str__", Py.Value.str {par(cs[0])})])',
                            ANY)
            if isinstance(node, N.TypeInfo):
                return self.construct(node, e)
            if isinstance(node, (N.FuncDef, N.Decorator, N.OverloadedFuncDef)) and fn and \
                    fn.split(".")[0] not in SRC_PACKAGES:
                return self.ext_call_expr(fn, e, self.target(callee.name, []))
            if isinstance(node, N.Var) and node.type is not None and \
                    isinstance(get_proper_type(node.type), T.CallableType):
                f = self.expr(callee)
                return self.ext_call_expr("callable.__call__", e, None, recv=f)
            if isinstance(node, (N.FuncDef, N.Decorator, N.OverloadedFuncDef)):
                f = node.func if isinstance(node, N.Decorator) else node
                full = f.fullname if not isinstance(node, N.OverloadedFuncDef) else node.fullname
                return self.call_function(full, [], e.args, e, kinds=e.arg_kinds, names=e.arg_names)
            vt = get_proper_type(node.type) if isinstance(node, N.Var) and node.type is not None else None
            if isinstance(vt, T.Instance) and vt.type.get("__call__") is not None:
                # A variable holding an object with `__call__`: a src/ class's object calls its
                # `__call__` (by its class at run time when subclasses override it); a Protocol's
                # (a callback type) is whatever callable it holds, called as a value.
                info = vt.type
                recv = self.expr(callee)
                if info.is_protocol or info.fullname not in self.tr.classes or recv.ty.kind != "ref":
                    return self.ext_call_expr("callable.__call__", e, None, recv=self.coerce(recv, ANY))
                sym = info.get("__call__")
                assert sym is not None
                if isinstance(sym.node, (N.FuncDef, N.Decorator)):
                    f = sym.node.func if isinstance(sym.node, N.Decorator) else sym.node
                    if self.tr.overridden(info, "__call__"):
                        return self.dispatch(info, "__call__", recv, e)
                    return self.call_function(f.fullname, [recv], e.args, e, kinds=e.arg_kinds,
                                              names=e.arg_names, bound=True)
            raise Unsupported("call-name", fn or callee.name)
        if isinstance(callee, N.MemberExpr):
            # module.function(...)
            mp = self.module_path(callee.expr)
            if mp is not None and mp[2] == "copy" and callee.name in ("deepcopy", "copy") and \
                    len(e.args) == 1 and e.arg_kinds == [N.ARG_POS]:
                # A copy of a value: of its containers, every level (deepcopy) or the top one (copy).
                # Objects inside are not copied here (flagged: Py.Value.deepCopy).
                v = self.coerce(self.expr(e.args[0]), ANY)
                fn = "Py.Value.deepCopy" if callee.name == "deepcopy" else "Py.Value.shallowCopy"
                r = Tm(_flatten_mon(bind([v], lambda cs: f"{fn} {par(cs[0])}", ANY)), True, ANY)
                return self.coerce(r, self.mtype(e))
            if mp is not None and mp[2] == "weakref" and callee.name == "WeakSet" and not e.args:
                return Tm("[]", False, self.mtype(e))  # an empty set
            if mp is not None and mp[2] == "itertools" and callee.name in ("count", "islice") and \
                    all(k == N.ARG_POS for k in e.arg_kinds) and \
                    ((callee.name == "count" and len(e.args) <= 2) or (callee.name == "islice" and len(e.args) == 2)):
                # itertools' lazy counters, as the iterators they are (iterated: Py.Value.iterGen).
                vs = [self.expr(a) for a in e.args]
                if callee.name == "count":
                    st_ = self.coerce(vs[0], INT) if vs else Tm("0", False, INT)
                    sp_ = self.coerce(vs[1], INT) if len(vs) > 1 else Tm("1", False, INT)
                    r = bind([st_, sp_], lambda cs: f'(Py.Value.record "itertools.count" [("start", Py.Value.int {par(cs[0])}), '
                             f'("step", Py.Value.int {par(cs[1])})])', ANY)
                else:
                    it = self.coerce(vs[0], ANY)
                    stop = self.coerce(vs[1], ANY)
                    r = Tm(_flatten_mon(bind([it, stop], lambda cs: f'(do if !(Py.Value.isa {par(cs[1])} "int" || {par(cs[1])}.isNone) || '
                           f'(match {par(cs[1])} with | .int n => decide (n < 0) | _ => false) then Py.builtinRaise "ValueError" '
                           f'"Stop argument for islice() must be None or an integer: 0 <= x <= sys.maxsize." '
                           f'else pure (Py.Value.record "itertools.islice" [("it", {par(cs[0])}), ("stop", {par(cs[1])})]))', ANY)),
                           True, ANY)
                return Tm(r.code, r.mon, LTy("iter", (INT if callee.name == "count" else ANY,)))
            if mp is not None and mp[2] == "dataclasses" and callee.name == "fields" and len(e.args) == 1 and \
                    e.arg_kinds == [N.ARG_POS]:
                return self.dataclass_fields(e.args[0], e)
            if mp is not None and mp[2] == "bisect" and callee.name in ("insort", "insort_right") and \
                    len(e.args) >= 2 and e.arg_kinds[:2] == [N.ARG_POS, N.ARG_POS] and \
                    all(k == N.ARG_NAMED and nm == "key" for k, nm in zip(e.arg_kinds[2:], e.arg_names[2:], strict=True)):
                # `bisect.insort(a, x, key=…)` on a list of the model: CPython's, in place.
                a = e.args[0]
                ref = None
                if isinstance(a, N.NameExpr) and self.locals.get(a.name, ANY).kind == "cref":
                    ref = Tm(ident(a.name), False, self.locals[a.name])
                elif (fc := self.field_container(a, acquire=True)) is not None:
                    ref = fc[0]
                if ref is not None:
                    elt = ref.ty.args[0].args[0] if ref.ty.kind == "cref" else ANY
                    x = self.coerce(self.expr_as(e.args[1], elt), ANY)
                    key = "Option.none"
                    if len(e.args) == 3:
                        key = f"(some {self.key_fn(e.args[2], ANY)})"
                    rc = f"(← {ref.code})" if ref.mon else par(ref.code)
                    xc = f"(← {x.code})" if x.mon else par(x.code)
                    return Tm(f"(do let __a := {rc}; Py.bisectInsort __a {xc} {key})", True, UNIT)
            if mp is not None:
                glob, path, modname = mp
                node = callee.node
                if modname.split(".")[0] not in SRC_PACKAGES:
                    full = f"{modname}.{callee.name}"
                    kind = "new" if isinstance(node, N.TypeInfo) else "call"
                    return self.ext_call_expr(full, e, self.target(glob, path + [callee.name]), kind=kind)
                if isinstance(node, (N.FuncDef, N.Decorator)):
                    f = node.func if isinstance(node, N.Decorator) else node
                    return self.call_function(f.fullname, [], e.args, e, kinds=e.arg_kinds, names=e.arg_names)
                raise Unsupported("call-module-attr", callee.fullname or callee.name)
            if isinstance(callee.expr, N.NameExpr) and isinstance(callee.expr.node, N.TypeInfo):
                info = callee.expr.node
                sym = info.get(callee.name)
                if sym is not None and isinstance(sym.node, (N.FuncDef, N.Decorator)) and \
                        info.fullname in self.tr.classes:
                    f = sym.node.func if isinstance(sym.node, N.Decorator) else sym.node
                    if f.is_static or f.is_class:
                        if f.is_class and self.tr.overridden(info, callee.name):
                            raise Unsupported("virtual-call", f"{info.fullname}.{callee.name}")
                        return self.call_function(f.fullname, [], e.args, e, kinds=e.arg_kinds, names=e.arg_names,
                                                  skip_first=f.is_class)
                if info.fullname == "builtins.bytes" and callee.name == "fromhex" and len(e.args) == 1 and \
                        e.arg_kinds == [N.ARG_POS]:
                    h = self.expr_as(e.args[0], STR)
                    return Tm(_flatten_mon(bind([h], lambda cs: f"Py.Bytes.fromhex {par(cs[0])}", BYTES)), True, BYTES)
                if info.fullname.startswith("builtins."):
                    # `object.__setattr__(self, ...)` in a frozen record's `__post_init__` and the
                    # like: not an outside call, and not expressible on immutable records.
                    raise Unsupported("builtin-class-attr", f"{info.fullname}.{callee.name}")
                if info.fullname not in self.tr.classes:
                    # A method or constructor on an outside class: `Path.cwd()`.
                    return self.ext_call_expr(f"{info.fullname}.{callee.name}", e,
                                              self.target(callee.expr.name, [callee.name]))
                raise Unsupported("call-class-attr", f"{info.fullname}.{callee.name}")
            if isinstance(callee.expr, N.MemberExpr) and callee.name in MUTATING_METHODS and \
                    not self.outside_receiver(callee.expr):
                # `obj.items.pop()` and the like as a value: on the field's object, in place.
                r = self.field_op(callee.expr, callee.name, e.args)
                if r is not None:
                    return r
            if isinstance(callee.expr, N.NameExpr) and self.locals.get(callee.expr.name, ANY).kind == "cref" \
                    and callee.name in MUTATING_METHODS:
                return self.cref_mutation(callee.expr.name, callee.name, e.args)
            recv = self.expr(callee.expr)
            if recv.ty.kind == "ref" and recv.ty.pyname in self.tr.classes and \
                    (owner := self.tr.outside_owner(self.tr.classes[recv.ty.pyname], callee.name)) is not None:
                # A method the outside base class defines: an outside call on the object.
                if any(k not in (N.ARG_POS, N.ARG_NAMED) for k in e.arg_kinds):
                    return self.ext_kw_spread_call(f"{owner}.{callee.name}", "method", e, None, recv=recv)
                return self.ext(f"{owner}.{callee.name}", "method",
                                [recv] + [self.expr(a) for a, k in zip(e.args, e.arg_kinds, strict=True) if k == N.ARG_POS],
                                self.mtype(e), kwargs=[(nm, self.expr(a)) for a, k, nm in
                                                       zip(e.args, e.arg_kinds, e.arg_names, strict=True)
                                                       if k == N.ARG_NAMED])  # type: ignore[misc]
            if recv.ty.kind == "ref":
                info = self.tr.classes.get(recv.ty.pyname)
                sym = info.get(callee.name) if info else None
                if sym is not None and isinstance(sym.node, (N.FuncDef, N.Decorator)):
                    f = sym.node.func if isinstance(sym.node, N.Decorator) else sym.node
                    if info.is_protocol or self.tr.overridden(info, callee.name):
                        if f.is_property:
                            raise Unsupported("virtual-call", f"{info.fullname}.{callee.name}")
                        return self.dispatch(info, callee.name, recv, e)
                    if f.is_static:
                        return self.call_function(f.fullname, [], e.args, e, kinds=e.arg_kinds, names=e.arg_names)
                    return self.call_function(f.fullname, [recv], e.args, e, kinds=e.arg_kinds,
                                              names=e.arg_names, bound=True)
                found = self.heap_field(recv.ty.pyname, callee.name)
                if found is not None and (found[0].kind == "any" or
                                          (found[0].kind == "ext" and found[0].name == "callable")):
                    # A callable held in a field (`self._callback(event)`), typed or dynamic: called
                    # as a value (Py.callValue: a src/ function through the table; else outside).
                    f = self.coerce(self.expr(callee), found[0])
                    return self.ext_call_expr("callable.__call__", e, None, recv=f)
                raise Unsupported("method", f"{recv.ty.pyname}.{callee.name}")
            if recv.ty.kind == "user":
                info = self.tr.classes.get(recv.ty.pyname)
                sym = info.get(callee.name) if info else None
                if sym is not None and isinstance(sym.node, (N.FuncDef, N.Decorator)):
                    f = sym.node.func if isinstance(sym.node, N.Decorator) else sym.node
                    if f.is_static:
                        return self.call_function(f.fullname, [], e.args, e, kinds=e.arg_kinds, names=e.arg_names)
                    return self.call_function(f.fullname, [recv], e.args, e, kinds=e.arg_kinds,
                                              names=e.arg_names, bound=True)
                tres = self.tr.translate_type(recv.ty.pyname)
                ft = dict(tres.fields).get(callee.name) if tres.ok else None
                if ft is not None and (ft.kind == "any" or (ft.kind == "ext" and ft.name == "callable")):
                    f = bind([recv], lambda cs: f"{par(cs[0])}.{ident(callee.name)}", ft)
                    return self.ext_call_expr("callable.__call__", e, None, recv=f)
                raise Unsupported("method", f"{recv.ty.pyname}.{callee.name}")
            if recv.ty.kind == "ext":
                name = "callable.__call__" if recv.ty.name == "callable" else f"{recv.ty.name}.{callee.name}"
                if recv.ty.name == "callable":
                    raise Unsupported("method-of-callable", callee.name)
                return self.ext_call_expr(name, e, None, recv=recv, kind="method")
            return self.method_call(recv, callee.name, e)
        if isinstance(callee, N.SuperExpr):
            # ``super().m(args)``: the method next in the MRO, on ``self``.
            info = callee.info
            for base in (info.mro[1:] if info else []):
                if base.fullname not in self.tr.classes and not base.fullname.startswith("builtins.") \
                        and base.fullname not in ("abc.ABC", "typing.Generic") and not self.tr.is_exception(base):
                    # The first outside base takes it: its real method runs, whatever its stub
                    # declares (typeshed's threading.Event has no __init__; the class's does).
                    return self.super_outside(base, callee.name, e)
                sym = base.names.get(callee.name)
                if sym is None:
                    continue
                if base.fullname == "builtins.object":
                    if callee.name == "__init__":
                        return Tm("(pure ())", True, UNIT)
                    break
                if base.fullname.startswith("builtins.") and self.tr.is_exception(base) and callee.name == "__init__":
                    # `BaseException.__init__(*args)`: it sets `args`.
                    me = self.f.arguments[0].variable.name
                    if any(k != N.ARG_POS for k in e.arg_kinds):
                        raise Unsupported("super-call", "exception keywords")
                    vals = [self.coerce(self.expr(a), ANY) for a in e.args]
                    return Tm(_flatten_mon(bind(vals, lambda cs, me=me: f"Py.setAttr {ident(me)} \"args\" (Py.Value.tuple ["
                                                + ", ".join(cs) + "])", UNIT)) if any(v.mon for v in vals)
                              else f"Py.setAttr {ident(me)} \"args\" (Py.Value.tuple [" + ", ".join(v.code for v in vals) + "])",
                              True, UNIT)
                node = sym.node.func if isinstance(sym.node, N.Decorator) else sym.node
                if isinstance(node, N.FuncDef) and node.fullname in self.tr.funcs:
                    me = self.f.arguments[0].variable.name
                    return self.call_function(node.fullname, [Tm(ident(me), False, self.locals[me])], e.args, e,
                                              kinds=e.arg_kinds, names=e.arg_names, bound=True)
                if base.fullname not in self.tr.classes and not base.fullname.startswith("builtins."):
                    # `super().__init__(…)` into an outside base class: an outside call on `self`.
                    return self.super_outside(base, callee.name, e)
                break
            raise Unsupported("super-call", callee.name)
        if isinstance(callee, (N.IndexExpr, N.CallExpr, N.ConditionalExpr)):
            # A callable that is the value of an expression (`parsers[key](text)`,
            # `getincrementaldecoder("utf-8")(errors="replace")`): evaluated, then called as a
            # value, as a held callable is.
            f = self.expr(callee)
            if f.ty.kind in ("any", "ext"):
                # (an outside object called: its `__call__`, an outside call)
                return self.ext_call_expr("callable.__call__", e, None, recv=self.coerce(f, ANY))
        raise Unsupported("call-expr", type(callee).__name__)

    def dataclass_replace(self, e: N.CallExpr) -> Tm:
        """``dataclasses.replace(obj, f=v)``: a copy with those fields, checked by ``__post_init__``."""
        if e.args and e.arg_kinds[0] == N.ARG_POS and len(e.args) == 2 and e.arg_kinds[1] == N.ARG_STAR2:
            return self.replace_spread(e)
        if not e.args or e.arg_kinds[0] != N.ARG_POS or any(k != N.ARG_NAMED for k in e.arg_kinds[1:]):
            raise Unsupported("replace-args")
        obj = self.expr(e.args[0])
        if obj.ty.kind in ("any", "ref"):
            return self.dyn_replace(obj, e)
        return self.replace_on(obj, e)

    def dataclass_fields(self, a: N.Expression, e: N.CallExpr) -> Tm:
        """`dataclasses.fields(x)`: a dataclass record's fields in order, each a `Field` with its
        `name` (Py.Value.dataclassFields); anything else is CPython's TypeError."""
        v = self.coerce(self.expr(a), ANY)
        r = Tm(_flatten_mon(bind([v], lambda cs: f"Py.Value.dataclassFields {par(cs[0])}", ANY)), True, ANY)
        return self.coerce(r, self.mtype(e))

    def replace_spread(self, e: N.CallExpr) -> Tm:
        """`dataclasses.replace(x, **changes)` with the changes known at run time: by the record's
        own class, the fields named replaced (an unknown name is `__init__`'s TypeError), the record
        rebuilt from them, then its `__post_init__` (as `C(**fields)` does)."""
        obj = self.coerce(self.expr(e.args[0]), ANY)
        kw = self.expr(e.args[1])
        if kw.ty.kind == "dict" and kw.ty.args[0].kind == "str":
            kws = bind([kw], lambda cs: f"({par(cs[0])}.entries.map fun (k, v) => (k, Py.toValue v))", ANY)
        elif kw.ty.kind == "any":
            kws = Tm(_flatten_mon(bind([kw], lambda cs: f"Py.Value.kwItems {par(cs[0])}", ANY)), True, ANY)
        else:
            raise Unsupported("replace-of", kw.ty.lean())
        arms: list[str] = []
        for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
            tres = self.tr.translate_type(c.fullname)
            if not tres.ok or tres.kind != "record" or "dataclass" not in c.metadata:
                continue
            uty = LTy("user", name=lean_name(c.fullname), pyname=c.fullname)
            post = c.get("__post_init__")
            check = ""
            if post is not None and isinstance(post.node, N.FuncDef) and post.node.fullname in self.tr.funcs:
                chk = self.call_function(post.node.fullname, [Tm("__u", False, uty)], [], post.node, bound=True,
                                         coerce_result=False)
                check = (f"let __u ← {chk.code}; " if self.tr.rebuilds_self(c) else f"let _ ← {chk.code}; ")
            self.res.uses_types.add(c.fullname)
            arms.append(f"| .record {lean_str(c.fullname)} __fs => (do "
                        f"let __fs2 ← Py.Value.replaceFields {lean_str(c.name)} __fs __kws; "
                        f"let __u ← (Py.fromValue (Py.Value.record {lean_str(c.fullname)} __fs2) : Py.M {uty.lean()}); "
                        f"{check}pure (Py.toValue __u))")
        arms.append('| __v => Py.builtinRaise "TypeError" "replace() should be called on dataclass instances"')
        oc = f"(← {obj.code})" if obj.mon else par(obj.code)
        kc = f"(← {kws.code})" if kws.mon else par(kws.code)
        return self.coerce(Tm(f"(do let __o := {oc}; let __kws := {kc}; match __o with {' '.join(arms)})", True, ANY),
                           self.mtype(e))

    def dyn_replace(self, obj: Tm, e: N.CallExpr) -> Tm:
        """`dataclasses.replace(x, f=v)` on a dynamic value: by the record's own class (each src/
        record class with those fields), the copy made as for that class; any other value is
        CPython's TypeError."""
        want = self.mtype(e)
        names = set(e.arg_names[1:])
        arms: list[str] = []
        static = self.tr.classes.get(obj.ty.pyname) if obj.ty.kind == "ref" else None
        for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
            if static is not None and static not in c.mro:
                continue  # an object of a known class: only it and its subclasses
            tres = self.tr.translate_type(c.fullname)
            if tres.ok and tres.kind == "object" and "dataclass" in c.metadata and \
                    names <= {f for f, _ in tres.fields}:
                arm = self.heap_replace(c, tres, e)
                if arm is not None:
                    arms.append(arm)
                continue
            if not tres.ok or tres.kind != "record" or not names <= {f for f, _ in tres.fields}:
                continue
            uty = LTy("user", name=lean_name(c.fullname), pyname=c.fullname)
            try:
                r = self.replace_on(Tm("__u", False, uty), e)
            except Unsupported:
                continue
            rc = r.code if r.mon else f"pure {par(r.code)}"
            self.res.uses_types.add(c.fullname)
            arms.append(f"| .record {lean_str(c.fullname)} _ => (do let __u ← (Py.fromValue __o : Py.M {uty.lean()}); "
                        f"let __r ← {rc}; pure (Py.toValue __r))")
        if not arms:
            raise Unsupported("replace-of", "a dynamic value")
        arms.append('| __v => Py.builtinRaise "TypeError" "replace() should be called on dataclass instances"')
        oc = f"(← {obj.code})" if obj.mon else par(obj.code)
        return self.coerce(Tm(f"(do let __o := {oc}; match __o with {' '.join(arms)})", True, ANY), want)

    def heap_replace(self, c: N.TypeInfo, tres: TypeResult, e: N.CallExpr) -> str | None:
        """The `replace` arm for a mutable dataclass's object (`.ref`): a new object of its class,
        each field the change given or the old object's value (as `C(**fields)` reads them), then
        `__post_init__`. A field left out of `__init__`, or a written `__init__`, is not modelled."""
        attrs = c.metadata["dataclass"]["attributes"]
        if any(not a.get("is_in_init", True) for a in attrs):
            return None
        init = c.get("__init__")
        if init is not None and isinstance(init.node, N.FuncDef) and init.node.fullname in self.tr.funcs:
            return None
        fts = dict(tres.fields)
        # The changes first, as written (they are the call's arguments), then the fields read.
        pre = []
        for i, (name, a) in enumerate(zip(e.arg_names[1:], e.args[1:], strict=True)):
            v = self.coerce(self.expr_as(a, fts[name]), ANY)
            pre.append(f"let __c{i} ← {v.code}" if v.mon else f"let __c{i} := {par(v.code)}")
        changed = {name: f"__c{i}" for i, name in enumerate(e.arg_names[1:])}
        steps = []
        for name, _ in tres.fields:
            code = changed.get(name) or f"(← Py.getAttr __o {lean_str(name)})"
            steps.append(f"Py.setAttr __n {lean_str(name)} {code}")
        steps = pre + steps
        post = c.get("__post_init__")
        if post is not None and isinstance(post.node, N.FuncDef) and post.node.fullname in self.tr.funcs:
            check = self.call_function(post.node.fullname, [Tm("__n", False, ref_ty(c.fullname))], [], post.node,
                                       bound=True)
            steps.append(f"let _ ← {check.code}")
        self.res.uses_types.add(c.fullname)
        body = "; ".join([f"let __n ← Py.alloc {lean_str(c.fullname)}"] + steps + ["pure __n"])
        return f"| .ref {lean_str(c.fullname)} _ => (do {body})"

    def replace_on(self, obj: Tm, e: N.CallExpr) -> Tm:
        """`dataclasses.replace(obj, f=v)` with `obj` of a known record class."""
        if obj.ty.kind != "user":
            raise Unsupported("replace-of", obj.ty.lean())
        tres = self.tr.translate_type(obj.ty.pyname)
        if not tres.ok or tres.kind != "record":
            raise Unsupported("replace-of", obj.ty.pyname)
        fields = dict(tres.fields)
        news = []
        for a, nm in zip(e.args[1:], e.arg_names[1:], strict=True):
            if nm not in fields:
                raise Unsupported("replace-field", nm)
            news.append((nm, self.expr_as(a, fields[nm])))
        names = [n for n, _ in news]

        def build(cs: list[str]) -> str:
            return "{ " + par(cs[0]) + " with " + ", ".join(
                f"{ident(n)} := {c}" for n, c in zip(names, cs[1:], strict=True)) + " }"
        r = bind([obj] + [t for _, t in news], build, obj.ty)
        info = self.tr.classes[obj.ty.pyname]
        post = info.get("__post_init__")
        if post is not None and isinstance(post.node, N.FuncDef) and post.node.info.fullname != "builtins.object":
            check = self.call_function(post.node.fullname, [Tm("__o", False, obj.ty)], [], post.node, bound=True,
                                       coerce_result=False)
            oc = f"(← {r.code})" if r.mon else r.code
            if self.tr.rebuilds_self(info):
                return Tm(f"(do let __o := {oc}; {check.code})", True, obj.ty)  # the record it leaves
            return Tm(f"(do let __o := {oc}; let _ ← {check.code}; pure __o)", True, obj.ty)
        return r

    def ext_call_expr(self, name: str, e: N.CallExpr, target: dict | None, recv: Tm | None = None,
                      kind: str = "call") -> Tm:
        pos: list[Tm] = [] if recv is None else [recv]
        kw: list[tuple[str, Tm]] = []
        if N.ARG_STAR2 in e.arg_kinds:
            return self.ext_kw_spread_call(name, kind, e, target, recv)
        if N.ARG_STAR in e.arg_kinds and N.ARG_STAR2 not in e.arg_kinds:
            return self.ext_star_call(name, kind, e, target, recv)
        for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True):
            if k == N.ARG_POS:
                pos.append(self.expr(a))
            elif k == N.ARG_NAMED:
                kw.append((nm, self.expr(a)))
            else:
                raise Unsupported("ext-star-args", name)
        return self.ext(name, kind, pos, self.mtype(e), target, kw)

    def ext_kw_spread_call(self, name: str, kind: str, e: N.CallExpr, target: dict | None,
                           recv: Tm | None) -> Tm:
        """A call with `**d` among its arguments, to a callable value or an outside function: the
        positional values (`*xs` spread) and the keywords (each `**` dict's items in place) as made
        at run time, in the order written; a callable value binds them by its own parameters
        (Py.callValueKw), an outside call gets the keywords as one dict when there are any."""
        pos_parts: list[Tm] = []
        kw_parts: list[Tm] = []
        order: list[tuple[str, int]] = []
        for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True):
            t = self.expr(a)
            if k == N.ARG_POS:
                pos_parts.append(bind([self.coerce(t, ANY)], lambda cs: f"[{par(cs[0])}]", lst(ANY)))
                order.append(("p", len(pos_parts) - 1))
            elif k == N.ARG_STAR:
                it = self.iterable_of(t)
                pos_parts.append(bind([it], lambda cs: f"({par(cs[0])}.map Py.toValue)", lst(ANY)))
                order.append(("p", len(pos_parts) - 1))
            elif k == N.ARG_NAMED:
                kw_parts.append(bind([self.coerce(t, ANY)], lambda cs, nm=nm: f"[({lean_str(nm)}, {par(cs[0])})]", ANY))
                order.append(("k", len(kw_parts) - 1))
            else:
                if t.ty.kind == "dict" and t.ty.args[0].kind == "str":
                    kw_parts.append(bind([t], lambda cs: f"({par(cs[0])}.entries.map fun (k, v) => (k, Py.toValue v))",
                                         ANY))
                elif t.ty.kind == "any":
                    kw_parts.append(Tm(_flatten_mon(bind([t], lambda cs: f"Py.Value.kwItems {par(cs[0])}", ANY)), True,
                                       ANY))
                else:
                    raise Unsupported("call-**-of", t.ty.lean())
                order.append(("k", len(kw_parts) - 1))
        # Every part evaluated in the order written, then the call.
        lines: list[str] = []
        pnames: list[str] = []
        knames: list[str] = []
        if recv is not None:
            # The callee (or receiver) first, as Python evaluates it.
            rv = self.coerce(recv, ANY)
            lines.append(f"let __recv ← {rv.code}" if rv.mon else f"let __recv := {par(rv.code)}")
            pnames.append("[__recv]")
        for which, i in order:
            t = pos_parts[i] if which == "p" else kw_parts[i]
            v = f"__a{_fresh()}"
            lines.append(f"let {v} ← {t.code}" if t.mon else f"let {v} := {t.code}")
            (pnames if which == "p" else knames).append(v)
        posl = " ++ ".join(pnames) or "[]"
        kwl = " ++ ".join(knames) or "[]"
        ret = self.mtype(e)
        site = self.res.ext.setdefault(name, {"kind": kind, "ret": ret.json(), "raises": [], "targets": []})
        draw = self.draw_type() if ret.kind == "any" else None
        if draw is not None and draw.kind != "any":
            site.setdefault("draw", draw.json())  # (the tests draw answers as this: draw_type)
        for cls, mro in (c for frame in self.handlers for c in frame):
            if [cls, mro] not in site["raises"]:
                site["raises"].append([cls, mro])
        if target is not None and target not in site["targets"]:
            site["targets"].append(target)
        if name == "callable.__call__":
            self.res.needs_funcs = True
            call = f"(match {posl} with | __f :: __p => Py.callValueKw __f __p ({kwl}) | [] => pure Py.Value.none)"
        else:
            call = f"Py.extKw {lean_str(name)} ({posl}) ({kwl})"
        return self.coerce(Tm("(do " + "; ".join(lines + [call]) + ")", True, ANY), ret)

    def ext_star_call(self, name: str, kind: str, e: N.CallExpr, target: dict | None, recv: Tm | None) -> Tm:
        """An outside call with `*xs` among its arguments (`Group(*parts)`): the arguments as one list
        made at run time — each spread iterable's items in place, in order, then any keywords."""
        pieces: list[Tm] = [] if recv is None else [Tm(f"[{self.coerce(recv, ANY).code}]", recv.mon, lst(ANY))]
        if recv is not None and recv.mon:
            raise Unsupported("ext-star-args", "an effectful receiver")
        kws: list[tuple[str, Tm]] = []
        for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True):
            if k == N.ARG_POS:
                pieces.append(bind([self.coerce(self.expr(a), ANY)], lambda cs: f"[{cs[0]}]", lst(ANY)))
            elif k == N.ARG_STAR:
                it = self.iterable(a)
                pieces.append(bind([it], lambda cs: f"({par(cs[0])}.map Py.toValue)", lst(ANY)))
            elif k == N.ARG_NAMED:
                kws.append((nm, self.coerce(self.expr(a), ANY)))
        if kws:
            names_ = [k for k, _ in kws]
            pieces.append(bind([t for _, t in kws], lambda cs: "[Py.Value.dict [" + ", ".join(
                f"(Py.Value.str {lean_str(k)}, {c})" for k, c in zip(names_, cs, strict=True)) + "]]", lst(ANY)))
        ret = self.mtype(e)
        site = self.res.ext.setdefault(name, {"kind": kind, "ret": ret.json(), "raises": [], "targets": []})
        draw = self.draw_type() if ret.kind == "any" else None
        if draw is not None and draw.kind != "any":
            site.setdefault("draw", draw.json())  # (the tests draw answers as this: draw_type)
        for cls, mro in (c for frame in self.handlers for c in frame):
            if [cls, mro] not in site["raises"]:
                site["raises"].append([cls, mro])
        if target is not None and target not in site["targets"]:
            site["targets"].append(target)
        if name == "callable.__call__":
            self.res.needs_funcs = True

            def build(cs: list[str]) -> str:
                return f"(match {' ++ '.join(par(c) for c in cs)} with | __f :: __a => Py.callValue __f __a " \
                       f'| [] => Py.builtinRaise "TypeError" "nothing to call")'
        else:
            def build(cs: list[str]) -> str:
                return f"Py.ext {lean_str(name)} ({' ++ '.join(par(c) for c in cs)})"
        r = bind(pieces, build, ANY)
        return self.coerce(Tm(_flatten_mon(r) if r.mon else r.code, True, ANY), ret)

    def call_function(self, full: str, pre: list[Tm], args: list[N.Expression], e: N.Expression,
                      kinds: list[N.ArgKind] | None = None, names: list[str | None] | None = None,
                      bound: bool = False, coerce_result: bool = True, skip_first: bool = False,
                      named_pre: dict[str, Tm] | None = None) -> Tm:
        if full not in self.tr.funcs:
            raise Unsupported("call:" + full)
        f = self.tr.funcs[full]
        if not isinstance(f.type, T.CallableType):
            raise Unsupported("call-unannotated", full)
        self.res.calls.add(full)
        params = f.arguments[1:] if skip_first else f.arguments
        offset = 1 if bound or (_owner(f) is not None and f.info.fullname != "builtins.object"
                                 and not f.is_static and pre) else 0
        ct = f.type
        arg_types = ct.arg_types[1:] if skip_first else ct.arg_types
        kinds = kinds or [N.ARG_POS] * len(args)
        names = names or [None] * len(args)

        io = self.tr.inout_params(full)

        def want_of(i: int) -> LTy:
            if i == 0 and offset and pre:
                return pre[0].ty
            p = params[i]
            t = self.tr.ty(arg_types[i], full)
            if p.variable.name in io:
                return self.tr.cref_of(arg_types[i], full)
            if p.kind == N.ARG_STAR:
                return lst(t)
            if p.kind == N.ARG_STAR2:
                return LTy("dict", (STR, t))
            return t

        # The call's own arguments, evaluated left to right as Python does, before binding.
        evals: list[tuple[str, Tm]] = []  # (temp, value) for the arguments with effects
        given: list[Tm] = []
        mon_count = sum(1 for a in args if True)
        for a in args:
            t = self.expr(a)
            if t.mon and mon_count > 1:
                v = f"__c{_fresh()}"
                evals.append((v, t))
                t = Tm(v, False, t.ty)
            given.append(t)
        if evals and any(p.mon for p in pre):
            # The receiver (`self._bridge` in `self._bridge.submit(a, b)`) is evaluated before the
            # arguments, as Python does: ahead of them too.
            pre = list(pre)
            first: list[tuple[str, Tm]] = []
            for i, p in enumerate(pre):
                if p.mon:
                    v = f"__p{_fresh()}"
                    first.append((v, p))
                    pre[i] = Tm(v, False, p.ty)
            evals = first + evals
        if any(k in (N.ARG_STAR, N.ARG_STAR2) for k in kinds):
            if f.is_generator:
                raise Unsupported("generator-call-spread", full)
            if io:
                raise Unsupported("inout-call-spread", full)
            tms_code = self.bind_at_run_time(full, f, params, pre, given, kinds, names, want_of, offset)
            ret = self.tr.ret_ty(full, ct)
            body = "; ".join(f"let {v} ← {t.code}" for v, t in evals)
            code = f"(do {body + '; ' if body else ''}{tms_code} : Py.M {ret.lean()})"
            res = Tm(code, True, ret)
            if coerce_result and isinstance(e, (N.CallExpr, N.MemberExpr)):
                try:
                    return self.coerce(res, self.mtype(e))
                except Unsupported:
                    return res
            return res

        # A static call shape: bind at translation time, by the same rules (§6.3.4).
        slots: list[Tm | None] = [None] * len(params)
        for i, p in enumerate(pre):
            slots[i] = p
        positional = [i for i, p in enumerate(params) if p.kind in (N.ARG_POS, N.ARG_OPT)]
        star = next((i for i, p in enumerate(params) if p.kind == N.ARG_STAR), None)
        star2 = next((i for i, p in enumerate(params) if p.kind == N.ARG_STAR2), None)
        extra_pos: list[Tm] = []
        extra_kw: list[tuple[str, Tm]] = []
        pos = len(pre)
        error = ""
        src_of: dict[int, int] = {}  # slot -> the call argument filling it
        for ai, (t, k, nm) in enumerate(zip(given, kinds, names, strict=False)):
            if k == N.ARG_POS:
                if pos < len(positional):
                    slots[positional[pos]] = t
                    src_of[positional[pos]] = ai
                elif star is not None:
                    extra_pos.append(t)
                else:
                    error = error or f"{f.name}() takes {len(positional)} positional arguments"
                pos += 1
            else:
                match = next((i for i, p in enumerate(params) if p.variable.name == nm and not p.pos_only
                              and p.kind not in (N.ARG_STAR, N.ARG_STAR2)), None)
                if match is not None:
                    if slots[match] is not None:
                        error = error or f"{f.name}() got multiple values for argument '{nm}'"
                    slots[match] = t
                    src_of[match] = ai
                elif star2 is not None:
                    extra_kw.append((nm, t))
                else:
                    error = error or f"{f.name}() got an unexpected keyword argument '{nm}'"
        for nm, tm in (named_pre or {}).items():
            match = next((i for i, p in enumerate(params) if p.variable.name == nm), None)
            if match is None:
                if star2 is None:
                    raise Unsupported("call-kwargs-into-**", full)
                extra_kw.append((nm, tm))
            else:
                slots[match] = tm
        tms: list[Tm] = []
        for i, (p, sl) in enumerate(zip(params, slots, strict=False)):
            want = want_of(i)
            if i == star:
                elems = [self.coerce(x, want.args[0]) for x in extra_pos]
                tms.append(bind(elems, lambda cs: "[" + ", ".join(cs) + "]", want))
                continue
            if i == star2:
                vals = [self.coerce(x, want.args[1]) for _, x in extra_kw]
                ks = [k for k, _ in extra_kw]
                tms.append(bind(vals, lambda cs, ks=ks: "(Py.Dict.ofList [" + ", ".join(
                    f"({lean_str(k)}, {c})" for k, c in zip(ks, cs, strict=True)) + "])", want))
                continue
            if want.kind == "cref" and not (i == 0 and offset and pre):
                tms.append(self.inout_arg(args[src_of[i]] if i in src_of else None, sl, want, p))
                continue
            if sl is None:
                if p.initializer is None:
                    error = error or f"{f.name}() missing 1 required argument: '{p.variable.name}'"
                    tms.append(Tm("default", False, want))
                    continue
                sl = self.default_value(p.initializer, want)
            tms.append(self.coerce(sl, want))
        if error:
            # mypy rejects such calls, so src/ has none; Python raises after evaluating the arguments.
            body = "; ".join(f"let _ ← {t.code}" for t in given if t.mon)
            ret = self.tr.ret_ty(full, ct)
            return Tm(f"(do {body + '; ' if body else ''}Py.builtinRaise \"TypeError\" {lean_str(error)} : Py.M {ret.lean()})",
                      True, ret)
        if f.is_generator:
            # A generator: the call builds it and runs nothing. Its arguments' effects happen, in
            # order, when it is iterated (Py.Gen.after), which is at once for every consumer in src/.
            elem = self.generator_item(ct.ret_type, full)
            gret = self.generator_result(ct.ret_type, full)
            layers = list(evals)
            codes = []
            for t in tms:
                if t.mon:
                    v = f"__v{_fresh()}"
                    layers.append((v, t))
                    codes.append(v)
                else:
                    codes.append(t.code)
            code = f"{lean_name(full)} " + " ".join(par(c) for c in codes) if codes else lean_name(full)
            after = "Py.GenR.after" if gret is not None else "Py.Gen.after"
            for v, t in reversed(layers):
                code = f"({after} {t.code} (fun {v} => {code}))"
            # Kept as a value instead (a field, an `Iterator` argument): the generator object, its
            # arguments evaluated now, as Python's call does (Py.newGenObj).
            try:
                vals = [self.coerce(t_, ANY) for t_ in tms]
                obj = Tm(_flatten_mon(bind(vals, lambda cs: f"Py.newGenObj {lean_str(full)} [" + ", ".join(cs) + "]",
                                          ANY)), True, ANY)
                if evals:
                    lets = "; ".join(f"let {v} ← {t.code}" for v, t in evals)
                    obj = Tm(f"(do {lets}; {obj.code})", True, ANY)
                self.__dict__.setdefault("gen_objs", {})[par(code)] = obj
                self.res.gen_values.add(full)
            except Unsupported:
                pass
            return Tm(par(code), False, LTy("gen", (elem,) if gret is None else (elem, gret)))
        ret = self.tr.ret_ty(full, ct)
        r = bind(tms, lambda cs: f"{lean_name(full)} " + " ".join(par(c) for c in cs) if cs else lean_name(full), ret)
        res = Tm(_flatten_mon(r) if r.mon else r.code, True, ret)
        if evals:
            body = "; ".join(f"let {v} ← {t.code}" for v, t in evals)
            res = Tm(f"(do {body}; {res.code} : Py.M {ret.lean()})", True, ret)
        if coerce_result and isinstance(e, (N.CallExpr, N.MemberExpr)) and not (
                full in self.tr.tagged_str() and getattr(self, "keep_tagged_expr", None) is e) and \
                full not in self.tr.alias_returns():
            # (references, alias_returns: kept as they are; each use reads them as it needs)
            # (a tagged string stays a value where it goes on as one: a tagged local, a tagged return)
            try:
                return self.coerce(res, self.mtype(e))
            except Unsupported:
                return res
        return res

    def bind_at_run_time(self, full: str, f: N.FuncDef, params: list[N.Argument], pre: list[Tm],
                         given: list[Tm], kinds: list[N.ArgKind], names: list[str | None],
                         want_of: Callable[[int], LTy], offset: int) -> str:
        """A call with `*` or `**`: its shape is known only at run time, so the arguments are bound
        by `Py.bindArgs` (Python's binding, §6.3.4) over dynamic values, then cast to the parameters'
        types. `pre` (a bound receiver) takes the first parameters."""
        rest = list(enumerate(params))[len(pre):]
        kind_of = {N.ARG_POS: "posOrKw", N.ARG_OPT: "posOrKw", N.ARG_STAR: "varPos",
                   N.ARG_NAMED: "kwOnly", N.ARG_NAMED_OPT: "kwOnly", N.ARG_STAR2: "varKw"}
        specs = []
        for i, p in rest:
            k = "posOnly" if p.pos_only and p.kind in (N.ARG_POS, N.ARG_OPT) else kind_of[p.kind]
            dflt = "none"
            if p.initializer is not None:
                d = self.default_value(p.initializer, want_of(i))
                dflt = f"some {par(self.coerce(d, ANY).code)}"
            specs.append(f"{{ name := {lean_str(p.variable.name)}, kind := .{k}, dflt := {dflt} }}")
        pos_parts: list[str] = []
        kw_parts: list[str] = []
        for t, k, nm in zip(given, kinds, names, strict=False):
            if k == N.ARG_POS:
                pos_parts.append(f"[{self.coerce(t, ANY).code}]")
            elif k == N.ARG_STAR:
                it = self.iterable_of(t)
                pos_parts.append(f"({par(it.code)}.map Py.toValue)")
            elif k == N.ARG_NAMED:
                kw_parts.append(f"[({lean_str(nm)}, {self.coerce(t, ANY).code})]")
            else:
                if t.ty.kind != "dict" or t.ty.args[0].kind != "str":
                    raise Unsupported("call-**-of", t.ty.lean())
                kw_parts.append(f"({par(t.code)}.entries.map fun (k, v) => (k, Py.toValue v))")
        posl = " ++ ".join(pos_parts) or "[]"
        kwl = " ++ ".join(kw_parts) or "[]"
        casts = []
        for j, (i, _) in enumerate(rest):
            casts.append(f"(← (Py.fromValue (__s.getD {j} Py.Value.none) : Py.M {want_of(i).lean()}))")
        pre_code = [par(p.code) for p in pre]
        call = lean_name(full) + "".join(" " + c for c in pre_code + casts)
        return (f"let __s ← Py.bindArgs {lean_str(f.name)} [{', '.join(specs)}] ({posl}) ({kwl}); "
                f"{call}")

    def inout_arg(self, a: N.Expression | None, val: Tm | None, want: LTy, p: N.Argument) -> Tm:
        """An argument for a parameter the callee mutates: a heap container of the caller is passed
        itself; a fresh value goes on the heap for the call (no one else can see it); anything
        else could be seen through another name, so it is refused."""
        none = lambda x: isinstance(x, N.NameExpr) and x.fullname == "builtins.None"  # noqa: E731
        if want.pyname == "opt" and (none(a) or (a is None and p.initializer is not None and none(p.initializer))):
            return Tm("Py.Value.none", False, want)  # an optional container given as None
        if a is None:
            if p.initializer is None:
                raise Unsupported("inout-missing", p.variable.name)
            d = self.coerce(self.default_value(p.initializer, want.args[0]), ANY)
            return Tm(f"(Py.box {lean_str(want.name)} {par(d.code)})", True, want)
        if isinstance(a, N.NameExpr) and self.locals.get(a.name, ANY).kind == "cref":
            return Tm(ident(a.name), False, want)
        if self._is_fresh_container(a) and val is not None:
            v = self.coerce(self.coerce(val, want.args[0]), ANY)
            return Tm(_flatten_mon(bind([v], lambda cs: f"Py.box {lean_str(want.name)} {par(cs[0])}", want)),
                      True, want)
        raise Unsupported("inout-arg", type(a).__name__)

    def iterable_of(self, t: Tm) -> Tm:
        """A translated value as a list, for `*` at a call."""
        if t.ty.kind == "list":
            return t
        if t.ty.kind == "tuple" and len(set(t.ty.args)) == 1:
            return bind([t], lambda cs: _tuple_to_list(cs[0], len(t.ty.args)), lst(t.ty.args[0]))
        raise Unsupported("call-*-of", t.ty.lean())

    def param_spec(self, f: N.FuncItem, types: dict[str, LTy]) -> str | None:
        """`f`'s parameters as a Lean `List Py.Param` (name, kind, default as a value)."""
        kind_of = {N.ARG_POS: "posOrKw", N.ARG_OPT: "posOrKw", N.ARG_STAR: "varPos",
                   N.ARG_NAMED: "kwOnly", N.ARG_NAMED_OPT: "kwOnly", N.ARG_STAR2: "varKw"}
        specs = []
        try:
            for p in f.arguments:
                n = p.variable.name
                if n not in types:
                    continue  # a classmethod's `cls`
                k = "posOnly" if p.pos_only and p.kind in (N.ARG_POS, N.ARG_OPT) else kind_of[p.kind]
                dflt = "none"
                if p.initializer is not None:
                    t = types[n].args[0] if types[n].kind == "cref" else types[n]
                    dflt = f"some {par(self.coerce(self.default_value(p.initializer, t), ANY).code)}"
                specs.append(f"{{ name := {lean_str(n)}, kind := .{k}, dflt := {dflt} }}")
        except Unsupported:
            return None
        return "[" + ", ".join(specs) + "]"

    def default_value(self, init: N.Expression, want: LTy) -> Tm:
        t = self.expr_as(init, want)
        if t.mon:
            raise Unsupported("effectful-default")
        return t

    def construct(self, info: N.TypeInfo, e: N.CallExpr) -> Tm:
        if self.tr.is_exception(info):
            return self.exc_value(info, e)
        tres = self.tr.translate_type(info.fullname) if info.fullname in self.tr.classes else None
        if tres is None:
            raise Unsupported("construct:" + info.fullname)
        if not tres.ok:
            raise Unsupported("class:" + info.fullname, tres.reason)
        if tres.kind == "enum":
            raise Unsupported("enum-call")
        if tres.kind == "object":
            return self.construct_object(info, e)
        if tres.kind != "record":
            raise Unsupported("construct-plain-class", info.fullname)
        self.res.uses_types.add(info.fullname)
        fields = tres.fields
        vals, kw = self.construct_args(e, [f for f, _ in fields])
        tms = []
        for name, ft in fields:
            if name in vals:
                tms.append(self.expr_as(vals[name], ft))
            else:
                tms.append(self.field_from(info, name, ft, kw))
        ln = lean_name(info.fullname)
        names_ = [ident(n) for n, _ in fields]
        ty = LTy("user", name=ln, pyname=info.fullname)
        obj = bind(tms, lambda cs: "({ " + ", ".join(f"{n} := {c}" for n, c in zip(names_, cs, strict=False)) +
                   f" }} : {ln})", ty)
        if kw is not None:
            oc = f"(← {obj.code})" if obj.mon else obj.code
            obj = Tm(f"(do let __o := {oc}; {self.kw_check(info, [f for f, _ in fields], vals, kw)}; pure __o)",
                     True, ty)
        post = info.get("__post_init__")
        if post is not None and isinstance(post.node, N.FuncDef) and post.node.info.fullname != "builtins.object":
            # ``__post_init__`` runs on the new object; it may only check (raise), not assign.
            check = self.call_function(post.node.fullname, [Tm("__o", False, ty)], [], post.node, bound=True,
                                       coerce_result=False)
            oc = f"(← {obj.code})" if obj.mon else obj.code
            if self.tr.rebuilds_self(info):
                return Tm(f"(do let __o := {oc}; {check.code})", True, ty)  # the record it leaves
            return Tm(f"(do let __o := {oc}; let _ ← {check.code}; pure __o)", True, ty)
        return obj

    def construct_object(self, info: N.TypeInfo, e: N.CallExpr) -> Tm:
        """``C(args)`` for a heap class: a fresh object, then ``__init__`` (written or a
        dataclass's), then ``__post_init__``."""
        self.res.uses_types.add(info.fullname)
        ty = ref_ty(info.fullname)
        obj = Tm("__o", False, ty)
        init = info.get("__init__")
        steps: list[str] = []
        written = init is not None and isinstance(init.node, N.FuncDef) and \
            init.node.fullname in self.tr.funcs
        if written:
            call = self.call_function(init.node.fullname, [obj], e.args, e, kinds=e.arg_kinds,
                                      names=e.arg_names, bound=True, coerce_result=False)
            steps.append(f"let _ ← {call.code}")
        elif self.tr.is_record(info):
            tres = self.tr.translate_type(info.fullname)
            vals, kw = self.construct_args(e, [f for f, _ in tres.fields])
            for name, ft in tres.fields:
                v = self.expr_as(vals[name], ft) if name in vals else self.field_from(info, name, ft, kw)
                vv = self.coerce(v, ANY)
                code = f"(← {vv.code})" if vv.mon else par(vv.code)
                steps.append(f"Py.setAttr __o {lean_str(name)} {code}")
            if kw is not None:
                steps.append(self.kw_check(info, [f for f, _ in tres.fields], vals, kw))
            post = info.get("__post_init__")
            if post is not None and isinstance(post.node, N.FuncDef) and post.node.fullname in self.tr.funcs:
                check = self.call_function(post.node.fullname, [obj], [], post.node, bound=True)
                steps.append(f"let _ ← {check.code}")
        elif e.args:
            raise Unsupported("construct-without-init", info.fullname)
        body = "; ".join([f"let __o ← Py.alloc {lean_str(info.fullname)}"] + steps + ["pure __o"])
        return Tm(f"(do {body})", True, ty)

    def construct_args(self, e: N.CallExpr, fields: list[str]) -> tuple[dict[str, N.Expression], Tm | None]:
        """A dataclass constructor's arguments by field, and its `**mapping` (at most one, a pure
        term: a variable) as a `Py.Dict String Py.Value`."""
        vals: dict[str, N.Expression] = {}
        star: N.Expression | None = None
        pos = 0
        for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=False):
            if k == N.ARG_POS:
                if pos >= len(fields):
                    raise Unsupported("construct-star", "too many positional arguments")
                vals[fields[pos]] = a
                pos += 1
            elif k == N.ARG_NAMED:
                vals[nm] = a
            elif k == N.ARG_STAR2 and star is None:
                star = a
            else:
                raise Unsupported("construct-star")
        if star is None:
            return vals, None
        d = self.expr(star)
        if d.ty.kind != "dict" or d.ty.args[0].kind != "str":
            raise Unsupported("construct-star", d.ty.lean())
        d = self.coerce(d, LTy("dict", (STR, ANY)))
        if d.mon:
            raise Unsupported("construct-star", "an effectful mapping")
        return vals, d

    def kw_check(self, info: N.TypeInfo, fields: list[str], vals: dict[str, N.Expression], kw: Tm) -> str:
        """The binding CPython does once every argument is evaluated: a key that is no field or
        that the call also names, or a required field nobody gives, is its TypeError."""
        required = []
        for f in fields:
            if f in vals:
                continue
            try:
                self.field_default(info, f)
            except Unsupported as u:
                if u.key != "missing-field":
                    raise
                required.append(f)
        lst_ = lambda xs: "[" + ", ".join(lean_str(x) for x in xs) + "]"  # noqa: E731
        return (f"Py.kwCheck {lst_([f for f in fields if f not in vals])} {lst_(sorted(vals))} "
                f"{lst_(required)} {par(kw.code)}")

    def field_from(self, info: N.TypeInfo, name: str, ft: LTy, kw: Tm | None) -> Tm:
        """A field the call does not name: from the `**mapping` if it has the key, else the default
        (a required field the mapping lacks: kw_check's TypeError, checked after)."""
        try:
            dflt: Tm | None = self.coerce(self.field_default(info, name), ft)
        except Unsupported as u:
            if kw is None or u.key != "missing-field":
                raise
            dflt = None
        if kw is None:
            assert dflt is not None
            return dflt
        got = self.coerce(Tm("__x", False, ANY), ft)
        got_c = got.code if got.mon else "pure " + par(got.code)
        miss = (dflt.code if dflt.mon else "pure " + par(dflt.code)) if dflt is not None else "pure default"
        return Tm(f"(do match {par(kw.code)}.get? {lean_str(name)} with | some __x => {got_c} | none => {miss})",
                  True, ft)

    def factory_default(self, info: N.TypeInfo, name: str, f: N.Expression) -> Tm:
        """`field(default_factory=f)`: `f()`, called afresh for each object made. A src/ class is
        constructed with its own defaults; an outside function (`time.time`) is an outside call,
        whose stand-in the tests install where the dataclass's own module names it."""
        node = f.node if isinstance(f, (N.NameExpr, N.MemberExpr)) else None
        if isinstance(node, N.TypeInfo) and node.fullname in self.tr.classes:
            return self.construct(node, N.CallExpr(f, [], [], []))
        mp = self.module_path(f.expr) if isinstance(f, N.MemberExpr) else None
        if mp is not None and isinstance(node, (N.FuncDef, N.Decorator, N.OverloadedFuncDef)) and \
                mp[2].split(".")[0] not in SRC_PACKAGES:
            _glob, _path, modname = mp
            ft = self.tr.translate_type(info.fullname).fields
            ret = next(t for n, t in ft if n == name)
            # The dataclass holds the factory itself (taken when the class was made), in its
            # `__init__`: the tests install the stand-in there.
            target = {"factory": [info.fullname, name]}
            return self.ext(f"{modname}.{f.name}", "call", [], ret, target)
        raise Unsupported("field-default", f"{info.fullname}.{name}")

    def field_default(self, info: N.TypeInfo, name: str) -> Tm:
        for s in info.defn.defs.body:
            if isinstance(s, N.AssignmentStmt) and any(isinstance(lv, N.NameExpr) and lv.name == name
                                                       for lv in s.lvalues):
                rv = s.rvalue
                if isinstance(rv, N.TempNode):
                    break
                if isinstance(rv, N.CallExpr) and isinstance(rv.callee, N.NameExpr) and \
                        rv.callee.fullname == "dataclasses.field":
                    for a, nm in zip(rv.args, rv.arg_names, strict=False):
                        if nm == "default":
                            return self.expr(a)
                        if nm == "default_factory" and isinstance(a, N.NameExpr) and \
                                a.fullname in ("builtins.list", "builtins.dict", "builtins.tuple", "builtins.set"):
                            return Tm("[]" if a.fullname != "builtins.dict" else "Py.Dict.empty", False,
                                      LTy("list", (UNIT,)) if a.fullname != "builtins.dict" else LTy("dict", (UNIT, UNIT)))
                        if nm == "default_factory":
                            return self.factory_default(info, name, a)
                    raise Unsupported("field-default", f"{info.fullname}.{name}")
                return self.expr(rv)
        raise Unsupported("missing-field", f"{info.fullname}.{name}")

    # ---------------------------------------------------------------- builtins
    def key_fn(self, k: N.Expression, elt: LTy) -> str:
        """A `key=` function as a Lean `elt → Py.M Py.Value`: a lambda of one parameter, a builtin
        (`len`, `str`, `repr`, `abs`), or a `src/` function of one parameter."""
        x = f"__k{_fresh()}"
        if isinstance(k, N.LambdaExpr) and len(k.arguments) == 1 and k.arguments[0].kind == N.ARG_POS:
            pname = k.arguments[0].variable.name
            had, saved = pname in self.locals, self.locals.get(pname)
            self.locals[pname] = elt
            try:
                body = self.coerce(self.expr(k.expr()), ANY)
            finally:
                if had:
                    self.locals[pname] = saved  # type: ignore[assignment]
                else:
                    self.locals.pop(pname, None)
            code = body.code if body.mon else f"pure {par(body.code)}"
            return f"(fun ({ident(pname)} : {elt.lean()}) => ({code} : Py.M Py.Value))"
        if isinstance(k, N.NameExpr) and self.locals.get(k.name, UNIT).kind == "fn" and \
                len(self.locals[k.name].args) == 2:
            r = self.coerce(Tm(f"({ident(k.name)} {x})", True, self.locals[k.name].args[-1]), ANY)
            code = r.code if r.mon else f"pure {par(r.code)}"
            return f"(fun ({x} : {elt.lean()}) => ({code} : Py.M Py.Value))"
        if isinstance(k, N.NameExpr) and k.fullname in ("builtins.len", "builtins.str", "builtins.repr"):
            t = Tm(x, False, elt)
            r = {"builtins.len": lambda: self.dunder("Py.len", [t], INT),
                 "builtins.str": lambda: self.str_call(t),
                 "builtins.repr": lambda: self.repr_call(t)}[k.fullname]()
            v = self.coerce(r, ANY)
            code = v.code if v.mon else f"pure {par(v.code)}"
            return f"(fun ({x} : {elt.lean()}) => ({code} : Py.M Py.Value))"
        node = k.node if isinstance(k, (N.NameExpr, N.MemberExpr)) else None
        f = node.func if isinstance(node, N.Decorator) else node
        if isinstance(f, N.FuncDef) and f.fullname in self.tr.funcs and not isinstance(k, N.MemberExpr):
            r = self.coerce(self.call_function(f.fullname, [Tm(x, False, elt)], [], k, coerce_result=False), ANY)
            code = r.code if r.mon else f"pure {par(r.code)}"
            return f"(fun ({x} : {elt.lean()}) => ({code} : Py.M Py.Value))"
        raise Unsupported("key-function", type(k).__name__)

    def _ordered_class(self, full: str) -> bool:
        """A src/ class (or a base) defines an ordering (`__lt__` and the like, or a dataclass's
        `order=True`)."""
        info = self.tr.classes.get(full)
        if info is None:
            return True
        for b in info.mro:
            if any(d in b.names for d in ("__lt__", "__le__", "__gt__", "__ge__")) and b.fullname != "builtins.object":
                return True
            for dec in getattr(b.defn, "decorators", []):
                if isinstance(dec, N.CallExpr) and "order" in dec.arg_names:
                    return True
        return False

    def keyed_order(self, name: str, e: N.CallExpr) -> Tm:
        """`sorted(xs, key=…, reverse=…)`, `min(xs, key=…)`, `max(xs, key=…)`: Python's keyed
        sort (keys once each, in order; stable; `TypeError` on keys with no order) and extremes."""
        pos = [a for a, k in zip(e.args, e.arg_kinds, strict=True) if k == N.ARG_POS]
        kw = {nm: a for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True) if k == N.ARG_NAMED}
        if len(pos) != 1 or set(kw) - {"key", "reverse"} or (name != "sorted" and "reverse" in kw):
            raise Unsupported(f"{name}-arguments")
        it = self.iterable(pos[0])
        elt = it.ty.args[0]
        if "key" in kw and not (isinstance(kw["key"], N.NameExpr) and kw["key"].fullname == "builtins.None"):
            key = self.key_fn(kw["key"], elt)
        else:
            if any(self._ordered_class(u) for u in _user_types(elt)) or \
                    any(t.kind == "user" for t in _walk_ty(elt)):
                raise Unsupported(f"{name}-of", elt.lean())
            # (objects of src/ classes with no ordering of their own: as values they are refs,
            # which have none either, so comparing two is CPython's TypeError here too)
            v = self.coerce(Tm("__x", False, elt), ANY)
            key = f"(fun (__x : {elt.lean()}) => (pure {par(v.code)} : Py.M Py.Value))"
        if name == "sorted":
            rev = self.cond(kw["reverse"]) if "reverse" in kw else Tm("false", False, BOOL)
            out = lst(elt)
            return Tm(_flatten_mon(bind([it, rev], lambda cs: f"Py.sortByKey {key} {par(cs[1])} {par(cs[0])}", out)),
                      True, out)
        is_max = "true" if name == "max" else "false"
        return Tm(_flatten_mon(bind([it], lambda cs: f"Py.extremeByKey {key} {is_max} {par(cs[0])}", elt)), True, elt)

    def builtin_call(self, name: str, e: N.CallExpr) -> Tm:
        if name == "getattr" and len(e.args) in (2, 3) and isinstance(e.args[1], N.StrExpr) and \
                all(k == N.ARG_POS for k in e.arg_kinds) and (mp := self.module_path(e.args[0])) is not None and \
                mp[2].split(".")[0] not in SRC_PACKAGES:
            # `getattr(os, "O_NOFOLLOW", 0)`: the running interpreter's module attribute, an input
            # like `sys.platform`; absent there, the default.
            g = f"{mp[2]}.{e.args[1].value}"
            self.res.globals_read.add(g)
            want = self.mtype(e)
            if len(e.args) == 2:
                return self.coerce(Tm(f"(Py.readGlobal {lean_str(g)})", True, ANY), want)
            d = self.coerce(self.expr(e.args[2]), ANY)
            r = bind([d], lambda cs: f"Py.readGlobalOr {lean_str(g)} {par(cs[0])}", ANY)
            return self.coerce(Tm(_flatten_mon(r), True, ANY), want)
        if name in ("sorted", "min", "max") and any(nm in ("key", "reverse") for nm in e.arg_names if nm):
            return self.keyed_order(name, e)
        if any(k not in (N.ARG_POS,) for k in e.arg_kinds) and name not in ("sorted", "enumerate", "max", "min",
                                                                             "dict", "zip"):
            raise Unsupported("builtin-kwargs:" + name)
        if name == "isinstance" and len(e.args) == 2 and all(k == N.ARG_POS for k in e.arg_kinds):
            subject = e.args[0]
            if isinstance(subject, N.NameExpr) and subject.name in self.locals and \
                    self.locals[subject.name].kind in ("any", "ext", "ref"):
                # Test the value itself, not mypy's narrowed view of it (a `bool` narrowed to `int`
                # is still a `bool`).
                return self.isinstance(Tm(ident(subject.name), False, self.locals[subject.name]), e.args[1],
                                       subject)
            return self.isinstance(self.expr(subject), e.args[1], subject)
        args = [self.expr(a) for a in e.args if True]

        want_cache: list[LTy] = []

        def want_() -> LTy:
            if not want_cache:
                want_cache.append(self.mtype(e))
            return want_cache[0]
        if name == "len" and len(args) == 1:
            k = args[0].ty.kind
            if k == "tuple":
                return Tm(str(len(args[0].ty.args)), False, INT)
            if k == "ext":
                return self.ext(f"{args[0].ty.name}.__len__", "method", args, INT)
            if k == "list" and args[0].ty.name == "set":
                return bind(args, lambda cs: f"(Py.List.len {par(cs[0])})", INT)
            if self.has_instance(args[0].ty):
                return self.dunder("Py.len", args, INT)
            if k == "list":
                # A list or tuple whose items have no instance: its length is all `len` reads.
                return bind(args, lambda cs: f"({par(cs[0])}.length : Int)", INT)
            raise Unsupported("len-of", args[0].ty.lean())
        if name == "str" and len(args) == 1:
            return self.str_call(args[0])
        if name == "repr" and len(args) == 1:
            return self.repr_call(args[0])
        if name == "int" and len(args) == 1:
            if args[0].ty.kind == "str":
                return Tm(_flatten_mon(bind(args, lambda cs: f"Py.parseInt {par(cs[0])}", INT)), True, INT)
            if args[0].ty.kind == "int":
                return args[0]
            if args[0].ty.kind == "bool":
                return self.coerce(args[0], INT)
            if args[0].ty.kind == "any":
                return Tm(_flatten_mon(bind(args, lambda cs: f"Py.Value.toInt {par(cs[0])}", INT)), True, INT)
        if name == "float" and len(args) == 1 and args[0].ty.kind == "int":
            # CPython's OverflowError for an int too large for a float.
            return Tm(_flatten_mon(bind(args, lambda cs: f"Py.intToFloat {par(cs[0])}", FLOAT)), True, FLOAT)
        if name == "float" and len(args) == 1 and args[0].ty.kind in ("bool", "float"):
            return self.coerce(args[0], FLOAT)
        if name == "float" and len(args) == 1 and args[0].ty.kind == "str":
            return Tm(_flatten_mon(bind(args, lambda cs: f"Py.parseFloat {par(cs[0])}", FLOAT)), True, FLOAT)
        if name == "bytes" and len(args) == 1 and args[0].ty.kind in ("int", "bool"):
            # `bytes(n)`: n zero bytes; CPython's ValueError for a negative count.
            n = self.coerce(args[0], INT)
            return Tm(_flatten_mon(bind([n], lambda cs: f"(if ({cs[0]} : Int) < 0 then Py.builtinRaise \"ValueError\" "
                                        f"\"negative count\" else pure (⟨List.replicate (Int.toNat ({cs[0]} : Int)) 0⟩ : Py.Bytes))",
                                        BYTES)), True, BYTES)
        if name in ("int", "float") and len(args) == 1 and args[0].ty.kind == "ext" and \
                args[0].ty.name != "callable":
            # Of an outside object (`int(ip)`): its own `__int__` / `__float__`, an outside call.
            return self.ext(f"{args[0].ty.name}.__{name}__", "method", [args[0]], INT if name == "int" else FLOAT)
        if name == "float" and len(args) == 1 and args[0].ty.kind == "any":
            return Tm(_flatten_mon(bind(args, lambda cs: f"Py.Value.toFloat {par(cs[0])}", FLOAT)), True, FLOAT)
        if name == "int" and len(args) == 1 and args[0].ty.kind == "float":
            return Tm(_flatten_mon(bind(args, lambda cs: f"Py.floatToInt {par(cs[0])}", INT)), True, INT)
        if name == "round" and len(args) == 2 and args[0].ty.kind == "float" and args[1].ty.kind == "int" \
                and all(k == N.ARG_POS for k in e.arg_kinds):
            return Tm(_flatten_mon(bind(args, lambda cs: f"Py.roundDigits {par(cs[0])} {par(cs[1])}", FLOAT)),
                      True, FLOAT)
        if name == "round" and len(args) == 1 and args[0].ty.kind == "float":
            return Tm(_flatten_mon(bind(args, lambda cs: f"Py.roundHalfEven {par(cs[0])}", INT)), True, INT)
        if name == "abs" and len(args) == 1 and args[0].ty.kind == "float":
            return bind(args, lambda cs: f"(Float.abs {par(cs[0])})", FLOAT)
        if name in ("min", "max") and len(args) == 2 and {a.ty.kind for a in args} <= {"int", "float"} \
                and "float" in {a.ty.kind for a in args} and all(k == N.ARG_POS for k in e.arg_kinds):
            fs = [self.coerce(a, FLOAT) for a in args]
            return bind(fs, lambda cs: f"(Py.f{name} {par(cs[0])} {par(cs[1])})", FLOAT)
        if name == "bool" and len(args) == 1:
            return self.cond(e.args[0])
        if name in ("list", "tuple") and len(args) == 1 and args[0].ty.kind == "ext":
            # CPython's list()/tuple() ask for the length as a size hint, after taking the iterator.
            h = args[0]
            hint = self.ext(f"{h.ty.name}.__len__", "method", [Tm("__h", False, h.ty)], INT)
            elems = self.ext(f"{h.ty.name}.__iter__", "method", [Tm("__h", False, h.ty)], lst(self.iter_elem(e.args[0])))
            hc = f"(← {h.code})" if h.mon else h.code
            # CPython's list_extend: iter(x) first, then the length hint, then the elements.
            r = Tm(f"(do let __h := {hc}; let __xs ← {elems.code}; let _ ← {hint.code}; pure __xs)", True, elems.ty)
            return self.coerce(r, want_())
        if name in ("list", "tuple") and len(args) == 1 and args[0].ty.kind == "gen":
            # list(g()): the generator run to its end, its items in order (nothing runs in between).
            g = args[0]
            gc = f"(Py.GenR.toGen {par(g.code)})" if len(g.ty.args) == 2 else par(g.code)
            return self.coerce(Tm(f"(Py.Gen.toList {gc})", True, lst(g.ty.args[0])), want_())
        if name in ("list", "tuple") and len(args) == 1:
            it = self.iterable(e.args[0])
            return self.coerce(Tm(it.code, it.mon, it.ty), want_())
        if name in ("list", "tuple") and not args:
            return Tm("[]", False, want_())
        if name in ("set", "frozenset") and len(args) == 1:
            it = self.iterable(e.args[0])
            w = want_()
            src_el = it.ty.args[0]
            if w.kind == "list" and w.args and w.args[0].kind in ("any", "ext", "ref") and \
                    src_el.kind not in ("any", "ext", "ref"):
                # Items of a known type into a set of values: each as a value.
                return bind([it], lambda cs: f"(Py.dedup ({par(cs[0])}.map (fun (x : {src_el.lean()}) => "
                            f"Py.toValue x)))", w)
            return bind([it], lambda cs: f"(Py.dedup {par(cs[0])})", w)
        if name in ("set", "frozenset") and not args:
            return Tm("[]", False, want_())
        if name == "dict" and not args:
            return Tm("Py.Dict.empty", False, want_())
        if name == "dict":
            return self.dict_call(e)
        if name == "sorted" and len(args) == 1:
            if any(n not in (None,) for n in e.arg_names):
                if e.arg_names[1:] and all(nm == "key" for nm in e.arg_names[1:]):
                    pass
                raise Unsupported("sorted-key")
            it = self.iterable(e.args[0])
            if it.ty.args[0].kind not in ("str", "int"):
                return self.keyed_order("sorted", e)
            return bind([it], lambda cs: f"(Py.sorted {par(cs[0])})", want_())
        if name in ("any", "all") and len(e.args) == 1 and isinstance(e.args[0], N.GeneratorExpr):
            q = self.quantifier(name, e.args[0])
            if q is not None:
                return q
        if name in ("any", "all") and len(args) == 1:
            it = args[0]
            if it.ty.kind != "list":
                it = self.iterable(e.args[0])
            elt = it.ty.args[0]
            pred = "id" if elt.kind == "bool" else "Py.truthy"
            return bind([it], lambda cs: f"({par(cs[0])}.{name} {pred})", BOOL)
        if name in ("min", "max") and len(args) == 2 and all(a.ty.kind == "int" for a in args) and \
                all(k == N.ARG_POS for k in e.arg_kinds):
            return bind(args, lambda cs: f"({name} {par(cs[0])} {par(cs[1])})", INT)
        if name in ("min", "max") and len(args) >= 2 and all(k == N.ARG_POS for k in e.arg_kinds) and \
                all(a.ty.kind in ("int", "float", "bool", "str", "any") for a in args) and \
                any(a.ty.kind == "any" for a in args):
            # `max(0, pos - 40)` with a dynamic value: Python's (the first extreme item kept; an
            # item replaces it only when strictly beyond it, by the values' own ordering).
            vs = [self.coerce(a, ANY) for a in args]
            r = Tm(_flatten_mon(bind(vs, lambda cs: f"Py.Value.extreme {lean_str(name)} [" + ", ".join(cs) + "]", ANY)),
                   True, ANY)
            return self.coerce(r, self.mtype(e))
        if name in ("min", "max") and len(e.args) == 2 and e.arg_kinds == [N.ARG_POS, N.ARG_NAMED] and \
                e.arg_names[1] == "default":
            # `min(xs, default=d)`: the default is evaluated with the arguments, first; it is the
            # answer for no items.
            it = self.iterable(e.args[0])
            el = it.ty.args[0]
            if el.kind not in ("int", "str", "float"):
                raise Unsupported(f"{name}-of", el.lean())
            want = self.mtype(e)
            d = self.coerce(args[1], el) if want == el or _same_shape(want, el) else None
            fn = f"Py.f{name}?" if el.kind == "float" else f"Py.{name}?"
            if d is not None:
                return Tm(_flatten_mon(bind([it, d], lambda cs: f"(match {par(cs[0])} with | [] => pure {par(cs[1])} "
                                            f"| __xs => {fn} __xs)", el)), True, el)
            dv = self.coerce(args[1], ANY)
            r = Tm(_flatten_mon(bind([it, dv], lambda cs: f"(match {par(cs[0])} with | [] => pure {par(cs[1])} "
                                     f"| __xs => do pure (Py.toValue (← {fn} __xs)))", ANY)), True, ANY)
            return self.coerce(r, want)
        if name in ("min", "max") and len(args) == 1 and all(k == N.ARG_POS for k in e.arg_kinds):
            it = self.iterable(e.args[0])
            if it.ty.args[0].kind == "float":
                return Tm(_flatten_mon(bind([it], lambda cs: f"Py.f{name}? {par(cs[0])}", FLOAT)), True, FLOAT)
            if it.ty.args[0].kind not in ("int", "str"):
                raise Unsupported(f"{name}-of", it.ty.lean())
            return Tm(_flatten_mon(bind([it], lambda cs: f"Py.{name}? {par(cs[0])}", it.ty.args[0])), True,
                      it.ty.args[0])
        if name == "sum" and len(args) == 1:
            it = self.iterable(e.args[0])
            if it.ty.args[0].kind in ("any", "float") or (it.ty.args[0].kind == "bool"):
                vs = bind([it], lambda cs: f"({par(cs[0])}.map Py.toValue)", lst(ANY))
                r = Tm(_flatten_mon(bind([vs], lambda cs: f"Py.Value.sumOf {par(cs[0])}", ANY)), True, ANY)
                return self.coerce(r, self.mtype(e))
            if it.ty.args[0].kind != "int":
                raise Unsupported("sum-of", it.ty.lean())
            return bind([it], lambda cs: f"(Py.sum {par(cs[0])})", INT)
        if name == "abs" and len(args) == 1 and args[0].ty.kind == "int":
            return bind(args, lambda cs: f"(Int.natAbs {par(cs[0])} : Int)", INT)
        if name == "range" and len(args) == 3:
            return Tm(_flatten_mon(bind([self.coerce(a, INT) for a in args], lambda cs: f"Py.rangeStep {par(cs[0])} {par(cs[1])} {par(cs[2])}",
                                        lst(INT))), True, lst(INT))
        if name == "range" and 1 <= len(args) <= 2:
            if len(args) == 1:
                return bind(args, lambda cs: f"(Py.range 0 {par(cs[0])})", lst(INT))
            return bind(args, lambda cs: f"(Py.range {par(cs[0])} {par(cs[1])})", lst(INT))
        if name == "enumerate" and len(args) >= 1:
            it = self.iterable(e.args[0])
            ety = lst(LTy("tuple", (INT, it.ty.args[0])))
            if len(args) == 2:
                return bind([it, args[1]], lambda cs: f"(Py.List.enumerate {par(cs[0])} {par(cs[1])})", ety)
            return bind([it], lambda cs: f"(Py.List.enumerate {par(cs[0])})", ety)
        if name == "zip" and len(e.args) == 3 and e.arg_names[2] == "strict" and \
                isinstance(e.args[2], N.NameExpr) and e.args[2].fullname in ("builtins.True", "builtins.False"):
            a = self.iterable(e.args[0])
            b = self.iterable(e.args[1])
            t = lst(LTy("tuple", (a.ty.args[0], b.ty.args[0])))
            if e.args[2].fullname == "builtins.False":
                return bind([a, b], lambda cs: f"(List.zip {par(cs[0])} {par(cs[1])})", t)
            return Tm(_flatten_mon(bind([a, b], lambda cs: f"Py.zipStrict {par(cs[0])} {par(cs[1])}", t)), True, t)
        if name == "zip" and len(args) == 2:
            a = self.iterable(e.args[0])
            b = self.iterable(e.args[1])
            return bind([a, b], lambda cs: f"(List.zip {par(cs[0])} {par(cs[1])})",
                        lst(LTy("tuple", (a.ty.args[0], b.ty.args[0]))))
        if name == "map" and len(e.args) == 2 and all(k == N.ARG_POS for k in e.arg_kinds):
            # `map(f, xs)` consumed whole (as a generator expression is, see the `for` check): each
            # item through `f` in order, its first exception the call's.
            it = self.iterable(e.args[1])
            f = self.key_fn(e.args[0], it.ty.args[0])
            r = Tm(_flatten_mon(bind([it], lambda cs: f"{par(cs[0])}.mapM {f}", lst(ANY))), True, lst(ANY))
            return self.coerce(r, lst(self.iter_elem(e)))
        if name == "reversed" and len(args) == 1:
            p = get_proper_type(self.tr.types.get(e.args[0]))
            if args[0].ty.kind == "ext" and isinstance(p, T.Instance) and p.type.get("__reversed__") is not None:
                # An outside object declaring `__reversed__` (a deque): CPython's reversed() calls it.
                return self.ext(f"{args[0].ty.name}.__reversed__", "method", [args[0]], lst(self.iter_elem(e.args[0])))
            it = self.iterable(e.args[0])
            return bind([it], lambda cs: f"({par(cs[0])}.reverse)", it.ty)
        if name == "ord" and len(args) == 1 and args[0].ty.kind == "str":
            return Tm(_flatten_mon(bind(args, lambda cs: f"Py.ord {par(cs[0])}", INT)), True, INT)
        if name == "chr" and len(args) == 1 and args[0].ty.kind in ("int", "bool"):
            i = self.coerce(args[0], INT)
            return Tm(_flatten_mon(bind([i], lambda cs: f"Py.chr {par(cs[0])}", STR)), True, STR)
        if name == "next" and len(e.args) in (1, 2) and all(k == N.ARG_POS for k in e.arg_kinds):
            want = self.mtype(e)
            if args[0].ty.kind == "ext" and len(e.args) == 1:
                # An outside iterator: its own `__next__` (StopIteration when it is done).
                return self.ext(f"{args[0].ty.name}.__next__", "method", [args[0]], want)
            it = self.iterable(e.args[0])
            if it.mon and isinstance(e.args[0], N.GeneratorExpr):
                # Taking every item first would run the rest of the generator's work, which
                # Python's next() never does.
                raise Unsupported("next-lazy-generator")
            elem = it.ty.args[0]
            if len(e.args) == 1:
                first = Tm(_flatten_mon(bind([it], lambda cs: f'(match ({par(cs[0])}).head? with | some __x => pure __x '
                                             f'| none => Py.builtinRaise "StopIteration" "")', elem)), True, elem)
                return self.coerce(first, want)
            # The arguments in order (the iterable, then the default), then next() takes the first.
            d = self.coerce(self.expr(e.args[1]), want)
            x = self.coerce(Tm("__x", False, elem), want)
            xc = x.code if x.mon else f"pure {par(x.code)}"
            dh = f"let __d ← {d.code}" if d.mon else f"let __d := {par(d.code)}"
            ih = f"let __i ← {it.code}" if it.mon else f"let __i := {par(it.code)}"
            return Tm(f"(do {ih}; {dh}; match __i.head? with | some __x => {xc} | none => pure __d)", True, want)
        if name == "type" and len(args) == 1:
            # `type(x)`: x's class, as CPython's class object for it (`builtins.type`, by name).
            v = self.coerce(args[0], ANY)
            return bind([v], lambda cs: f"(Py.Value.typeOf {par(cs[0])})", ANY)
        if name == "callable" and len(args) == 1:
            # `callable(x)`: a function, method or class; an object whose class has `__call__`
            # (src/ classes, by name); an outside object (its stand-in is callable).
            calls = sorted(c.fullname for c in self.tr.classes.values()
                           if any("__call__" in b.names for b in c.mro if b.fullname != "builtins.object"))
            v = self.coerce(args[0], ANY)
            lst_ = "[" + ", ".join(lean_str(c) for c in calls) + "]"
            return bind([v], lambda cs: f"(Py.Value.isCallable {par(cs[0])} {lst_})", BOOL)
        if name == "object" and not e.args:
            # `object()`: a new object, only ever itself. A module's sentinel is named by the
            # constant holding it; one made in a function is a new object on the heap.
            cn = getattr(self, "const_name", None)
            if cn is not None:
                return Tm(f'(Py.Value.record "builtins.object" [("__id__", Py.Value.str {lean_str(cn)})])', False, ANY)
            return Tm('(Py.alloc "builtins.object")', True, ANY)
        if name == "iter" and len(args) == 1:
            # `iter(x)`: x's iterator (Py.iter), an object of its own that `next` advances.
            v = self.coerce(args[0], ANY)
            r = Tm(_flatten_mon(bind([v], lambda cs: f"Py.iter {par(cs[0])}", ANY)), True, ANY)
            return self.coerce(r, self.mtype(e))
        if name == "hasattr" and len(e.args) == 2 and isinstance(e.args[1], N.StrExpr):
            # `hasattr(x, "name")`: reading it raises no AttributeError (any other exception goes on).
            self.handlers.append([("AttributeError", ["AttributeError", "Exception", "BaseException"])])
            try:
                read = self.getattr_call(args[0], e.args[1].value, None, e, want=ANY)
            finally:
                self.handlers.pop()
            return Tm(f"(do try (do let _ ← {read.code}; pure true) catch __e => "
                      f"if __e.isa \"AttributeError\" then pure false else throw __e)", True, BOOL)
        if name == "getattr" and len(e.args) in (2, 3) and isinstance(e.args[1], N.StrExpr):
            return self.getattr_call(args[0], e.args[1].value, args[2] if len(args) == 3 else None, e)
        if name == "getattr" and len(e.args) in (2, 3) and args[0].ty.kind == "ref" and \
                args[0].ty.pyname in self.tr.classes and all(k == N.ARG_POS for k in e.arg_kinds):
            return self.getattr_computed(args[0], self.coerce(args[1], STR), args[2] if len(args) == 3 else None, e)
        if name == "getattr" and len(e.args) in (2, 3) and args[0].ty.kind == "any" and \
                all(k == N.ARG_POS for k in e.arg_kinds):
            # `getattr(x, name[, default])` with a computed name on a dynamic value: a record's field
            # or a heap object's attribute by that name (AttributeError: the default, if given).
            v = self.coerce(args[0], ANY)
            k = self.coerce(args[1], STR)
            parts = [v, k] + ([self.coerce(args[2], ANY)] if len(args) == 3 else [])
            def build(cs: list[str]) -> str:
                read = f"Py.Value.getAttrNamed {par(cs[0])} {par(cs[1])}"
                if len(cs) == 3:
                    return (f"(try {read} catch __e => if __e.isa \"AttributeError\" then pure {par(cs[2])} "
                            f"else throw __e)")
                return read
            r = Tm(_flatten_mon(bind(parts, build, ANY)), True, ANY)
            return self.coerce(r, self.mtype(e))
        if name == "setattr" and len(args) == 3 and args[0].ty.kind == "ref" and args[0].ty.pyname in self.tr.classes:
            # `setattr(obj, name, value)` on a src/ object: stored under the name (arguments first, in
            # order). A class that decides attribute assignment itself (a property with a setter,
            # `__setattr__`, slots) is refused.
            info = self.tr.classes[args[0].ty.pyname]
            subs = [c for c in self.tr.classes.values() if info in c.mro]
            readonly: set[str] = set()
            for c in subs:
                bases = [b for b in c.mro if b.fullname != "builtins.object"]
                if any("__setattr__" in b.names or "__slots__" in b.names for b in bases) or any(
                        isinstance(sym.node, N.OverloadedFuncDef) for b in bases for sym in b.names.values()):
                    raise Unsupported("builtin:setattr", f"{c.fullname} decides attribute assignment itself")
                # A property without a setter: CPython's AttributeError when set.
                readonly |= {n for b in bases for n, sym in b.names.items()
                             if isinstance(sym.node, N.Decorator) and sym.node.func.is_property}
            if len(subs) > 1 and readonly:
                raise Unsupported("builtin:setattr", f"{info.fullname}: properties by subclass")
            k = self.coerce(args[1], STR)
            v = self.coerce(args[2], ANY)
            cname = info.name

            def build(cs: list[str]) -> str:
                store = f"Py.setAttr {par(cs[0])} {par(cs[1])} {par(cs[2])}"
                if not readonly:
                    return store
                test = " || ".join(f"{par(cs[1])} == {lean_str(n)}" for n in sorted(readonly))
                return (f"(if {test} then Py.builtinRaise \"AttributeError\" (\"property '\" ++ {par(cs[1])} ++ "
                        f"\"' of '{cname}' object has no setter\") else {store})")
            return Tm(_flatten_mon(bind([args[0], k, v], build, UNIT)), True, UNIT)
        if name == "isinstance" and len(args) == 2:
            return self.isinstance(args[0], e.args[1])
        raise Unsupported("builtin:" + name)

    def getattr_call(self, recv: Tm, attr: str, dflt: Tm | None, e: N.CallExpr, want: LTy | None = None) -> Tm:
        """`getattr(x, "name"[, default])` with a literal name. The arguments are evaluated first
        (the default too); then an outside object's attribute is read (an outside call, which may
        raise AttributeError: the default, when there is one), a src/ object's field is read from
        the heap (unset: the default). A method as a value, a computed name: refused."""
        want = want if want is not None else self.mtype(e)
        if recv.ty.kind == "ext":
            mro = ["AttributeError", "Exception", "BaseException"]
            self.handlers.append([("AttributeError", mro)] if dflt is not None else [])
            try:
                read = self.ext(f"{recv.ty.name}.{attr}", "attr", [Tm("__r", False, recv.ty)], want)
            finally:
                self.handlers.pop()
        elif recv.ty.kind == "ref" and self.heap_field(recv.ty.pyname, attr) is not None:
            read = self.coerce(Tm(f'(Py.getAttr __r {lean_str(attr)})', True, ANY), want)
        elif recv.ty.kind == "exc":
            read = self.coerce(Tm(f'(Py.Exc.attr __r {lean_str(attr)})', True, ANY), want)
        elif recv.ty.kind in ("any", "ref", "iter"):
            # A dynamic value (an iterator too), or a src/ object whose class has no such field (a class constant, a
            # Protocol's implementation): by its own class at run time (its AttributeError: the
            # default, when there is one).
            read = self.dyn_attr(Tm("__r", False, ANY), e, attr, want)
        else:
            raise Unsupported("builtin:getattr", f"{recv.ty.lean()}.{attr}")
        rc = f"(← {read.code})" if read.mon else par(read.code)
        head = f"let __r ← {recv.code}" if recv.mon else f"let __r := {par(recv.code)}"
        if dflt is None:
            return Tm(f"(do {head}; pure {rc})", True, want)
        d = self.coerce(dflt, want)
        dh = f"let __d ← {d.code}" if d.mon else f"let __d := {par(d.code)}"
        return Tm(f"(do {head}; {dh}; try pure {rc} catch __e => "
                  f"if __e.isa \"AttributeError\" then pure __d else throw __e)", True, want)

    def getattr_computed(self, recv: Tm, name: Tm, dflt: Tm | None, e: N.CallExpr) -> Tm:
        """`getattr(obj, name[, default])` with a name computed at run time, on a src/ object: a
        method of its class as a bound-method value (Py.methodValue, called through the function
        table), else a field of the object, else the default (AttributeError without one). The
        arguments are evaluated first, in order."""
        info = self.tr.classes[recv.ty.pyname]
        arms: list[str] = []
        seen: set[str] = set()
        for base in info.mro:
            if base.fullname not in self.tr.classes:
                continue
            for n, sym in base.names.items():
                node = sym.node.func if isinstance(sym.node, N.Decorator) else sym.node
                if n in seen or not isinstance(node, N.FuncDef) or node.is_static or node.is_class or \
                        node.is_property:
                    continue
                seen.add(n)
                if self.tr.overridden(info, n):
                    arms.append(f'| {lean_str(n)} => Py.Value.castError "a method a subclass overrides, by '
                                f'name" __r')
                    continue
                self.res.fn_values.add(node.fullname)
                arms.append(f"| {lean_str(n)} => pure (Py.methodValue __r {lean_str(node.fullname)})")
        miss = 'Py.builtinRaise "AttributeError" __n' if dflt is None else "pure __d"
        arms.append(f'| _ => tryCatch (Py.getAttr __r __n) fun __e => if __e.isa "AttributeError" then {miss} '
                    f"else throw __e")
        parts = [recv, name] + ([self.coerce(dflt, ANY)] if dflt is not None else [])
        heads = ["__r", "__n"] + (["__d"] if dflt is not None else [])
        lets = "; ".join(f"let {h} ← {t.code}" if t.mon else f"let {h} := {par(t.code)}" for h, t in zip(heads, parts, strict=True))
        code = f"(do {lets}; match __n with {' '.join(arms)})"
        return self.coerce(Tm(code, True, ANY), self.mtype(e))

    def isinstance_outside(self, x: Tm, names: list[N.Expression], subject: N.Expression | None) -> Tm | None:
        """`isinstance(x, C)` for C an outside class, or a runtime-checkable Protocol: None when
        neither (the general case, `isinstance`)."""
        infos = [nm.node for nm in names if isinstance(nm, (N.NameExpr, N.MemberExpr)) and
                 isinstance(nm.node, N.TypeInfo)]
        if len(infos) != len(names) or any(i.fullname in BUILTIN_CLASSES for i in infos):
            return None  # (`Mapping`, `Sequence` …: builtin values' classes, the general case)
        outside = [i for i in infos if i.fullname not in self.tr.classes and not i.fullname.startswith("builtins.")
                   and not self.tr.is_exception(i)]
        protos = [i for i in infos if i.fullname in self.tr.classes and i.is_protocol and i.runtime_protocol]
        if not outside and not protos:
            return None
        if len(outside) + len(protos) != len(infos):
            raise Unsupported("isinstance-class", "outside classes or protocols with others")
        v = self.coerce(x, ANY)
        arms: list[str] = []
        if protos:
            # A runtime-checkable Protocol: the object's class has each of its members (CPython's
            # check is `hasattr` for each). src/ classes by their members; builtin values have none.
            members = {n for p in protos for b in p.mro if b.fullname in self.tr.classes and b.is_protocol
                       for n in b.names if not n.startswith("__")}
            hits = []
            for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
                if c.is_protocol:
                    continue
                if all(c.get(n) is not None for n in members):
                    hits.append(c.fullname)
            tests = " || ".join(f"Py.Value.isa __v {lean_str(c)}" for c in hits) or "false"
            arms.append(f"| .handle _ _ => Py.Value.castError {lean_str('a runtime Protocol check of an outside object')} __v")
            arms.append(f"| _ => pure ({tests})")
        else:
            # An outside class: the object's own class (an outside object is a handle carrying it),
            # among those its static type allows, against the target by the real classes' MRO.
            import importlib
            st = get_proper_type(self.tr.types.get(subject)) if subject is not None else None
            items = st.items if isinstance(st, T.UnionType) else [st] if st is not None else []
            cands = [get_proper_type(t).type.fullname for t in items
                     if isinstance(get_proper_type(t), T.Instance)]

            def real(full: str) -> type | None:
                mod, _, name = full.rpartition(".")
                try:
                    return getattr(importlib.import_module(mod), name)
                except (ImportError, AttributeError):
                    return None
            targets = [real(i.fullname) for i in outside]
            if any(t is None for t in targets):
                raise Unsupported("isinstance-class", "an outside class not importable")
            for c in cands:
                rc = real(c)
                if rc is None or c in self.tr.classes:
                    continue
                hit = any(issubclass(rc, t) for t in targets)  # type: ignore[arg-type]
                arms.append(f"| .handle {lean_str(c)} _ => pure {'true' if hit else 'false'}")
            arms.append(f"| .handle _ _ => Py.Value.castError {lean_str('an outside object of a class its type does not name')} __v")
            arms.append("| _ => pure false")
        vc = f"(← {v.code})" if v.mon else par(v.code)
        return Tm(f"(do let __v := {vc}; match __v with {' '.join(arms)})", True, BOOL)

    def dict_call(self, e: N.CallExpr) -> Tm:
        """``dict(mapping)``, ``dict(pairs)``, ``dict(k=v, ...)`` and ``dict(mapping, k=v)``: a fresh
        dict; later keys overwrite earlier ones in place, as Python's do."""
        want = self.mtype(e)
        if want.kind != "dict":
            raise Unsupported("builtin:dict", want.lean())
        if len(e.args) == 1 and e.arg_kinds == [N.ARG_POS]:
            t0 = self.expr(e.args[0])
            if t0.ty.kind == "cref":
                # `dict(ref)`: a copy of what the heap dict holds now.
                return self.coerce(t0, want)
        kt, vt = want.args
        parts: list[Tm] = []
        codes: list[Callable[[str], str]] = []
        for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True):
            if k == N.ARG_POS:
                t = self.expr(a)
                if t.ty.kind == "dict":
                    parts.append(self.coerce(t, want))
                    codes.append(lambda c: f"({par(c)}.entries)")
                else:
                    it = self.iterable(a)
                    parts.append(self.coerce(it, lst(LTy("tuple", (kt, vt)))))
                    codes.append(lambda c: par(c))
            elif k == N.ARG_NAMED:
                if kt.kind != "str":
                    raise Unsupported("builtin:dict", "keywords into non-str keys")
                v = self.expr_as(a, vt)
                parts.append(v)
                codes.append(lambda c, nm=nm: f"[({lean_str(nm)}, {c})]")
            else:
                raise Unsupported("builtin:dict", "star args")
        return bind(parts, lambda cs: "(Py.Dict.ofList (" + " ++ ".join(
            f(c) for f, c in zip(codes, cs, strict=True)) + "))", want)

    def isinstance(self, x: Tm, cls_e: N.Expression, subject: N.Expression | None = None) -> Tm:
        names = cls_e.items if isinstance(cls_e, N.TupleExpr) else [cls_e]
        out = self.isinstance_outside(x, names, subject)
        if out is not None:
            return out
        if x.ty.kind in ("exc", "any") and names and all(
                isinstance(nm, (N.NameExpr, N.MemberExpr)) and isinstance(nm.node, N.TypeInfo) and
                self.tr.is_exception(nm.node) for nm in names):
            # Against exception classes: by the object's MRO, by name (as `except` matches).
            tests = [lean_str(nm.node.name) for nm in names]  # type: ignore[union-attr]
            fn = "Py.Exc.isa" if x.ty.kind == "exc" else "Py.Value.isa"
            return bind([x], lambda cs: "(" + " || ".join(f"{fn} {par(cs[0])} {t}" for t in tests) + ")", BOOL)
        if x.ty.kind == "exc":
            # Against builtin value classes: an exception is none of them, only an `object`.
            hit = all(isinstance(nm, (N.NameExpr, N.MemberExpr)) for nm in names) and \
                any(nm.fullname == "builtins.object" for nm in names)  # type: ignore[union-attr]
            if not all(isinstance(nm, (N.NameExpr, N.MemberExpr)) and nm.fullname in BUILTIN_CLASSES
                       for nm in names):
                raise Unsupported("isinstance-class", "an exception against mixed classes")
            return Tm("true" if hit else "false", False, BOOL)
        classes = []
        src = False
        for nm in names:
            if isinstance(nm, (N.NameExpr, N.MemberExpr)) and nm.fullname in BUILTIN_CLASSES:
                classes.extend(BUILTIN_CLASSES[nm.fullname].split("|"))
            elif isinstance(nm, N.NameExpr) and nm.fullname == "builtins.None":
                classes.append("NoneType")
            elif isinstance(nm, (N.NameExpr, N.MemberExpr)) and isinstance(nm.node, N.TypeInfo) and \
                    nm.node.fullname in self.tr.classes and not nm.node.is_protocol:
                # A src/ class: the object's own class is it or a subclass of it (a value's class
                # is its full name, Value.typeName).
                classes.extend(c.fullname for c in self.tr.classes.values() if nm.node in c.mro)
                src = True
            else:
                raise Unsupported("isinstance-class", getattr(nm, "fullname", type(nm).__name__))
        if src and x.ty.kind != "any":
            x = self.coerce(x, ANY)
        if x.ty.kind == "any":
            return bind([x], lambda cs: "(" + " || ".join(f'Py.Value.isa {par(cs[0])} "{c}"' for c in classes)
                        + ")", BOOL)
        # A typed value: mypy knows the answer, up to None.
        inner = x.ty.args[0] if x.ty.kind == "opt" else x.ty
        # The Python class of a typed value (a `tuple[X, ...]` or a set is a Lean list).
        pycls = {"str": "str", "int": "int", "bool": "bool", "float": "float", "dict": "dict", "bytes": "bytes",
                 "tuple": "tuple"}.get(inner.kind)
        if inner.kind == "list":
            pycls = {"tuple": "tuple", "set": "set"}.get(inner.name or "", "list")
        if pycls is None:
            raise Unsupported("isinstance-class", f"a {inner.lean()} against builtin classes")
        hit = any(c == pycls or (c == "int" and pycls == "bool") or c == "object" for c in classes)
        if x.ty.kind == "opt":
            if "NoneType" in classes:
                raise Unsupported("isinstance-None")
            return bind([x], lambda cs: f"{par(cs[0])}.isSome" if hit else "false", BOOL)
        return Tm("true" if hit else "false", False, BOOL)

    def str_format(self, recv: Tm, e: N.CallExpr) -> Tm:
        """`template.format(*args, **kwargs)` (Builtins.lean, Py.Str.formatWith): the arguments
        evaluated as written — positional, by keyword, a `**mapping`'s items — then the template
        read as CPython reads it."""
        parts: list[Tm] = [recv]
        builds: list[tuple[str, int, str | None]] = []  # (kind, index into parts, name)
        for a, k, nm in zip(e.args, e.arg_kinds, e.arg_names, strict=True):
            if k == N.ARG_POS:
                builds.append(("pos", len(parts), None))
                parts.append(self.coerce(self.expr(a), ANY))
            elif k == N.ARG_NAMED:
                builds.append(("kw", len(parts), nm))
                parts.append(self.coerce(self.expr(a), ANY))
            elif k == N.ARG_STAR2:
                d = self.expr(a)
                if d.ty.kind != "dict" or d.ty.args[0].kind != "str":
                    raise Unsupported("format-kwargs", d.ty.lean())
                builds.append(("map", len(parts), None))
                parts.append(d)
            elif k == N.ARG_STAR:
                it = self.iterable(a)
                builds.append(("star", len(parts), None))
                parts.append(it)

        def build(cs: list[str]) -> str:
            pos = [f"[{cs[i]}]" if kind == "pos" else f"({par(cs[i])}.map Py.toValue)"
                   for kind, i, _ in builds if kind in ("pos", "star")]
            kws = [f"[({lean_str(nm)}, {cs[i]})]" if kind == "kw" else
                   f"({par(cs[i])}.entries.map fun (__k, __v) => (__k, Py.toValue __v))"
                   for kind, i, nm in builds if kind in ("kw", "map")]
            pl = " ++ ".join(pos) or "[]"
            kl = " ++ ".join(kws) or "[]"
            return f"Py.Str.formatWith {par(cs[0])} ({pl}) ({kl})"
        return Tm(_flatten_mon(bind(parts, build, STR)), True, STR)

    def codec_call(self, recv: Tm, m: str, e: N.CallExpr) -> Tm:
        """`s.encode(encoding, errors)` and `b.decode(encoding, errors)` (Builtins.lean): the
        arguments evaluated as written, positionally or by keyword."""
        slots: dict[str, int] = {}
        parts: list[Tm] = [recv]
        names = ["encoding", "errors"]
        for i, (a, kind, nm) in enumerate(zip(e.args, e.arg_kinds, e.arg_names, strict=True)):
            if kind == N.ARG_POS and i < 2:
                key = names[i]
            elif kind == N.ARG_NAMED and nm in names:
                key = nm  # type: ignore[assignment]
            else:
                raise Unsupported(f"method-kwargs:{recv.ty.kind}.{m}")
            slots[key] = len(parts)
            parts.append(self.expr_as(a, STR))
        fn, ty = ("Py.Str.encode", BYTES) if m == "encode" else ("Py.Bytes.decode", STR)

        def build(cs: list[str]) -> str:
            enc = par(cs[slots["encoding"]]) if "encoding" in slots else '"utf-8"'
            err = par(cs[slots["errors"]]) if "errors" in slots else '"strict"'
            return f"{fn} {par(cs[0])} {enc} {err}"
        return Tm(_flatten_mon(bind(parts, build, ty)), True, ty)

    def method_call(self, recv: Tm, m: str, e: N.CallExpr) -> Tm:
        if recv.ty.kind == "any":
            return self.any_method(recv, m, e)
        if (recv.ty.kind, m) in (("str", "encode"), ("bytes", "decode")):
            return self.codec_call(recv, m, e)
        if recv.ty.kind == "str" and m == "format":
            return self.str_format(recv, e)
        if recv.ty.kind == "str" and m == "splitlines" and len(e.args) == 1 and \
                (e.arg_kinds[0] == N.ARG_POS or e.arg_names[0] == "keepends"):
            keep = self.cond(e.args[0])
            return bind([recv, keep], lambda cs: f"(if {cs[1]} then Py.Str.splitlinesKeep {par(cs[0])} "
                        f"else Py.Str.splitlines {par(cs[0])})", lst(STR))
        if recv.ty.kind == "str" and m in ("split", "rsplit") and any(k != N.ARG_POS for k in e.arg_kinds) and \
                all(k == N.ARG_POS or nm in ("sep", "maxsplit") for k, nm in zip(e.arg_kinds, e.arg_names, strict=True)):
            # `s.split(sep=…, maxsplit=…)`: the arguments in the order written, bound to the two slots.
            slot: dict[str, Tm] = {}
            for i, (a, kind, nm) in enumerate(zip(e.args, e.arg_kinds, e.arg_names, strict=True)):
                slot[("sep", "maxsplit")[i] if kind == N.ARG_POS else nm] = self.expr(a)  # type: ignore[index]
            sep = slot.get("sep", Tm("()", False, UNIT))
            mx = self.coerce(slot.get("maxsplit", Tm("(-1 : Int)", False, INT)), INT)
            if m == "split" and sep.ty.kind == "unit":
                return bind([recv, mx], lambda cs: f"(Py.Str.splitWsMax {par(cs[0])} {par(cs[1])})", lst(STR))
            if m == "split" and sep.ty.kind == "str":
                return Tm(_flatten_mon(bind([recv, sep, mx], lambda cs: f"Py.Str.splitMax {par(cs[0])} {par(cs[1])} "
                                            f"{par(cs[2])}", lst(STR))), True, lst(STR))
            raise Unsupported(f"method-kwargs:{recv.ty.kind}.{m}")
        if any(k != N.ARG_POS for k in e.arg_kinds):
            raise Unsupported(f"method-kwargs:{recv.ty.kind}.{m}")
        args = [self.expr(a) for a in e.args]
        k = recv.ty.kind
        want = self.mtype(e)
        allp = [recv] + args

        def pure_(code: Callable[[list[str]], str], ty: LTy) -> Tm:
            return bind(allp, code, ty)

        def mon_(code: Callable[[list[str]], str], ty: LTy) -> Tm:
            return Tm(_flatten_mon(bind(allp, code, ty)), True, ty)

        if k == "bytes" and m == "join" and len(args) == 1:
            it = self.iterable(e.args[0])
            if it.ty.args[0].kind != "bytes":
                raise Unsupported("join-of", it.ty.lean())
            return bind([recv, it], lambda cs: f"(Py.Bytes.join {par(cs[0])} {par(cs[1])})", BYTES)
        if k == "bytes" and m in ("strip", "lstrip", "rstrip") and not args:
            # Without an argument: ASCII whitespace off the ends (bytes.isspace's six bytes).
            fn = {"strip": "strip", "lstrip": "lstrip", "rstrip": "rstrip"}[m]
            return bind([recv], lambda cs: f"(Py.Bytes.{fn} {par(cs[0])})", BYTES)
        if k == "bytes" and m == "split" and len(args) == 2 and args[0].ty.kind == "bytes":
            mx = self.coerce(args[1], INT)
            return Tm(_flatten_mon(bind([recv, args[0], mx], lambda cs: f"Py.Bytes.splitMax {par(cs[0])} {par(cs[1])} "
                                        f"{par(cs[2])}", lst(BYTES))), True, lst(BYTES))
        if k == "bytes" and m == "split" and len(args) == 1 and args[0].ty.kind == "bytes":
            return Tm(_flatten_mon(bind([recv, args[0]], lambda cs: f"Py.Bytes.split {par(cs[0])} {par(cs[1])}",
                                        lst(BYTES))), True, lst(BYTES))
        if k == "bytes" and m in ("startswith", "endswith") and len(args) == 1 and args[0].ty.kind == "bytes":
            op = "isPrefixOf" if m == "startswith" else "isSuffixOf"
            return pure_(lambda cs: f"(({par(cs[1])}).data.{op} ({par(cs[0])}).data)", BOOL)
        if k == "str":
            simple = {"lower": "Py.Str.lower", "upper": "Py.Str.upper", "title": "Py.Str.title", "isdigit": "Py.Str.isdigit",
                      "isalpha": "Py.Str.isalpha", "isspace": "Py.Str.isspace",
                      "isalnum": "Py.Str.isalnum", "isdecimal": "Py.Str.isdecimal",
                      "isnumeric": "Py.Str.isnumeric", "isprintable": "Py.Str.isprintable",
                      "isupper": "Py.Str.isupper", "islower": "Py.Str.islower",
                      "casefold": "Py.Str.casefold", "isascii": "Py.Str.isascii",
                      "splitlines": "Py.Str.splitlines"}
            if m in simple and not args:
                ty = BOOL if m.startswith("is") else (lst(STR) if m == "splitlines" else STR)
                return pure_(lambda cs: f"({simple[m]} {par(cs[0])})", ty)
            if m in ("strip", "lstrip", "rstrip"):
                if not args:
                    return pure_(lambda cs: f"(Py.Str.{m} {par(cs[0])})", STR)
                if len(args) == 1 and args[0].ty.kind == "str":
                    return pure_(lambda cs: f"(Py.Str.{m}Chars {par(cs[0])} {par(cs[1])})", STR)
            if m in ("startswith", "endswith") and len(args) == 2 and args[0].ty.kind == "str" and \
                    args[1].ty.kind in ("int", "bool", "any"):
                st_ = self.coerce(args[1], INT)
                return bind([recv, args[0], st_], lambda cs: f"(Py.Str.{m}From {par(cs[0])} {par(cs[1])} {par(cs[2])})",
                            BOOL)
            if m in ("startswith", "endswith") and len(args) == 1:
                if args[0].ty.kind == "str":
                    return pure_(lambda cs: f"(Py.Str.{m} {par(cs[0])} {par(cs[1])})", BOOL)
                if args[0].ty.kind == "tuple" or args[0].ty.kind == "list":
                    n = len(args[0].ty.args)
                    conv = (lambda c: _tuple_to_list(c, n)) if args[0].ty.kind == "tuple" else (lambda c: c)
                    return pure_(lambda cs: f"(Py.Str.{m}Any {par(cs[0])} {conv(cs[1])})", BOOL)
            if m == "split":
                if not args:
                    return pure_(lambda cs: f"(Py.Str.splitWs {par(cs[0])})", lst(STR))
                if len(args) == 1 and args[0].ty.kind == "str":
                    return mon_(lambda cs: f"Py.Str.split {par(cs[0])} {par(cs[1])}", lst(STR))
                if len(args) == 2 and args[0].ty.kind == "str" and args[1].ty.kind == "int":
                    return mon_(lambda cs: f"Py.Str.splitMax {par(cs[0])} {par(cs[1])} {par(cs[2])}", lst(STR))
            if m == "join" and len(args) == 1:
                it = self.iterable(e.args[0])
                if it.ty.args[0].kind == "any":
                    return Tm(_flatten_mon(bind([recv, it], lambda cs: f"Py.Str.joinValues {par(cs[0])} {par(cs[1])}",
                                                STR)), True, STR)
                if it.ty.args[0].kind != "str":
                    raise Unsupported("join-of", it.ty.lean())
                return bind([recv, it], lambda cs: f"(Py.Str.join {par(cs[0])} {par(cs[1])})", STR)
            if m in ("removeprefix", "removesuffix") and len(args) == 1 and args[0].ty.kind == "str":
                return pure_(lambda cs: f"(Py.Str.{m} {par(cs[0])} {par(cs[1])})", STR)
            if m == "replace" and len(args) == 2:
                return pure_(lambda cs: f"(Py.Str.replace {par(cs[0])} {par(cs[1])} {par(cs[2])})", STR)
            if m in ("find", "rfind", "count") and 2 <= len(args) <= 3 and args[0].ty.kind == "str" and \
                    all(a.ty.kind in ("int", "bool", "unit", "opt", "any") for a in args[1:]) and \
                    all(k == N.ARG_POS for k in e.arg_kinds):
                # `s.find(p, start[, end])` and the like: CPython's bounds (Py.Str.adjustIndices);
                # None for a bound is no bound.
                fn = {"find": "Py.Str.findIn", "rfind": "Py.Str.rfindIn", "count": "Py.Str.countIn"}[m]
                bounds = [self.coerce(a, opt(INT)) for a in args[1:]] + [Tm("none", False, opt(INT))] * (3 - len(args))
                return bind([recv, args[0], *bounds], lambda cs: f"({fn} {par(cs[0])} {par(cs[1])} {par(cs[2])} "
                            f"{par(cs[3])})", INT)
            if m == "find" and len(args) == 1:
                return pure_(lambda cs: f"(Py.Str.find {par(cs[0])} {par(cs[1])})", INT)
            if m == "find" and len(args) == 2 and args[0].ty.kind == "str" and args[1].ty.kind == "int":
                return pure_(lambda cs: f"(Py.Str.findFrom {par(cs[0])} {par(cs[1])} {par(cs[2])})", INT)
            if m == "rfind" and len(args) == 1 and args[0].ty.kind == "str":
                return pure_(lambda cs: f"(Py.Str.rfind {par(cs[0])} {par(cs[1])})", INT)
            if m in ("index", "rindex") and len(args) == 1 and args[0].ty.kind == "str":
                return Tm(_flatten_mon(bind([recv, args[0]], lambda cs: f"Py.Str.{m} {par(cs[0])} "
                                            f"{par(cs[1])}", INT)), True, INT)
            if m == "count" and len(args) == 1:
                return pure_(lambda cs: f"(Py.Str.count {par(cs[0])} {par(cs[1])})", INT)
            if m in ("partition", "rpartition") and len(args) == 1:
                fn = "Py.Str.partitionM" if m == "partition" else "Py.Str.rpartitionM"
                t3 = LTy("tuple", (STR, STR, STR))
                return Tm(_flatten_mon(bind([recv, self.coerce(args[0], STR)],
                                            lambda cs: f"{fn} {par(cs[0])} {par(cs[1])}", t3)), True, t3)
        if k == "dict":
            kt, vt = recv.ty.args
            if m == "get" and len(args) == 1:
                kk = self.coerce(args[0], kt)
                if vt.kind in ("any", "ext", "ref"):
                    return bind([recv, kk], lambda cs: f"({par(cs[0])}.getD {par(cs[1])} Py.Value.none)", vt)
                return bind([recv, kk], lambda cs: f"({par(cs[0])}.get? {par(cs[1])})", opt(vt))
            if m == "get" and len(args) == 2:
                kk = self.coerce(args[0], kt)
                if want == vt or _same_shape(want, vt):
                    dd = self.coerce(args[1], vt)
                    return bind([recv, kk, dd], lambda cs: f"({par(cs[0])}.getD {par(cs[1])} {par(cs[2])})", vt)
                if want.kind == "opt" and want.args[0] == vt:
                    dd = self.coerce(args[1], want)
                    return bind([recv, kk, dd], lambda cs: f"(({par(cs[0])}.get? {par(cs[1])}).or {par(cs[2])})", want)
            if m in ("keys", "values", "items") and not args:
                ty = {"keys": lst(kt), "values": lst(vt), "items": lst(LTy("tuple", (kt, vt)))}[m]
                return pure_(lambda cs: f"({par(cs[0])}.{m})", ty)
            if m == "copy" and not args:
                return recv
        if k == "list":
            if m == "index" and len(args) == 1:
                el = recv.ty.args[0]
                if args[0].ty.kind == "any" and el.kind != "any":
                    # A dynamic value looked up among typed items: compared as values (pyEq), so a
                    # value of another type is CPython's ValueError, not a failed cast.
                    return Tm(_flatten_mon(bind([recv, args[0]], lambda cs: f"Py.List.index ({par(cs[0])}.map "
                                                f"Py.toValue) {par(cs[1])}", INT)), True, INT)
                x = self.coerce(args[0], el)
                return Tm(_flatten_mon(bind([recv, x], lambda cs: f"Py.List.index {par(cs[0])} {par(cs[1])}",
                                            INT)), True, INT)
            if m == "count" and len(args) == 1:
                return pure_(lambda cs: f"(({par(cs[0])}.filter (· == {par(cs[1])})).length : Int)", INT)
            if m == "copy" and not args:
                return recv
        if m in ("pop", "setdefault") and k == "dict" and isinstance(e.callee, N.MemberExpr) and \
                isinstance(e.callee.expr, N.MemberExpr) and \
                (fc := self.field_container(e.callee.expr, acquire=True)) is not None:
            # `obj.d.pop(k, None)` and the like on a heap object's container field: on the field's
            # object, in place (Py.cPop), the receiver evaluated before the arguments.
            ref, ft = fc
            op = self.cref_op("__c", ft, m, list(e.args))
            rc = f"(← {ref.code})" if ref.mon else par(ref.code)
            return Tm(f"(do let __c := {rc}; {op.code if op.mon else 'pure ' + par(op.code)})", True, op.ty)
        if m == "pop" and k == "list" and len(args) <= 1 and isinstance(e.callee, N.MemberExpr) and \
                isinstance(e.callee.expr, N.MemberExpr):
            # `obj.items.pop(i)`: the list lives in a heap attribute; the item, and the rest written
            # back (Py.List.popAt: CPython's IndexErrors).
            holder = e.callee.expr
            base = self.expr(holder.expr)
            if base.ty.kind != "ref" or self.heap_field(base.ty.pyname, holder.name) is None:
                raise Unsupported("mutating-method-value:pop")
            idx = [self.coerce(a, INT) for a in args]
            elem = recv.ty.args[0]

            def build(cs: list[str]) -> str:
                o, cur = cs[0], cs[1]
                i = f"(some {par(cs[2])})" if idx else "none"
                return (f"(do let __r ← Py.List.popAt {par(cur)} {i}; "
                        f"Py.setAttr {par(o)} {lean_str(holder.name)} (Py.toValue __r.2); pure __r.1)")
            return Tm(_flatten_mon(bind([base, recv] + idx, build, elem)), True, elem)
        if k == "float" and m == "is_integer" and not args:
            # CPython: finite and equal to its floor (inf and nan are not integers).
            return bind([recv], lambda cs: f"(Py.Float.isInteger {par(cs[0])})", BOOL)
        if m in MUTATING_METHODS:
            raise Unsupported("mutating-method-value:" + m)
        raise Unsupported(f"method:{k}.{m}")


def _any_method(self: FnTranslator, recv: Tm, m: str, e: N.CallExpr) -> Tm:
    """A method on an ``Any``: the dict methods dynamically; others on the value cast to ``str``
    (CPython raises ``AttributeError`` where the cast here raises ``TypeError``)."""
    if m in ("decode", "encode") and any(k != N.ARG_POS for k in e.arg_kinds):
        # `raw.decode("utf-8", errors="replace")` on a dynamic value: bytes' (str's) own, as typed.
        return self.codec_call(self.coerce(recv, BYTES if m == "decode" else STR), m, e)
    if any(k not in (N.ARG_POS, N.ARG_NAMED) for k in e.arg_kinds):
        raise Unsupported(f"method-kwargs:any.{m}")
    if any(k != N.ARG_POS for k in e.arg_kinds):
        return _dyn_method(self, recv, m, e, [self.coerce(self.expr(a), ANY) for a in e.args])
    args = [self.coerce(self.expr(a), ANY) for a in e.args]
    if m == "get" and len(args) in (1, 2):
        dflt = args[1] if len(args) == 2 else Tm("Py.Value.none", False, ANY)
        r = bind([recv, args[0], dflt], lambda cs: f"Py.Value.get {par(cs[0])} {par(cs[1])} {par(cs[2])}", ANY)
        return Tm(_flatten_mon(r), True, ANY)
    if m in ("keys", "values") and not args:
        return Tm(_flatten_mon(bind([recv], lambda cs: f"Py.Value.{m} {par(cs[0])}", lst(ANY))), True, lst(ANY))
    if m == "items" and not args:
        ty = lst(LTy("tuple", (ANY, ANY)))
        return Tm(_flatten_mon(bind([recv], lambda cs: f"Py.Value.items {par(cs[0])}", ty)), True, ty)
    if m in STR_METHODS:
        return self.method_call(self.coerce(recv, STR), m, e)
    return _dyn_method(self, recv, m, e, args)


def _dyn_method(self: FnTranslator, recv: Tm, m: str, e: N.CallExpr, args: list[Tm]) -> Tm:
    """`x.m(args)` on a dynamic value, by the object's own class, as Python looks it up: an outside
    object's (its class's method, an outside call); a src/ object's class's method. A builtin value's
    method of a name not modelled above is flagged, not guessed."""
    want = self.mtype(e)
    arms: list[str] = []
    for c in sorted(self.tr.classes.values(), key=lambda c: c.fullname):
        if c.is_protocol or not self.tr.translate_type(c.fullname).ok:
            continue
        sym = c.get(m)
        node = sym.node.func if sym is not None and isinstance(sym.node, N.Decorator) else \
            (sym.node if sym is not None else None)
        if not isinstance(node, N.FuncDef) or node.is_static or node.is_class or node.is_property or \
                node.fullname not in self.tr.funcs:
            continue
        try:
            if self.tr.is_heap(c):
                me = Tm("__o", False, ref_ty(c.fullname))
                call = self.call_function(node.fullname, [me], e.args, e, kinds=e.arg_kinds, names=e.arg_names,
                                          bound=True, coerce_result=False)
                pat, pre = f".ref {lean_str(c.fullname)} _", ""
            else:
                uty = LTy("user", name=lean_name(c.fullname), pyname=c.fullname)
                call = self.call_function(node.fullname, [Tm("__u", False, uty)], e.args, e, kinds=e.arg_kinds,
                                          names=e.arg_names, bound=True, coerce_result=False)
                pat, pre = f".record {lean_str(c.fullname)} _", f"let __u ← (Py.fromValue __o : Py.M {uty.lean()}); "
        except Unsupported:
            continue
        val = self.coerce(call, ANY)
        arms.append(f"| {pat} => (do {pre}{val.code if val.mon else 'pure ' + par(val.code)})")
    names = [f"__a{i}" for i in range(len(args))]
    lets = "".join(f"let {n} ← {a.code}; " if a.mon else f"let {n} := {par(a.code)}; "
                   for n, a in zip(names, args, strict=True))
    pos = [n for n, k in zip(names, e.arg_kinds, strict=True) if k == N.ARG_POS]
    kws = [(nm, n) for n, k, nm in zip(names, e.arg_kinds, e.arg_names, strict=True) if k == N.ARG_NAMED]
    # An outside object whose class is known only now: as Python does it, its attribute read (an
    # outside read, any class's: the `*.m` site), then that value called.
    self.res.ext.setdefault(f"*.{m}", {"kind": "attr", "ret": ANY.json(), "raises": [], "targets": []})
    self.res.needs_funcs = True
    arms.append(f"| .handle __c _ => (do let __f ← Py.ext (__c ++ {lean_str('.' + m)}) [__o]; {lets}"
                f"Py.callValueKw __f [{', '.join(pos)}] [{', '.join(f'({lean_str(k)}, {n})' for k, n in kws)}])")
    arms.append(f'| .none => Py.builtinRaise "AttributeError" {lean_str(chr(39) + "NoneType" + chr(39) + " object has no attribute " + chr(39) + m + chr(39))}')
    arms.append(f'| __v => Py.Value.castError {lean_str(f"the method {m} of a value, dynamically")} __v')
    rc = f"(← {recv.code})" if recv.mon else par(recv.code)
    return self.coerce(Tm(f"(do let __o := {rc}; match __o with {' '.join(arms)})", True, ANY), want)


def _escapes(stmts: list[N.Statement], in_loop: bool = False) -> bool:
    """Whether control can leave these statements early: ``return``, or ``break``/``continue``
    that belongs to a loop outside them."""
    for st_ in stmts:
        if isinstance(st_, N.ReturnStmt):
            return True
        if isinstance(st_, (N.BreakStmt, N.ContinueStmt)) and not in_loop:
            return True
        loop = isinstance(st_, (N.ForStmt, N.WhileStmt))
        for blk in _sub_blocks(st_):
            if _escapes(blk.body, in_loop or loop):
                return True
    return False


def _balanced(code: str) -> bool:
    """No parenthesis closes before it opens: ``code`` is one expression, not ``a) (b``."""
    depth = 0
    for ch in code:
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if depth < 0:
            return False
    return depth == 0


def _all_stmts(ss: list[N.Statement]) -> list[N.Statement]:
    out: list[N.Statement] = []
    for s in ss:
        out.append(s)
        for b in _sub_blocks(s):
            out.extend(_all_stmts(b.body))
    return out


def _stmt_exprs(s: N.Statement) -> list[N.Expression]:
    """The expressions a statement evaluates itself (not those of the blocks it holds)."""
    out: list[N.Expression] = []
    for attr in ("expr", "rvalue", "msg", "from_expr"):
        v = getattr(s, attr, None)
        if isinstance(v, N.Expression):
            out.append(v)
        elif isinstance(v, list):
            out.extend(x for x in v if isinstance(x, N.Expression))
    return out


def _holds_ref(t: LTy) -> bool:
    """`t` is a container with src/ heap objects somewhere inside."""
    return any(a.kind == "ref" or _holds_ref(a) for a in t.args if isinstance(a, LTy))


def _changed_local(t: N.Expression) -> list[str]:
    """The local a target changes in place: `xs` of `xs[i] = v` (or `xs[i][j] = v`)."""
    while isinstance(t, N.IndexExpr):
        t = t.base
        if isinstance(t, N.NameExpr):
            return [t.name]
    return []


def _bound_names(t: N.Expression) -> list[str]:
    """The names an assignment target binds: `x`, and those in `a, (b, *c)`; not `o.f` or
    `xs[i]`, which change an object and bind nothing."""
    if isinstance(t, N.NameExpr):
        return [t.name]
    if isinstance(t, (N.TupleExpr, N.ListExpr)):
        return [n for it in t.items for n in _bound_names(it)]
    if isinstance(t, N.StarExpr):
        return _bound_names(t.expr)
    return []


def _walk_expr(e: N.Expression) -> list[N.Expression]:
    """`e` and every expression inside it."""
    out = [e]
    for c in _children(e):
        out += _walk_expr(c)
    return out


def _children(e: N.Expression) -> list[N.Expression]:
    """The direct sub-expressions of ``e`` (enough for the ownership analysis)."""
    out: list[N.Expression] = []
    for attr in ("left", "right", "expr", "cond", "if_expr", "else_expr", "base", "index", "callee",
                 "left_expr", "key", "value", "generator"):
        v = getattr(e, attr, None)
        if isinstance(v, N.Expression):
            out.append(v)
    # (`condlists`: a comprehension's conditions, a list per `for`; `indices`: its targets)
    for attr in ("items", "args", "operands", "sequences", "indices", "condlists"):
        v = getattr(e, attr, None)
        if isinstance(v, list):
            for x in v:
                if isinstance(x, N.Expression):
                    out.append(x)
                elif isinstance(x, (tuple, list)):
                    out.extend(y for y in x if isinstance(y, N.Expression))
    return out


def cell_name(n: str) -> str:
    """The Lean name of the closure cell holding the local `n`."""
    return ident(n + "__cell")


def _stmt_targets(s: N.Statement) -> list[N.Expression]:
    """The assignment targets of a statement (their subscripts and bases are read)."""
    if isinstance(s, N.AssignmentStmt):
        return list(s.lvalues)
    if isinstance(s, N.OperatorAssignmentStmt):
        return [s.lvalue]
    return []


def _slot_names(info: N.TypeInfo) -> set[str]:
    """The names a class's own `__slots__ = (…)` lists (literal strings)."""
    for st_ in info.defn.defs.body:
        if isinstance(st_, N.AssignmentStmt) and any(isinstance(lv, N.NameExpr) and lv.name == "__slots__"
                                                     for lv in st_.lvalues):
            rv = st_.rvalue
            items = rv.items if isinstance(rv, (N.TupleExpr, N.ListExpr)) else [rv]
            return {x.value for x in items if isinstance(x, N.StrExpr)}
    return set()


def _walk_ty(t: LTy) -> list[LTy]:
    """`t` and every type inside it."""
    return [t] + [x for a in t.args for x in _walk_ty(a)]


def _uncast(e: N.Expression | None) -> N.Expression | None:
    """`cast(T, x)` is `x` itself (to the analyses of what a function returns)."""
    while isinstance(e, N.CallExpr) and isinstance(e.callee, (N.NameExpr, N.MemberExpr)) and \
            e.callee.fullname == "typing.cast" and len(e.args) == 2:
        e = e.args[1]
    return e


def _returns_name(ss: list[N.Statement], name: str) -> bool:
    """Some `return name` (or `return cast(T, name)`) among these statements."""
    return any(isinstance(st_, N.ReturnStmt) and isinstance(_uncast(st_.expr), N.NameExpr) and
               _uncast(st_.expr).name == name for st_ in _all_stmts(ss))


def _loop_bound(ss: list[N.Statement]) -> set[str]:
    """The names these statements bind by `for`, `with … as` and `except … as` (their own locals)."""
    out: set[str] = set()
    for st_ in _all_stmts(ss):
        if isinstance(st_, N.ForStmt):
            out |= set(_bound_names(st_.index))
        elif isinstance(st_, N.WithStmt):
            out |= {n for t in st_.target if t is not None for n in _bound_names(t)}
        elif isinstance(st_, N.TryStmt):
            out |= {v.name for v in st_.vars if v is not None}
    return out


def _names_deep(ss: list[N.Statement]) -> set[str]:
    """The names these statements read, and those the functions and lambdas inside them read (a
    nested function's free names are captured through the one around it)."""
    out = {n.name for st in _all_stmts(ss) for x in _stmt_exprs(st) + _stmt_targets(st) for n in _walk_expr(x)
           if isinstance(n, N.NameExpr)}
    for f in _nested_funcs(ss):
        out |= _names_deep(f.body.body)
    return out


def _nested_funcs(ss: list[N.Statement]) -> list[N.FuncItem]:
    """The functions and lambdas defined directly in these statements (in any block, not inside
    those functions)."""
    out: list[N.FuncItem] = []
    for st_ in _all_stmts(ss):
        if isinstance(st_, N.FuncDef):
            out.append(st_)
        elif isinstance(st_, N.Decorator):
            out.append(st_.func)
        for e in _stmt_exprs(st_) + _stmt_targets(st_):
            out.extend(x for x in _walk_expr(e) if isinstance(x, N.LambdaExpr))
    return out


def _nested_bodies(ss: list[N.Statement]) -> list[list[N.Statement]]:
    """The bodies of the functions and lambdas defined directly in these statements (any depth of
    blocks, not inside those functions)."""
    out: list[list[N.Statement]] = []
    for st_ in _all_stmts(ss):
        if isinstance(st_, N.FuncDef):
            out.append(st_.body.body)
        elif isinstance(st_, N.Decorator):
            out.append(st_.func.body.body)
        for e in _stmt_exprs(st_) + (list(st_.lvalues) if isinstance(st_, N.AssignmentStmt) else []):
            out.extend(x.body.body for x in _walk_expr(e) if isinstance(x, N.LambdaExpr))
    return out


def _sub_blocks(s: N.Statement) -> list[N.Block]:
    """The statement blocks nested directly in ``s``."""
    if isinstance(s, N.IfStmt):
        return list(s.body) + ([s.else_body] if s.else_body else [])
    if isinstance(s, (N.ForStmt, N.WhileStmt)):
        return [s.body] + ([s.else_body] if s.else_body else [])
    if isinstance(s, N.TryStmt):
        return [s.body] + list(s.handlers) + [b for b in (s.else_body, s.finally_body) if b]
    if isinstance(s, N.WithStmt):
        return [s.body]
    return []


def _pattern_names(e: N.Expression) -> list[str]:
    if isinstance(e, N.NameExpr):
        return [] if e.name == "_" else [e.name]
    if isinstance(e, (N.TupleExpr, N.ListExpr)):
        return [n for i in e.items for n in _pattern_names(i)]
    return []


def handle_id(key: str) -> int:
    """A stable identity for an outside object in a global (the tests compute the same)."""
    return zlib.crc32(key.encode())


def _raise(e: Exception) -> list[str]:
    raise e


def par(code: str) -> str:
    if re.fullmatch(r"[A-Za-z_«»][A-Za-z0-9_'.«»]*|\(.*\)|\[.*\]|\".*\"|-?\d+", code) and _balanced(code):
        return code
    return f"({code})"


def _balanced(code: str) -> bool:
    if not (code.startswith("(") or code.startswith("[")):
        return True
    depth = 0
    for i, c in enumerate(code):
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
            if depth == 0 and i != len(code) - 1:
                return False
    return depth == 0


def _setattr_self(e: N.Expression) -> tuple[str, str, N.Expression] | None:
    """`object.__setattr__(name, "field", value)`: (name, field, value)."""
    if isinstance(e, N.CallExpr) and isinstance(e.callee, N.MemberExpr) and e.callee.name == "__setattr__" and \
            isinstance(e.callee.expr, N.NameExpr) and e.callee.expr.fullname == "builtins.object" and \
            len(e.args) == 3 and isinstance(e.args[0], N.NameExpr) and isinstance(e.args[1], N.StrExpr):
        return e.args[0].name, e.args[1].value, e.args[2]
    return None


def _changed_in_place(ss: list[N.Statement], name: str) -> bool:
    """`name` has a container method that changes it called, or an item set or deleted."""
    for st_ in _all_stmts(ss):
        for e in _stmt_exprs(st_):
            for sub in _walk_expr(e):
                if isinstance(sub, N.CallExpr) and isinstance(sub.callee, N.MemberExpr) and \
                        isinstance(sub.callee.expr, N.NameExpr) and sub.callee.expr.name == name and \
                        sub.callee.name in MUTATING_METHODS:
                    return True
        lvs = st_.lvalues if isinstance(st_, N.AssignmentStmt) else \
            [st_.lvalue] if isinstance(st_, N.OperatorAssignmentStmt) else \
            [st_.expr] if isinstance(st_, N.DelStmt) else []
        if any(isinstance(lv, N.IndexExpr) and isinstance(lv.base, N.NameExpr) and lv.base.name == name
               for lv in lvs):
            return True
    return False


def needs_box(t: LTy) -> bool:
    """Whether a value of `t` holds a list, set or dict at some level: such a value stored where
    Python shares it (an object's field) is made of heap containers (Prelude, `Py.boxAs`)."""
    k = t.kind
    if k == "list":
        return t.name != "tuple" or needs_box(t.args[0])
    if k == "dict":
        return True
    if k in ("tuple", "opt", "cref"):
        return any(needs_box(a) for a in t.args)
    return False


def shape_of(t: LTy) -> str:
    """`t`'s `Py.Shape`: which levels are lists, sets and dicts, each its own heap object."""
    k = t.kind
    if k == "list":
        ctor = {"set": "set", "tuple": "tupleOf"}.get(t.name, "list")
        return f"(.{ctor} {shape_of(t.args[0])})"
    if k == "dict":
        return f"(.dict {shape_of(t.args[1])})"
    if k == "tuple":
        return "(.tuple [" + ", ".join(shape_of(a) for a in t.args) + "])"
    if k == "opt":
        return f"(.opt {shape_of(t.args[0])})"
    if k == "cref":
        return shape_of(t.args[0])
    return ".leaf"


def _flatten_mon(t: Tm) -> str:
    """``bind`` built ``(do ...; pure (f x))`` around an ``M`` call; drop the ``pure``."""
    if not t.mon:
        return t.code
    code = t.code
    assert code.startswith("(do ") and code.endswith(")")
    # The `pure (` bind wrote last is the one whose parenthesis closes just before the final `)`:
    # found by matching parentheses (outside string literals), not by the last textual
    # `; pure (`, which may sit inside a nested `do` in the built expression (a key lambda).
    opens: list[int] = []
    match_of: dict[int, int] = {}
    i, n = 0, len(code)
    while i < n:
        ch = code[i]
        if ch == '"':
            i += 1
            while i < n and code[i] != '"':
                i += 2 if code[i] == "\\" else 1
        elif ch == "(":
            opens.append(i)
        elif ch == ")" and opens:
            match_of[opens.pop()] = i
        i += 1
    last = n - 2  # the `)` closing `pure (`, before the `)` closing `(do`
    start = next((o for o, c in match_of.items() if c == last), None)
    if start is None or not code[:start].endswith("; pure "):
        return code
    head = code[: start - len("; pure ")]
    return head + "; " + code[start + 1: last] + ")"


#: Expressions standing for values already computed (an unpacked item), by id: the node (kept
#: alive, so its id is not reused) and the term for its value.
_GIVEN: dict[int, tuple[N.Expression, Tm]] = {}


def _value_of(v: str, t: LTy, depth: int = 0) -> str:
    """`v : t` as the Python value it stands for: a `tuple[X, ...]` (a Lean list) as a tuple,
    inside too; anything else by its ToValue."""
    if t.kind == "list" and t.name == "tuple":
        x = f"__e{depth}"
        return f"(Py.Value.tuple ({v}.map (fun {x} => {_value_of(x, t.args[0], depth + 1)})))"
    return f"(Py.toValue {v})"


def _tuple_proj(v: str, i: int, n: int) -> str:
    return par(v) + "".join([".2"] * i) + (".1" if i < n - 1 else "")


def _tuple_to_list(v: str, n: int) -> str:
    return "[" + ", ".join(_tuple_proj(v, i, n) for i in range(n)) + "]"


def _same_shape(a: LTy, b: LTy) -> bool:
    if a.kind in ("any", "ext", "ref") and b.kind in ("any", "ext", "ref"):
        return True
    if a.kind != b.kind:
        return False
    if a.kind == "user":
        return a.name == b.name
    return len(a.args) == len(b.args) and all(_same_shape(x, y) for x, y in zip(a.args, b.args, strict=False))


