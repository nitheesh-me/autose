"""Translation validation for ``scripts/pyextract``: every extracted function against CPython.

For each function ``spec/PyExtracted/manifest.json`` lists as translated, Hypothesis draws
arguments from the function's own signature (strings are seeded with the module's literals so
that branches comparing against them are reached), calls the Python, asks ``py-extracted`` for
the Lean result, and requires the two to agree: the same value, or the same exception class.

    uv run --with hypothesis pytest tests/model/test_extracted.py -q
    EXTRACTED=logic.tiers uv run --with hypothesis pytest tests/model/test_extracted.py -q
"""

from __future__ import annotations

import ast
import builtins
import collections
import collections.abc
import contextlib
import copy
import datetime
import enum
import functools
import importlib
import inspect
import itertools
import json
import os
import select
import struct
import subprocess
import sys
import types
import zlib
from pathlib import Path
from typing import Any

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import HealthCheck, Phase, assume, given, reject, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402
from hypothesis.errors import Frozen, Unsatisfiable  # noqa: E402

#: The harness's own JSON writer: a test may stand an outside object in for
#: ``json.dumps`` itself, which must not change how the harness encodes or sorts.
_dumps = json.dumps

ROOT = Path(__file__).resolve().parents[2]
# Held apart: a function's local `from importlib import import_module` has its stand-in installed
# on the importlib module itself while the stand-ins are put in place.
_import_module = importlib.import_module
MANIFEST = ROOT / "spec" / "PyExtracted" / "manifest.json"
BINARY = ROOT / "spec" / ".lake" / "build" / "bin" / "py-extracted"

if not MANIFEST.exists():
    pytest.skip("no extraction manifest (uv run python -m scripts.pyextract)", allow_module_level=True)

MAN = json.loads(MANIFEST.read_text())
FUNCS = {k: v for k, v in MAN["functions"].items() if v["ok"]}
ONLY = os.environ.get("EXTRACTED", "")
#: Examples drawn per definition (fewer for a quick run over what changed).
EXAMPLES = int(os.environ.get("EXTRACTED_EXAMPLES", "30"))
# A Protocol stub returns None; where its declared type cannot hold that, the model flags the call
# (castError): nothing to compare.
SELECTED = sorted(k for k in FUNCS if FUNCS[k].get("kind") not in ("global", "outside-global")
                  and not (FUNCS[k].get("stub") and FUNCS[k].get("ret", {}).get("kind") not in
                           ("unit", "opt", "any", "ext", "ref"))
                  and (not ONLY or any(k == p or k.startswith(p + ".") for p in ONLY.split(","))))


class Lean:
    #: Seconds one call may take: past it the model is taken to loop (the process is restarted, so
    #: later calls are not answered with this one's reply, and the test fails naming it).
    DEADLINE = 60

    def __init__(self) -> None:
        self.start()

    def start(self) -> None:
        self.proc = subprocess.Popen([str(BINARY)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def __call__(self, fn: str, args: list[Any], oracle: list[dict] | None = None,
                 heap: list[list] | None = None, globals_: list[list] | None = None) -> dict:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(_dumps({"fn": fn, "args": args, "oracle": oracle or [], "heap": heap or [],
                                          "globals": globals_ or []}) + "\n")
        self.proc.stdin.flush()
        ready, _, _ = select.select([self.proc.stdout], [], [], self.DEADLINE)
        if not ready:
            self.proc.kill()
            self.proc.wait()
            self.start()
            raise AssertionError(f"the Lean model of {fn} did not answer within {self.DEADLINE}s")
        return json.loads(self.proc.stdout.readline())


@pytest.fixture(scope="module")
def lean():
    if not BINARY.exists():
        pytest.skip("py-extracted is not built (cd spec && lake build py-extracted)")
    m = Lean()
    yield m
    m.proc.kill()


# --------------------------------------------------------------------------- Python objects

_ABSENT = object()


def _resolve_or(fullname: str, default: Any) -> Any:
    """``resolve``, or ``default`` when the running interpreter has no such attribute
    (``getattr(os, "O_NOFOLLOW", 0)`` on a platform without it)."""
    try:
        return resolve(fullname)
    except (ImportError, AttributeError, KeyError):
        return default


def resolve(fullname: str) -> Any:
    """Import ``a.b.C.f`` by finding the longest importable module prefix."""
    parts = fullname.split(".")
    for i in range(len(parts), 0, -1):
        try:
            obj = _import_module(".".join(parts[:i]))
        except ImportError:
            continue
        for p in parts[i:]:
            obj = obj.__dict__[p] if isinstance(obj, type) and p in obj.__dict__ else getattr(obj, p)
        return obj
    raise ImportError(fullname)


@functools.cache
def module_literals(module: str) -> tuple[str, ...]:
    path = MAN_PATHS.get(module)
    if path is None:
        return ()
    out: set[str] = set()
    for node in ast.walk(ast.parse(path.read_text())):
        if isinstance(node, ast.Constant) and isinstance(node.value, str) and len(node.value) < 80:
            out.add(node.value)
    return tuple(sorted(out))


def _module_paths() -> dict[str, Path]:
    out = {}
    for p in (ROOT / "src").rglob("*.py"):
        rel = p.relative_to(ROOT / "src").with_suffix("")
        parts = list(rel.parts)
        if parts[-1] == "__init__":
            parts.pop()
        out[".".join(parts)] = p
    return out


MAN_PATHS = _module_paths()

_UNICODE = (ROOT / "spec" / "PyExtracted" / "Unicode.lean").read_text()
#: The Unicode version the Lean character tables follow; Python's own answers depend on its version.
TABLES_UNICODE = _UNICODE.split('def version : String := "', 1)[1].split('"', 1)[0] \
    if 'def version : String := "' in _UNICODE else ""
import unicodedata  # noqa: E402

# Outside the BMP CPython versions disagree with each other; draw from it only when this
# interpreter's Unicode is the one the tables follow.
TEXT = st.text(alphabet=st.characters(
    exclude_categories=("Cs",),
    max_codepoint=None if unicodedata.unidata_version == TABLES_UNICODE else 0xFFFF), max_size=12)


def strategy(ty: dict, module: str, depth: int = 0) -> st.SearchStrategy:
    k = ty["kind"]
    if k == "str":
        lits = module_literals(module)
        if lits:
            lit = st.sampled_from(lits)
            return st.one_of(lit, lit.map(str.upper), lit.map(lambda s: f"  {s} "), TEXT,
                             st.tuples(lit, lit).map(lambda p: p[0] + " " + p[1]))
        return TEXT
    if k == "int":
        return st.one_of(st.integers(-3, 12), st.integers(-(2**40), 2**40))
    if k == "bool":
        return st.booleans()
    if k == "bytes":
        return st.one_of(st.binary(max_size=12), TEXT.map(lambda s: s.encode("utf-8")))
    if k == "float":
        return st.one_of(st.floats(-1e6, 1e6), st.floats(allow_nan=False, allow_infinity=False),
                         st.sampled_from([0.0, -0.0, 0.5, 1.5, 2.5, -2.5]))
    if k == "any":
        lits = module_literals(module)
        scalar = st.one_of(st.none(), st.booleans(), st.integers(-3, 9), TEXT,
                           st.sampled_from(lits) if lits else TEXT)
        return st.recursive(scalar, lambda inner: st.one_of(
            st.lists(inner, max_size=3),
            st.dictionaries(st.sampled_from(lits) if lits else TEXT, inner, max_size=3)), max_leaves=6)
    if k == "exc":
        return exception_strategy(ty["name"], module, depth)
    if k == "ext" and ty["name"] in PURE_VALUES:
        # A pure stdlib value (a datetime): a real one, its uses computed (World.compute).
        return PURE_VALUES[ty["name"]].map(lambda v: World.current.live(v))
    if k == "ext":
        return st.just(None).map(lambda _: World.current.new_handle(ty))
    if k == "ref":
        info = MAN["types"][ty["name"]]
        if info.get("kind") == "protocol":
            # Whatever implements a Protocol; one from outside src/ answers its methods through the
            # oracle, as the translation's dispatch does for any object not of a src/ class.
            return st.just(None).map(lambda _: World.current.new_handle({"name": ty["name"]}))
        cls = resolve(ty["name"])
        fields = info["fields"]
        if depth > 4:
            return st.nothing()
        sub = [strategy(ft, info["module"], depth + 1) for _, ft in fields]
        return st.tuples(*sub).map(lambda vals: build(cls, [f for f, _ in fields], vals))
    if k == "unit":
        return st.none()
    if k == "opt":
        inner = strategy(ty["args"][0], module, depth)
        return st.none() if inner.is_empty else st.one_of(st.none(), inner)
    if k in ("list", "set"):
        inner = strategy(ty["args"][0], module, depth + 1)
        made = set if k == "set" else tuple if ty.get("tuple") else list  # `tuple[X, ...]`: a tuple
        if inner.is_empty:
            return st.just(made())  # nothing to put in it at this depth
        xs = st.lists(inner, max_size=4 if depth < 2 else 1)
        return xs if made is list else xs.map(made)
    if k == "tuple":
        return st.tuples(*(strategy(a, module, depth + 1) for a in ty["args"]))
    if k == "dict":
        key = ty["args"][0]
        keys = st.one_of(st.none(), st.booleans(), st.integers(-3, 9), TEXT) if key["kind"] == "any" \
            else strategy(key, module, depth + 1)
        vals = strategy(ty["args"][1], module, depth + 1)
        if vals.is_empty or keys.is_empty:
            return st.just({})
        return st.dictionaries(keys, vals, max_size=3 if depth < 2 else 1)
    if k == "user":
        name = ty["name"]
        info = MAN["types"][name]
        cls = resolve(name)
        if info["kind"] == "enum":
            return st.sampled_from(list(cls))
        fields = info["fields"]
        sub = [strategy(ft, info["module"], depth + 1) for _, ft in fields]
        return st.tuples(*sub).map(lambda vals: build(cls, [f for f, _ in fields], vals))
    raise AssertionError(k)


#: Builtin exception classes an exception-typed argument may be drawn from (by subclass). Never the
#: ones the test machinery itself must see (KeyboardInterrupt, GeneratorExit).
_BUILTIN_EXCEPTIONS = (Exception, ValueError, KeyError, TypeError, RuntimeError, OSError, ConnectionError,
                       TimeoutError, FileNotFoundError, PermissionError, UnicodeDecodeError, SystemExit)


def exception_strategy(name: str, module: str, depth: int) -> st.SearchStrategy:
    """An exception object of the declared class or a subclass: a builtin or a src/ class taking
    a message, or a src/ class with its own `__init__`, built field by field with `args` set."""
    want = _exception_type(name)
    if want is None:
        return st.nothing()
    pool: list[type] = [c for c in _BUILTIN_EXCEPTIONS if issubclass(c, want)]
    for full, info in MAN["types"].items():
        cls = _exception_type(full) if info.get("ok") else None
        # (Not one deriving from an outside class too, an HTTPError: its `str` reads state of that
        # class an object built field by field never got.)
        if cls is not None and issubclass(cls, want) and cls not in pool and \
                not any(b in OUTSIDE_BASES.values() for b in cls.__mro__) and \
                (info.get("kind") == "object" or exception_class(full) is not None):
            pool.append(cls)
    if want not in pool and want.__module__ == "builtins":
        pool.append(want)
    options = []
    for cls in pool:
        full = f"{cls.__module__}.{cls.__qualname__}"
        info = MAN["types"].get(full)
        if cls is UnicodeDecodeError:
            options.append(TEXT.map(lambda m: UnicodeDecodeError("utf-8", b"\xff", 0, 1, m)))
        elif info is not None and info.get("kind") == "object":
            if depth > 2:
                continue  # an exception holding an exception holding …: deep enough
            fields = info["fields"]
            sub = [strategy(ft, info["module"], depth + 1) for _, ft in fields]

            def made(vals: tuple, msg: str, cls: type = cls, fields: list = fields) -> BaseException:
                e = build(cls, [f for f, _ in fields], vals)
                e.args = (msg,)
                return e
            options.append(st.tuples(st.tuples(*sub), TEXT).map(lambda p, made=made: made(*p)))
        else:
            options.append(TEXT.map(lambda m, cls=cls: cls(m)))
    return st.one_of(*options) if options else st.nothing()


def _exception_type(fullname: str) -> type | None:
    """The exception class a name stands for (not instantiated: some need arguments)."""
    if fullname.startswith("builtins."):
        cls = getattr(builtins, fullname.rpartition(".")[2], None)
    else:
        try:
            cls = resolve(fullname)
        except Exception:
            return None
    return cls if isinstance(cls, type) and issubclass(cls, BaseException) else None


def encode_exception(e: BaseException) -> dict:
    """As `Py.Exc` writes itself: class, MRO by name, `str(e)`, and the object when it has fields."""
    full = f"{type(e).__module__}.{type(e).__qualname__}"
    info = MAN["types"].get(full)
    obj = Heap.current.ref(e, full) if info is not None and info.get("kind") == "object" else None
    mro = [c.__name__ for c in type(e).__mro__ if c is not object]
    return {"exc": [type(e).__name__, mro, str(e), obj, [encode_any(a) for a in e.args]]}


_INHERITED = object()  # a patched method the class had only inherited


def _outside_bases() -> dict[str, type]:
    """The outside classes some src/ class derives from, by full name."""
    out: dict[str, type] = {}
    for name in MAN["types"]:
        try:
            cls = resolve(name)
        except Exception:
            continue
        for b in getattr(cls, "__mro__", ())[1:]:
            if b.__module__.split(".")[0] not in ("gui", "logic", "tui", "builtins", "abc", "typing"):
                out[f"{b.__module__}.{b.__qualname__}"] = b
    return out


OUTSIDE_BASES = _outside_bases()

_OUTSIDE_VIEW: dict[type, type] = {}


def outside_view(cls: type) -> type:
    """`cls` as the translation sees it when it has a base class from outside src/ (an HTTP
    handler, an HTMLParser): what it inherits from there — attributes and methods — is the outside
    object's own, answered by the stand-in world (as the Lean side's outside calls are), while
    everything src/ defines stays itself. Same name, so it encodes as `cls`."""
    if cls in _OUTSIDE_VIEW:
        return _OUTSIDE_VIEW[cls]
    ns: dict[str, Any] = {}
    own = {f for f, _ in MAN["types"].get(f"{cls.__module__}.{cls.__qualname__}", {}).get("fields", [])}
    for name, site in EXT_SITES.items():
        owner, _, attr = name.rpartition(".")
        if attr.startswith("__") or attr in own:
            continue  # the class's own fields stay its own
        first = next((c for c in cls.__mro__ if attr in c.__dict__), None)
        if first is None or first.__module__.split(".")[0] in ("gui", "logic", "tui"):
            if first is not None or not any(f"{c.__module__}.{c.__qualname__}" == owner for c in cls.__mro__):
                continue
        elif f"{first.__module__}.{first.__qualname__}" != owner:
            continue
        if site["kind"] == "attr":
            ns[attr] = property(lambda self, n=name: _world().call(n, [self]))
        # Methods are patched on the outside class itself while a test runs (outside_world), so
        # `super().__init__()` reaches the stand-in too.
    outside_base = any(b.__module__.split(".")[0] not in ("gui", "logic", "tui", "builtins", "abc", "typing")
                       for b in cls.__mro__[1:])
    if outside_base and "__repr__" not in cls.__dict__:
        # The outside base's repr reads its own state (threading.Event's `_flag`), which an object
        # built here never got: a plain one, for the test framework's reports.
        ns["__repr__"] = lambda self: f"<{type(self).__qualname__} object>"
    if not ns:
        _OUTSIDE_VIEW[cls] = cls
        return cls
    view = type(cls.__name__, (cls,), ns)
    view.__module__, view.__qualname__ = cls.__module__, cls.__qualname__
    _OUTSIDE_VIEW[cls] = view
    return view


def _safe_repr_pprint(obj: Any, p: Any, cycle: bool) -> None:
    """Hypothesis's report of a drawn object, when the object's own `repr` fails (it was built
    field by field, never through `__init__`): a plain one, so the failure being reported shows."""
    try:
        _hypothesis_pretty_repr(obj, p, cycle)
    except Exception:
        p.text(f"<{type(obj).__qualname__} built field by field>")


import hypothesis.vendor.pretty as _hypothesis_pretty  # noqa: E402

_hypothesis_pretty_repr = _hypothesis_pretty._repr_pprint
_hypothesis_pretty._repr_pprint = _safe_repr_pprint


class _Shown:
    """A drawn value as Hypothesis reports it. Objects are built field by field, never through
    `__init__`, so their own `repr` may read state they never got (a CancelToken asks its
    threading.Event): a failing `repr` must not hide the failure being reported."""

    def __init__(self, value: Any) -> None:
        self.value = value

    def __repr__(self) -> str:
        try:
            return repr(self.value)
        except Exception:
            return f"<{type(self.value).__qualname__} built field by field>"


def _globals_used(f: str) -> list[str]:
    """The module globals *f* reads or writes: one it only writes (a setter) still holds a value
    before the call, which the Lean side must be given to report it unchanged if the call stops
    before writing."""
    entry = FUNCS[f]
    return entry.get("globals", []) + entry.get("globals_written", [])


def param_strategy(full: str, name: str, ty: dict, module: str) -> st.SearchStrategy:
    """What to draw for parameter *name* of *full*. A parameter typed ``X | Default``
    (``logic.settings``: "the configured setting") is translated as a dynamic value; it gets
    ``DEFAULT`` or a value of type ``X``, as its callers pass, not any value at all."""
    if ty["kind"] == "any":
        try:
            annotation = inspect.signature(resolve(full)).parameters[name].annotation
        except (KeyError, TypeError, ValueError):
            annotation = None
        if isinstance(annotation, str) and "Default" in annotation.split(" | "):
            from logic.settings import DEFAULT

            rest = [part for part in annotation.split(" | ") if part != "Default"]
            options = [st.just(DEFAULT)]
            options += [strategy({"kind": part}, module) for part in rest
                        if part in ("int", "float", "str")]
            if "None" in rest:
                options.append(st.none())
            return st.one_of(options)
    return strategy(ty, module)


def drawn(data: Any, strategy: st.SearchStrategy, label: str) -> Any:
    """`data.draw(strategy)`, reported through `_Shown`."""
    return data.draw(strategy.map(_Shown), label=label).value


def build(cls: type, names: list[str], vals: tuple) -> Any:
    if issubclass(cls, tuple):
        return cls(*vals)
    cls = outside_view(cls)
    # An exception must come from its own `__new__` (which sets `args`), not `object.__new__`.
    obj = cls.__new__(cls) if issubclass(cls, BaseException) else object.__new__(cls)
    for n, v in zip(names, vals, strict=False):
        object.__setattr__(obj, n, v)
    return obj


def encode(ty: dict, v: Any) -> Any:
    """A Python value as the Lean side's ``ToJson`` writes the corresponding Lean value."""
    k = ty["kind"]
    if k in ("str", "int", "bool"):
        return v
    if k == "float":
        return {"f64": struct.unpack("<Q", struct.pack("<d", float(v)))[0]}
    if k == "bytes":
        return {"bytes": bytes(v).hex()}
    if k == "exc":
        return encode_exception(v)
    if k == "ref" and isinstance(v, BaseException):
        return Heap.current.ref(v, ty["name"])  # an exception object as the heap object it is (`self`)
    if k in ("any", "ext", "ref"):
        return encode_any(v)
    if k == "unit":
        return None
    if k == "opt":
        return None if v is None else encode(ty["args"][0], v)
    if k == "list":
        return [encode(ty["args"][0], x) for x in v]
    if k == "set":
        return sorted((encode(ty["args"][0], x) for x in v), key=_dumps)
    if k == "tuple":
        items = [encode(a, x) for a, x in zip(ty["args"], v, strict=False)]
        if len(items) <= 1:
            return items[0] if items else None
        out = items[-1]
        for x in reversed(items[:-1]):
            out = [x, out]
        return out
    if k == "dict":
        return [[encode(ty["args"][0], a), encode(ty["args"][1], b)] for a, b in v.items()]
    if k == "user":
        info = MAN["types"][ty["name"]]
        if info["kind"] == "enum":
            assert isinstance(v, enum.Enum)
            return v.name
        return {f: encode(ft, getattr(v, f)) for f, ft in info["fields"]}
    raise AssertionError(k)


def encode_any(v: Any) -> Any:
    """A dynamic value as ``Py.Value``'s tagged JSON."""
    if isinstance(v, str) and type(v) is not str and type(v).__module__.split(".")[0] in ("gui", "logic", "tui"):
        # A src/ str subclass's object (NothingStarted): its text tagged with its class, as in Lean.
        return {"record": [f"{type(v).__module__}.{type(v).__qualname__}", [["__str__", str.__str__(v)]]]}
    if v is None or isinstance(v, (bool, str)):
        return v
    if isinstance(v, int):
        return v
    if isinstance(v, float):
        return encode({"kind": "float"}, v)
    if isinstance(v, bytes):
        return {"bytes": v.hex()}
    if isinstance(v, BaseException) and not isinstance(v, Handle):
        full = f"{type(v).__module__}.{type(v).__qualname__}"
        heap = (MAN["types"].get(full) or {}).get("kind") == "object"
        if not heap and (full.startswith("builtins.") or full.split(".")[0] in ("gui", "logic", "tui")):
            return encode_exception(v)  # (one with fields of its own is the heap object it is, below)
    if type(v) is object:
        # A module's `object()` sentinel: named by the constant holding it, as Lean names it.
        for mod in list(sys.modules.values()):
            if getattr(mod, "__name__", "").split(".")[0] in ("gui", "logic", "tui"):
                for k, x in vars(mod).items():
                    if x is v:
                        return {"record": ["builtins.object", [["__id__", f"{mod.__name__}.{k}"]]]}
    if isinstance(v, list):
        return {"list": [encode_any(x) for x in v]}
    if isinstance(v, types.GeneratorType) and v.gi_code.co_name != "<genexpr>":
        # A generator function's generator object: the model holds it on its heap (Py.newGenObj),
        # its function and arguments, not yet run. One not yet started is compared as that; a
        # started one (its frame mid-run) is not comparable: set aside.
        full = f"{v.gi_frame.f_globals.get('__name__')}.{v.__qualname__}" if v.gi_frame else ""
        if inspect.getgeneratorstate(v) == inspect.GEN_CREATED and full in FUNCS:
            return Heap.current.gen(v, full)
        if World.current is not None:
            World.current.unmodelled = True
        return None
    if isinstance(v, types.GeneratorType):
        # A generator expression handed to an outside call (`Counter(c for c in s)`): the stand-in
        # takes its items, run here and now (the model passes the list it built, its work done
        # before the call is recorded, exceptions included).
        return {"list": [encode_any(x) for x in v]}
    if isinstance(v, tuple):
        return {"tuple": [encode_any(x) for x in v]}
    if isinstance(v, (set, frozenset)):
        return {"list": sorted((encode_any(x) for x in v), key=_dumps)}
    if isinstance(v, (dict, types.MappingProxyType)):
        # (a read-only view, `Mapping`-typed, is the dict it shows: nothing writes through it)
        return {"dict": [[encode_any(a), encode_any(b)] for a, b in v.items()]}
    if isinstance(v, Handle):
        return {"handle": [v.cls, v.id]}
    if isinstance(v, enum.Enum):
        return {"enum": [f"{type(v).__module__}.{type(v).__qualname__}", v.name]}
    full = f"{type(v).__module__}.{type(v).__qualname__}"
    info = MAN["types"].get(full)
    if info is not None and info.get("kind") == "object":
        return Heap.current.ref(v, full)
    if info is not None and info.get("fields") is not None:
        return {"record": [full, [[f, encode_any(getattr(v, f))] for f, _ in info["fields"]]]}
    if isinstance(v, FuncProxy):
        # An outside function's (or class's) stand-in as a value: what it stands for, by name.
        kind = "builtins.type" if isinstance(_resolve_or(v.name, None), type) else "builtins.function"
        return {"record": [kind, [["__qualname__", v.name]]]}
    if isinstance(v, types.ModuleType):
        # A module as a value (an optional import): which module it is.
        return {"record": ["builtins.module", [["__name__", v.__name__]]]}
    if inspect.ismethod(v) and not isinstance(v.__self__, type):
        fn = v.__func__
        if fn.__module__.split(".")[0] in ("gui", "logic", "tui") and "<" not in fn.__qualname__:
            # A bound method of a src/ object: the object and its class's function, as Lean's
            # Py.methodValue has it.
            return {"record": ["builtins.method", [
                ["__self__", encode_any(v.__self__)],
                ["__func__", {"record": ["builtins.function",
                                         [["__qualname__", f"{fn.__module__}.{fn.__qualname__}"]]]}]]]}
    named = getattr(v, "__module__", None), getattr(v, "__qualname__", None)
    if inspect.isfunction(v) and named[0] and named[0].split(".")[0] in ("gui", "logic", "tui") and \
            named[1] and "<" in named[1]:
        # A lambda or nested function of src/ as a value: which function it is, as Lean's lifted
        # closure names it.
        return {"record": ["builtins.function", [["__qualname__", f"{named[0]}.{named[1]}"]]]}
    if named[0] and named[1] and "<" not in named[1] and not inspect.ismethod(v) and \
            not named[0].startswith("tests") and (isinstance(v, type) or inspect.isroutine(v)):
        # A function or class as a value: CPython's object for it, by module.qualname (as Lean names it).
        kind = "builtins.type" if isinstance(v, type) else "builtins.function"
        return {"record": [kind, [["__qualname__", f"{named[0]}.{named[1]}"]]]}
    if isinstance(v, type) or callable(v) or full.split(".")[0] not in ("gui", "logic", "tui"):
        return Heap.current.opaque(v)
    raise TypeError(f"not a Py.Value: {type(v).__name__}")


# --------------------------------------------------------------------------- the outside world
#
# A translated function's calls out of src/ are `Py.ext` sites in Lean. Here each one is a
# stand-in: it logs the call, answers with a value Hypothesis draws from the declared return type
# (or raises one of the exceptions the surrounding `except` clauses catch), and the same answers
# are replayed to Lean, which must make the same calls in the same order.

EXT_SITES: dict[str, dict] = {}
for _entry in FUNCS.values():
    for _name, _site in _entry.get("ext", {}).items():
        merged = EXT_SITES.setdefault(_name, {"kind": _site["kind"], "ret": _site["ret"], "raises": [], "targets": []})
        if "draw" in _site:
            merged.setdefault("draw", _site["draw"])
        for key in ("raises", "targets"):
            for item in _site[key]:
                if item not in merged[key]:
                    merged[key].append(item)


@functools.cache
def closure(full: str) -> tuple[str, ...]:
    """``full`` and every extracted function it calls, transitively (computed once per function:
    with nearly everything translated, a closure can reach most of src/)."""
    seen: dict[str, None] = {}  # (ordered, and a set for membership)
    todo = [full]
    while todo:
        f = todo.pop()
        if f in seen or f not in FUNCS:
            continue
        seen[f] = None
        todo.extend(FUNCS[f].get("calls", []))
    return tuple(seen)


def exception_class(fullname: str) -> type | None:
    short = fullname.rpartition(".")[2]
    cls = getattr(builtins, short, None) if fullname.startswith("builtins.") else None
    if cls is None:
        try:
            cls = resolve(fullname)
        except Exception:
            return None
    try:
        cls("x")
    except Exception:
        return None
    return cls


class Heap:
    """Objects of mutable src/ classes, numbered in the order they are first encoded."""

    current: Heap

    def __init__(self) -> None:
        self.addr: dict[int, int] = {}
        self.objs: list[list] = []
        self.keep: list[Any] = []

    def ref(self, obj: Any, cls: str) -> dict:
        if id(obj) not in self.addr:
            a = len(self.objs)
            self.addr[id(obj)] = a
            self.keep.append(obj)
            self.objs.append([cls, []])
            self.objs[a][1] = [[k, encode_any(v)] for k, v in attributes(obj, cls)]
        return {"ref": [cls, self.addr[id(obj)]]}

    def box(self, obj: Any, kind: str) -> dict:
        """A container parameter the function mutates: on the heap, as the Lean side has it
        (`Py.contents`), so the change shows in the heap after the call."""
        cls = {"list": "builtins.list", "set": "builtins.set", "dict": "builtins.dict"}[kind]
        if id(obj) not in self.addr:
            a = len(self.objs)
            self.addr[id(obj)] = a
            self.keep.append(obj)
            # (its slot first: encoding the items may put objects on the heap after it)
            self.objs.append([cls, []])
            self.objs[a][1] = [["__items__", encode_any(obj)]]
        return {"ref": [cls, self.addr[id(obj)]]}

    def gen(self, g: Any, full: str) -> dict:
        """A generator object not yet started, as Py.newGenObj makes it: the function, its
        arguments in order (a container it takes by reference on the heap, as the call has it)."""
        if id(g) not in self.addr:
            a = len(self.objs)
            self.addr[id(g)] = a
            self.keep.append(g)
            self.objs.append(["builtins.generator", []])
            entry = FUNCS[full]
            inout = set(entry.get("inout", []))
            given = g.gi_frame.f_locals
            vals = []
            for name, ty in entry.get("params", []):
                x = given.get(name)
                if name in inout and ty.get("kind") in ("list", "set", "dict"):
                    vals.append(self.box(x, ty["kind"]))
                elif name in inout and ty.get("kind") == "opt" and x is not None:
                    vals.append(self.box(x, ty["args"][0]["kind"]))
                else:
                    vals.append(encode_any(x))
            self.objs[a][1] = [["__lean__", full], ["__args__", {"list": vals}], ["__state__", "new"]]
        return {"ref": ["builtins.generator", self.addr[id(g)]]}

    #: Opaque objects' handle numbers start here, apart from the stand-ins' (World.new_handle).
    OPAQUE = 1_000_000

    def opaque(self, obj: Any) -> dict:
        """An object the model has no value for (a class used as a factory, a function, an outside
        object): a handle, the same one for the same object, so `is` keeps its meaning."""
        # (numbered once for the whole run, not per registry: the module state handed to the Lean
        # side and the trace recorded during the call are encoded through different registries)
        if id(obj) not in _OPAQUE:
            _OPAQUE[id(obj)] = (Heap.OPAQUE + len(_OPAQUE), obj)  # (kept alive: its id stays its own)
        return {"handle": [f"{type(obj).__module__}.{type(obj).__qualname__}", _OPAQUE[id(obj)][0]]}


Heap.current = Heap()
#: Opaque objects' handle numbers, for the whole run (Heap.opaque).
_OPAQUE: dict[int, tuple[int, Any]] = {}


def attributes(obj: Any, cls: str) -> list[tuple[str, Any]]:
    """The attributes an object has set: its ``__dict__``, or its ``__slots__`` that are filled."""
    if isinstance(obj, BaseException):
        # `args` lives in a slot of BaseException, not in `__dict__`.
        return [("args", obj.args)] + list(vars(obj).items())
    if hasattr(obj, "__dict__"):
        return list(vars(obj).items())
    names = [f for f, _ in MAN["types"][cls]["fields"]]
    return [(n, getattr(obj, n)) for n in names if hasattr(obj, n)]


def canonical(roots: list[Any], heap: list[list]) -> tuple[list[Any], list[list]]:
    """Renumber heap objects in the order a walk from ``roots`` meets them, attributes sorted:
    two heaps that differ only in addresses come out equal."""
    order: dict[int, int] = {}
    out: list[list] = []

    def walk(j: Any) -> Any:
        if isinstance(j, dict):
            if set(j) == {"ref"} and j["ref"][0] in ("builtins.list", "builtins.dict", "builtins.set"):
                # A container object (boxed when first shared): compared as what it holds now, as
                # Python's container fields are encoded.
                held = dict(heap[j["ref"][1]][1]).get("__items__")
                return walk(held)
            if set(j) == {"ref"}:
                cls, a = j["ref"]
                if a not in order:
                    order[a] = len(out)
                    out.append([cls, None])
                    attrs = sorted(heap[a][1], key=lambda p: p[0])
                    out[order[a]][1] = [[k, walk(v)] for k, v in attrs]
                return {"ref": [cls, order[a]]}
            if set(j) == {"record"} and j["record"][0] == "builtins.function":
                # A function object is which function it is (Lean's lifted closure also carries
                # its Lean name and captured values, which Python's object keeps out of sight).
                return {"record": ["builtins.function",
                                   [walk(p) for p in j["record"][1] if p[0] not in ("__lean__", "__captured__", "__kwdefaults__")]]}
            return {k: walk(v) for k, v in j.items()}
        if isinstance(j, list):
            return [walk(x) for x in j]
        return j

    return [walk(r) for r in roots], out


def first_difference(a: Any, b: Any, path: str = "") -> str:
    """Where two JSON values first differ, for a readable failure."""
    if type(a) is not type(b):
        return f"{path}: Lean {_dumps(a)[:120]} / Python {_dumps(b)[:120]}"
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if a.get(k) != b.get(k):
                return first_difference(a.get(k), b.get(k), f"{path}.{k}")
    if isinstance(a, (list, tuple)):
        if len(a) != len(b):
            return f"{path}: lengths {len(a)} (Lean) / {len(b)} (Python)"
        for i, (x, y) in enumerate(zip(a, b, strict=True)):
            if x != y:
                return first_difference(x, y, f"{path}[{i}]")
    return f"{path}: Lean {_dumps(a)[:120]} / Python {_dumps(b)[:120]}"


#: Examples compared, by function: a test with none says so (skips).
COMPARED: collections.Counter[str] = collections.Counter()

#: Why examples were set aside, by function (named when every example was).
SET_ASIDE: collections.defaultdict[str, collections.Counter[str]] = collections.defaultdict(collections.Counter)

#: Python's orderings: an outside object's, a bool by default (the model's sort asks them: sortLt).
ORDERINGS = {"__lt__", "__le__", "__gt__", "__ge__"}

#: An event's flag, which loops run until: a True answer is its being set (World.call).
STOPS = {"threading.Event.is_set", "threading.Event.wait"}

#: Methods that read from a stream: an empty answer is its end (World.call).
READS = {"read", "read1", "readline", "recv", "recv_into", "readinto", "readlines", "get_nowait"}


class CallBudget(BaseException):
    """An example that would make more outside calls than World.BUDGET."""


class World:
    current: World | None = None

    def __init__(self, data: st.DataObject, module: str, sites: dict[str, dict] | None = None) -> None:
        self.data = data
        self.module = module
        #: The function under test's own outside-call sites: the same name (a deque's
        #: `__iter__`, say) answers different types in different functions.
        self.sites = sites or {}
        self.calls: list[list] = []
        self.answers: list[dict] = []
        #: An example this harness cannot hand to the Lean side (a generator object: encode_any).
        self.unmodelled = False
        #: Heap objects first brought by outside answers, by address, as they were then.
        self.answer_objs: dict[int, list] = {}
        self.next_id = 1
        self.drawn = 0  # outside calls answered by drawing (the budget's count)

    def compute(self, name: str, args: list[Any], kwargs: dict[str, Any]) -> tuple[Any] | None:
        """Answer a call on pure values (PURE) by making it on the real values: the answer, as a
        one-tuple, recorded as a drawn one is; None for any other call."""
        found = _computable(name, args)
        if found is None or found[0] is None:
            return None
        target, attr = found
        real = [a.real if isinstance(a, Live) else a for a in args]
        kw = {k: (v.real if isinstance(v, Live) else v) for k, v in kwargs.items()}
        site = self.sites.get(name) or EXT_SITES.get(name) or {"kind": "method"}
        try:
            if attr == "":
                value = target(*real, **kw)  # a PURE class called: its constructor
            elif args and isinstance(args[0], Live):
                got = getattr(target, attr)
                value = got if site["kind"] == "attr" else got(*real[1:], **kw)
            elif site["kind"] == "attr":
                value = getattr(target, attr)  # a PURE class's own attribute (`datetime.max`)
            else:
                value = getattr(target, attr)(*real, **kw)  # a PURE class's own method
        except Exception as exc:  # the real call's exception is the answer
            mro = [c.__name__ for c in type(exc).__mro__[:-1]]
            self.answers.append({"raise": [type(exc).__name__, mro, str(exc), [encode_any(a) for a in exc.args]]})
            raise
        if value is NotImplemented:
            return None
        ret = site.get("ret") or {}
        if isinstance(value, collections.abc.Iterator) and ret.get("kind") == "list":
            # An iterator the model takes as its items (`finditer`: a list of matches), as a drawn
            # answer is: its items, pure ones kept live.
            value = [self.live(x) if f"{type(x).__module__}.{type(x).__qualname__}" in PURE else x
                     for x in value]
        elif attr == "__iter__":
            # Iterating: its items, as the model asks for them (Handle.__iter__), pure ones kept live.
            value = [self.live(x) if f"{type(x).__module__}.{type(x).__qualname__}" in PURE else x
                     for x in value]
        elif f"{type(value).__module__}.{type(value).__qualname__}" in PURE or \
                isinstance(value, collections.abc.Iterator):
            # (an iterator a pure call returns, `finditer`'s: its items computed too.) Named as the
            # call is declared to return, as a drawn answer is: the model goes by that class.
            value = self.live(value, ret["name"] if ret.get("kind") == "ext" else None)
        self.answers.append({"ret": encode_any(value)})
        return (value,)

    def live(self, value: Any, cls: str | None = None) -> Live:
        h = Live(cls or f"{type(value).__module__}.{type(value).__qualname__}", self.next_id, value)
        self.next_id += 1
        return h

    def new_handle(self, ty: dict) -> Handle:
        h = Handle(ty["name"], self.next_id, ty.get("ret"))
        self.next_id += 1
        return h

    #: Outside calls one example may make: a loop stepping through time (CronCadence._search) makes
    #: hundreds of thousands, each answer drawn; such an example is discarded, on both sides.
    BUDGET = 2000

    def call(self, name: str, args: list[Any], kwargs: dict[str, Any] | None = None) -> Any:
        # (the budget bounds what is drawn; computed answers (compute) cost no data, and only a
        # runaway loop reaches their much larger limit)
        if self.drawn >= self.BUDGET or len(self.calls) >= 20 * self.BUDGET:
            raise CallBudget(name)
        # ``str()`` of a dynamic value reaches ``__str__`` without a site the translator saw.
        site = (self.sites.get(name) or self.sites.get("*." + name.rsplit(".", 1)[-1]) or
                EXT_SITES.get(name)) or {"kind": "method", "raises": [], "targets": [],
                                       "ret": {"kind": "str"} if name.endswith(".__str__") else
                                       {"kind": "bool"} if name.rsplit(".", 1)[-1] in ORDERINGS else None}
        if site["ret"] is None and _computable(name, args) is None:
            # (a computed call needs no site: its answer is the real one, World.compute)
            raise AssertionError(f"outside call {name} has no site")
        enc = [encode_any(a) for a in args]
        if kwargs:
            enc.append({"dict": [[k, encode_any(v)] for k, v in kwargs.items()]})
        self.calls.append([name, enc])
        computed = self.compute(name, args, kwargs or {})
        if computed is not None:
            return computed[0]
        if site["ret"] is None:
            raise AssertionError(f"outside call {name} has no site")
        self.drawn += 1
        # Stand-ins raise ordinary exceptions only: a bare BaseException (KeyboardInterrupt and the
        # like) would also cut through the test framework's own control flow.
        raises = [r for r in site["raises"]
                  if (c := exception_class(r[0])) is not None and issubclass(c, Exception)]
        if raises and self.data.draw(st.integers(0, 3), label=f"{name} raises?") == 0:
            fullname, mro = self.data.draw(st.sampled_from(raises), label=f"{name} raises")
            exc = exception_class(fullname)(self.data.draw(TEXT, label="message"))
            self.answers.append({"raise": [type(exc).__name__, mro, str(exc), [encode_any(a) for a in exc.args]]})
            raise exc
        ret = site["ret"]
        draw = site.get("draw")
        if name == "callable.__call__" and args and isinstance(args[0], Handle) and args[0].ret:
            # (the callable's own declared result: one site name serves every callable the code
            # calls, so the site's draw hint is not this one's)
            ret, draw = args[0].ret, None
        # Python itself checks some answers: a length is never negative. The context managers the
        # sources use (locks, files) never suppress an exception: `__exit__` answers None.
        answer = st.integers(0, 40) if name.endswith(".__len__") else \
            st.none() if name.endswith(".__exit__") else strategy(draw or ret, self.module)
        if name in STOPS and ret.get("kind") == "bool":
            # An event a loop waits on is set in the end (the process stops): often enough that a
            # loop until it is gets there within the call budget.
            answer = st.one_of(st.just(True), answer)
        if name.rsplit(".", 1)[-1] in READS and ret.get("kind") in ("bytes", "str"):
            # A read answers with nothing at the end of the stream: often enough (two in three) that
            # a loop reading to the end gets there before the example's data runs out.
            empty = b"" if ret["kind"] == "bytes" else ""
            answer = st.one_of(st.just(empty), st.just(empty), answer)
        try:
            value = drawn(self.data, answer, f"{name} returns")
        except Frozen:
            # Asked again after the example's data ran out (a `finally` after the read loop that
            # exhausted it): over budget, as the call limit is.
            raise CallBudget(name) from None
        heap = getattr(Heap, "current", None)
        n = len(heap.objs) if heap is not None else 0
        self.answers.append({"ret": encode_any(value)})
        if heap is not None:
            # Objects the answer brings that the heap had not seen: as they are now, for the Lean
            # side's heap at the same addresses (Lean.heap_for).
            for i in range(n, len(heap.objs)):
                self.answer_objs[i] = copy.deepcopy(heap.objs[i])
        return value


def _computable(name: str, args: list[Any]) -> tuple[Any, str] | None:
    """The real thing a call on pure values acts on (a Live's value, or a PURE class) and its
    attribute; None for any other call (answered by drawing)."""
    owner, attr = name.rsplit(".", 1)
    if attr in CLOCK or any(isinstance(a, Handle) and not isinstance(a, Live) for a in args):
        return None
    if any(callable(a) and not isinstance(a, (type, Handle)) for a in args[1:]):
        # (a function handed to the real call, `pattern.sub(fn, s)`, would be called with real
        # values, its calls unrecorded: such a call is answered by drawing)
        return None
    if args and isinstance(args[0], Live):
        return args[0].real, attr
    if name in PURE:
        return _resolve_or(name, None), ""
    if owner in PURE:
        return _resolve_or(owner, None), attr
    return None


def _world() -> World:
    assert World.current is not None, "an outside call outside a test"
    return World.current



@pytest.fixture(autouse=True)
def commands_run_in_a_sandbox() -> None:
    """The suite's own fixture (tests/conftest.py) replaces ``allowances.commands_confined`` with
    ``lambda: True``. Here Python's real function is the one compared with Lean's, so it stays."""

class Handle:
    """A stand-in for an object from outside src/: every use is an outside call."""

    __slots__ = ("cls", "id", "ret")

    def __init__(self, cls: str, hid: int, ret: dict | None = None) -> None:
        self.cls, self.id, self.ret = cls, hid, ret

    def __getattr__(self, attr: str) -> Any:
        if attr.startswith("__") or (attr.startswith("_") and attr.endswith("_")):
            # (and the printers' hooks, `_repr_pretty_`, `_ipython_display_`: reporting an example
            # must not draw outside answers, or the replay draws differently)
            raise AttributeError(attr)
        name = f"{self.cls}.{attr}"
        site = (_world().sites.get(name) or _world().sites.get(f"*.{attr}") or EXT_SITES.get(name))
        if site is None:
            # A method the code calls by another type than the stand-in's (`cast(BufferedReader,
            # popen.stdout)` on an `IO` stand-in): the one site of that name the code has.
            named = [n for n, st_ in _world().sites.items()
                     if n.rsplit(".", 1)[-1] == attr and st_["kind"] == "method"]
            if len(named) == 1:
                name, site = named[0], _world().sites[named[0]]
        if site is None:
            # An attribute read on a value the code only knows dynamically (`response.headers` with
            # `response: Any`): the model reads it by the object's class at run time, an outside
            # read of any value (the translator's dyn_attr, its arm for any outside object).
            site = _world().sites[name] = {"kind": "attr", "raises": [], "targets": [], "ret": {"kind": "any"}}
        if site["kind"] == "attr":
            return _world().call(name, [self])
        return lambda *a, **k: _world().call(name, [self, *a], k)

    def __setattr__(self, attr: str, value: Any) -> None:
        if attr in Handle.__slots__:
            object.__setattr__(self, attr, value)
            return
        name = f"{self.cls}.__setattr__"
        _world().sites.setdefault(name, {"kind": "method", "raises": [], "targets": [], "ret": {"kind": "unit"}})
        _world().call(name, [self, attr, value])

    def __call__(self, *a: Any, **k: Any) -> Any:
        return _world().call("callable.__call__", [self, *a], k)

    def __str__(self) -> str:
        return _world().call(f"{self.cls}.__str__", [self])

    def __format__(self, spec: str) -> str:
        return str(self)

    def __iter__(self) -> Any:
        return iter(_world().call(f"{self.cls}.__iter__", [self]))

    def __len__(self) -> int:
        return _world().call(f"{self.cls}.__len__", [self])

    # Orderings and arithmetic: the object's own methods, outside calls, as the model makes them
    # (the left operand's; the right one's reflected method when the left is not an outside object).
    def __lt__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__lt__", [self, other])

    def __le__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__le__", [self, other])

    def __gt__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__gt__", [self, other])

    def __ge__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__ge__", [self, other])

    def __add__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__add__", [self, other])

    def __radd__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__radd__", [self, other])

    def __sub__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__sub__", [self, other])

    def __rsub__(self, other: Any) -> Any:
        return _world().call(f"{self.cls}.__rsub__", [self, other])

    def __reversed__(self) -> Any:
        # CPython's reversed() calls `__reversed__` when the class has one (as the model does,
        # for a class whose stubs declare it); otherwise the model reverses its items.
        if f"{self.cls}.__reversed__" in _world().sites or f"{self.cls}.__reversed__" in EXT_SITES:
            return iter(_world().call(f"{self.cls}.__reversed__", [self]))
        return reversed(list(iter(self)))

    def __next__(self) -> Any:
        return _world().call(f"{self.cls}.__next__", [self])

    def __getitem__(self, key: Any) -> Any:
        return _world().call(f"{self.cls}.__getitem__", [self, key])

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Handle) and (other.cls, other.id) == (self.cls, self.id)

    def __hash__(self) -> int:
        return hash((self.cls, self.id))

    def __bool__(self) -> bool:
        return True

    def __enter__(self) -> Any:
        return _world().call(f"{self.cls}.__enter__", [self])

    def __exit__(self, kind: Any, value: Any, tb: Any) -> Any:
        return _world().call(f"{self.cls}.__exit__", [self, kind.__name__ if kind else None])

    def __repr__(self) -> str:
        return f"<{self.cls} #{self.id}>"


def _binary(op: str) -> Any:
    def forward(self: Handle, other: Any) -> Any:
        return _world().call(f"{self.cls}.__{op}__", [self, other])

    def backward(self: Handle, other: Any) -> Any:
        return _world().call(f"{self.cls}.__r{op}__", [self, other])
    return forward, backward


for _op in ("add", "sub", "mul", "truediv", "floordiv", "mod", "or", "and"):
    _f, _b = _binary(_op)
    setattr(Handle, f"__{_op}__", _f)
    setattr(Handle, f"__r{_op}__", _b)


class Live(Handle):
    """A stand-in holding a real value of a pure stdlib class (a datetime): every use is still an
    outside call, recorded and replayed to the model, but answered by computing it (World.call)."""

    __slots__ = ("real",)

    def __init__(self, cls: str, hid: int, real: Any) -> None:
        super().__init__(cls, hid)
        object.__setattr__(self, "real", real)

    def __len__(self) -> int:
        if not hasattr(type(self.real), "__len__"):
            # As if it had none, as the real one has none (`list(finditer(...))` asks for a length
            # first, and goes on without one on a TypeError; nothing is recorded).
            raise TypeError(f"object of type '{type(self.real).__name__}' has no len()")
        return super().__len__()


#: Classes whose values the outside world computes rather than draws: pure, deterministic,
#: and stdlib (no clock is read through them but `fromtimestamp`'s given instant).
PURE = {"datetime.datetime", "datetime.timedelta", "datetime.date", "datetime.time", "re.Pattern", "re.Match"}
# (CPython 3.11's: the model's sort makes that version's comparisons, Py.cpythonSort; the project
# declares 3.11, pyproject.toml. Another version's sort can compare outside objects differently.)


#: A PURE class's methods that read the clock (`datetime.now()`): answered by drawing, as the clock
#: is outside; computing them would make an example's outcome depend on when it runs.
CLOCK = {"now", "today", "utcnow"}

#: How a real value of each PURE class is drawn (an argument or field of that type). Naive
#: datetimes, as the sources make them (`fromtimestamp` without a zone), in years Python can
#: always step a year past.
PURE_VALUES: dict[str, st.SearchStrategy] = {
    "datetime.datetime": st.datetimes(min_value=datetime.datetime(1971, 1, 1), max_value=datetime.datetime(9990, 1, 1)),
    "datetime.date": st.dates(min_value=datetime.date(1971, 1, 1), max_value=datetime.date(9990, 1, 1)),
    "datetime.timedelta": st.timedeltas(min_value=datetime.timedelta(days=-3650), max_value=datetime.timedelta(days=3650)),
    "datetime.time": st.times(),
}


class FuncProxy:
    """A module-level function or class from outside src/, as the code under test sees it; a class
    also answers its own attributes (`Path.home()` beside `Path(...)`)."""

    def __init__(self, name: str, attrs: dict[tuple[str, ...], Any] | None = None) -> None:
        self.name = name
        self._attrs = attrs or {}

    def __call__(self, *a: Any, **k: Any) -> Any:
        return _world().call(self.name, list(a), k)

    def __getattr__(self, attr: str) -> Any:
        if attr.startswith("_") or (attr,) not in self._attrs:
            raise AttributeError(f"{self.name}.{attr}")
        return self._attrs[(attr,)]


class ModuleProxy:
    """A module global (``os``, ``time``) whose listed attributes are stand-ins."""

    def __init__(self, real: Any, routes: dict[tuple[str, ...], Any], prefix: tuple[str, ...] = ()) -> None:
        self._real, self._routes, self._prefix = real, routes, prefix

    def __getattr__(self, attr: str) -> Any:
        path = self._prefix + (attr,)
        if path in self._routes:
            return self._routes[path]
        if any(r[: len(path)] == path for r in self._routes):
            return ModuleProxy(getattr(self._real, attr), self._routes, path)
        return getattr(self._real, attr)


@contextlib.contextmanager
def outside_world(functions: list[str]) -> Any:
    """Install the stand-ins every function in ``functions`` reaches, in their modules' globals."""
    routes: dict[tuple[str, str], dict[tuple[str, ...], Any]] = {}
    cells: list[tuple[Any, Any]] = []  # a dataclass's default factory, where its __init__ holds it
    for f in functions:
        for name, site in FUNCS[f].get("ext", {}).items():
            for t in site["targets"]:
                if "factory" in t:
                    cls_name, field_name = t["factory"]
                    cls = resolve(cls_name)
                    factory = cls.__dataclass_fields__[field_name].default_factory
                    for cell in cls.__init__.__closure__ or ():
                        if cell.cell_contents is factory:
                            cells.append((cell, factory))
                            cell.cell_contents = FuncProxy(name)
                    continue
                routes.setdefault((t["module"], t["global"]), {})[tuple(t["path"])] = FuncProxy(name)
        for key, cls in FUNCS[f].get("ext_globals", {}).items():
            module, _, dotted = key.partition(":")
            glob, *path = dotted.split(".")
            real = _resolve_or(f"{module}.{dotted}", None) if cls in PURE else None
            # (a pure value, a compiled pattern: the real one, its uses computed; World.compute)
            routes.setdefault((module, glob), {})[tuple(path)] = (
                Live(cls, zlib.crc32(key.encode()), real) if real is not None else Handle(cls, zlib.crc32(key.encode())))
    saved = []
    patched: list[tuple[type, str, Any]] = []
    try:
        # A method of an outside base class of a src/ class (threading.Event.__init__ under
        # CancelToken): the stand-in answers it, however it is reached (`super()` included).
        for f in functions:
            for name, site in FUNCS[f].get("ext", {}).items():
                owner, _, attr = name.rpartition(".")
                base = OUTSIDE_BASES.get(owner)
                if base is None or site["kind"] == "attr" or not hasattr(base, attr):
                    continue  # (a method the class only inherits is patched on it too)
                if any(b is base and a == attr for b, a, _ in patched):
                    continue
                stand_in = (lambda n: lambda self, *a, **k: _world().call(n, [self, *a], k))(name)
                try:
                    old_attr = base.__dict__.get(attr, _INHERITED)
                    setattr(base, attr, stand_in)
                    patched.append((base, attr, old_attr))
                except (TypeError, AttributeError):
                    continue
        for (module, glob), table in routes.items():
            mod = _import_module(module)
            missing = glob not in mod.__dict__
            old = mod.__dict__.get(glob)
            if () in table:
                whole = table[()]
                proxy = FuncProxy(whole.name, {p: v for p, v in table.items() if p}) \
                    if isinstance(whole, FuncProxy) else whole
            else:
                # (a module the function imports in its own body, `import time` inside it, is no
                # global of its module: the module of that name stands behind the proxy)
                base = old if old is not None else getattr(builtins, glob, None) or _import_module(glob)
                proxy = ModuleProxy(base, table)
            setattr(mod, glob, proxy)
            saved.append((mod, glob, missing, old))  # (only once installed: restored below)
        yield
    finally:
        # Each stand-in is taken out on its own: one that cannot be must not leave the rest in
        # place for the tests that follow.
        for cell, factory in reversed(cells):
            cell.cell_contents = factory
        for base, attr, old_attr in reversed(patched):
            with contextlib.suppress(AttributeError, TypeError):
                if old_attr is _INHERITED:
                    delattr(base, attr)  # it was inherited: back to that
                else:
                    setattr(base, attr, old_attr)
        for mod, glob, missing, old in reversed(saved):
            with contextlib.suppress(AttributeError, TypeError):
                if missing:
                    delattr(mod, glob)
                else:
                    setattr(mod, glob, old)


def normalise(ty: dict | None, j: Any) -> Any:
    """Compare up to what Python leaves unordered: sets anywhere inside (by the declared type),
    and ``null`` object members (Lean omits ``none`` fields)."""
    k = (ty or {}).get("kind")
    if k == "set" and isinstance(j, list):
        return sorted((normalise(ty["args"][0], x) for x in j), key=_dumps)
    if k in ("list", "opt") and isinstance(j, list):
        return [normalise(ty["args"][0], x) for x in j]
    if k == "opt":
        return normalise(ty["args"][0], j)
    if k == "dict" and isinstance(j, list) and all(isinstance(p, list) and len(p) == 2 for p in j):
        return [[normalise(ty["args"][0], a), normalise(ty["args"][1], b)] for a, b in j]
    if k == "tuple" and isinstance(j, list) and len(j) == 2 and len(ty["args"]) >= 2:
        return [normalise(ty["args"][0], j[0]),
                normalise({"kind": "tuple", "args": ty["args"][1:]} if len(ty["args"]) > 2 else ty["args"][1], j[1])]
    if k == "user" and isinstance(j, dict):
        fields = dict(MAN["types"].get(ty["name"], {}).get("fields", []))
        return {a: normalise(fields.get(a), b) for a, b in j.items() if b is not None}
    if isinstance(j, dict):
        return {a: normalise(None, b) for a, b in j.items() if b is not None}
    if isinstance(j, list):
        return [normalise(None, x) for x in j]
    return j


def heap_for(before: list[list], brought: dict[int, list]) -> list[list]:
    """The heap the Lean side starts from: the objects from before the call, and those outside
    answers bring, each at its own address (the addresses between belong to objects the code makes,
    which the Lean side makes itself: placeholders it never reads)."""
    if not brought:
        return before
    out = list(before)
    for i in range(len(before), max(brought) + 1):
        out.append(brought.get(i, ["builtins.object", []]))
    return out


def unaddressed(j: Any) -> Any:
    """`j` with every heap reference's address left out (its class kept)."""
    if isinstance(j, dict) and set(j) == {"ref"}:
        return {"ref": [j["ref"][0], None]}
    if isinstance(j, dict):
        return {a: unaddressed(b) for a, b in j.items()}
    if isinstance(j, (list, tuple)):
        return type(j)(unaddressed(y) for y in j)
    return j


def renumber_new(j: Any, n_before: int) -> Any:
    """`j` with the heap objects made after the first `n_before` renumbered by first appearance."""
    seen: dict[int, int] = {}

    def walk(x: Any) -> Any:
        if isinstance(x, dict) and set(x) == {"ref"}:
            cls, addr = x["ref"]
            if addr >= n_before:
                addr = n_before + seen.setdefault(addr, len(seen))
            return {"ref": [cls, addr]}
        if isinstance(x, dict) and set(x) == {"record"} and x["record"][0] == "builtins.function":
            # which function (Lean's lifted closure also carries its Lean name and captures)
            return {"record": ["builtins.function",
                               [walk(p) for p in x["record"][1] if p[0] not in ("__lean__", "__captured__", "__kwdefaults__")]]}
        if isinstance(x, dict):
            return {a: walk(b) for a, b in x.items()}
        if isinstance(x, list):
            return [walk(y) for y in x]
        return x

    return walk(j)


def normalise_value(v: Any) -> Any:
    """`normalise` for dynamic values (Py.Value JSON, as heaps hold them): a record field or object
    attribute whose declared type is a set holds its members in no particular order."""
    if isinstance(v, dict) and set(v) == {"record"}:
        cls, fields = v["record"]
        return {"record": [cls, normalise_fields(cls, fields)]}
    if isinstance(v, dict):
        return {a: normalise_value(b) for a, b in v.items()}
    if isinstance(v, list):
        return [normalise_value(x) for x in v]
    return v


def normalise_fields(cls: str, fields: list) -> list:
    declared = dict(MAN["types"].get(cls, {}).get("fields", []))
    out = []
    for name, val in fields:
        val = normalise_value(val)
        if (declared.get(name) or {}).get("kind") == "set" and isinstance(val, dict) and "list" in val:
            val = {"list": sorted(val["list"], key=_dumps)}
        out.append([name, val])
    return out


def normalise_heap(heap: list) -> list:
    def one(cls: str, attrs: list) -> list:
        if cls == "builtins.set":  # a set's items have no order
            return [[k, {"list": sorted(v["list"], key=_dumps)} if isinstance(v, dict) and "list" in v else v]
                    for k, v in attrs]
        return normalise_fields(cls, attrs)
    return [[cls, one(cls, attrs)] for cls, attrs in heap]


def call_python(full: str, entry: dict, args: list[Any]) -> Any:
    result = _call_python(full, entry, args)
    # A generator function's result is the items it yields, iterated to the end at once (as the
    # Lean side runs it: Py.Gen.toList).
    if entry.get("iterator"):
        # An iterator returned: its items, at most 100 (it may be endless; the Lean side takes as many).
        return list(itertools.islice(result, 100))
    if entry.get("generator"):
        # An @contextmanager function returns its generator wrapped: the items are the generator's.
        gen = getattr(result, "gen", result)
        if entry.get("generator_returns"):
            # One that returns a value: its items, then that value (StopIteration's), as a pair.
            items = []
            while True:
                try:
                    items.append(next(gen))
                except StopIteration as stop:
                    return (items, stop.value)
        return list(gen)
    return result


def _call_python(full: str, entry: dict, args: list[Any]) -> Any:
    kind = entry.get("kind", "function")
    owner, _, name = full.rpartition(".")
    names = [n for n, _ in entry["params"]]
    kw: dict[str, Any] = {}
    pos: list[Any] = []
    for n, a in zip(names, args, strict=False):
        if n == entry.get("varargs"):
            pos.extend(a)  # `*args`: the list spread
        elif n == entry.get("varkw"):
            kw.update(a)  # `**kwargs`: the dict expanded
        elif n in entry.get("kwonly", []):
            kw[n] = a
        else:
            pos.append(a)
    if kind == "property":
        return getattr(resolve(owner), name).fget(args[0])
    if kind == "method":
        return resolve(owner).__dict__[name](*pos, **kw)
    if kind == "classmethod":
        return getattr(resolve(owner), name)(*pos, **kw)
    if kind == "staticmethod":
        return resolve(owner).__dict__[name].__func__(*pos, **kw)
    return resolve(full)(*pos, **kw)


@contextlib.contextmanager
def installed(values: dict[str, Any]) -> Any:
    """Module globals set to drawn values for the call, restored after."""
    saved = []
    try:
        for full, v in values.items():
            mod_name, _, name = full.rpartition(".")
            mod = _import_module(mod_name)
            saved.append((mod, name, getattr(mod, name)))
            setattr(mod, name, v)
        yield
    finally:
        for mod, name, old in reversed(saved):
            setattr(mod, name, old)


@functools.cache
def source_constants() -> dict[str, Any]:
    """Every extracted constant as the source defines it, from a fresh interpreter: the test
    suite's fixtures patch some (``tests/conftest.py`` shortens the retry delays)."""
    code = (
        "import json, sys; sys.path[:0] = [sys.argv[1], sys.argv[2]]\n"
        "from tests.model.test_extracted import FUNCS, resolve, encode\n"
        "print(json.dumps({k: encode(v['ret'], resolve(k)) for k, v in FUNCS.items() "
        "if v.get('kind') == 'const'}))\n"
    )
    out = subprocess.run([sys.executable, "-c", code, str(ROOT), str(ROOT / "src")],
                         capture_output=True, text=True, check=True, cwd=ROOT)
    return json.loads(out.stdout)


@pytest.mark.parametrize("full", SELECTED)
def test_extracted_agrees_with_python(full: str, lean: Lean) -> None:
    entry = FUNCS[full]
    params = entry.get("params", [])
    module = entry["module"]

    # No shrinking: objects drawn several levels deep (a SessionBridge holding sessions holding
    # agents) make it search without end; a failure still fails, with the example as drawn.
    @settings(max_examples=EXAMPLES, deadline=None, database=None, phases=[Phase.explicit, Phase.generate],
              suppress_health_check=list(HealthCheck), derandomize=True)
    @given(st.data())
    def check(data: st.DataObject) -> None:
        world = World(data, module, entry.get("ext"))
        World.current = world
        try:
            args = [drawn(data, param_strategy(full, n, t, module), n) for n, t in params]
            # Module state the code reads (a registry filled at import) is an input like the
            # arguments: drawn, installed in its module for Python, given to Lean.
            state = {g: drawn(data, strategy(FUNCS[g]["ret"], FUNCS[g]["module"]), g)
                     for f in closure(full) for g in _globals_used(f) if FUNCS.get(g, {}).get("state")}
            # Encode the arguments before the call mutates them.
            Heap.current = Heap()
            inout = set(entry.get("inout", []))

            def enc_arg(p: list, a: Any) -> Any:
                if p[1].get("as_value"):
                    return encode_any(a)  # held by the Lean side as a dynamic value (an iterator)
                if p[0] not in inout:
                    return encode(p[1], a)
                if p[1]["kind"] == "opt":  # an optional container: None, or the container on the heap
                    return None if a is None else Heap.current.box(a, p[1]["args"][0]["kind"])
                return Heap.current.box(a, p[1]["kind"])
            before = [enc_arg(p, a) for p, a in zip(params, args, strict=False)]
            state_enc = {g: encode_any(v) for g, v in state.items()}  # a Py.Value, as globals are
            before_heap = copy.deepcopy(Heap.current.objs)  # a snapshot: encoding during the call appends
            for f in closure(full):
                # `@lru_cache` functions start each example empty, as the model's cache does.
                clear = getattr(_resolve_or(f, None), "cache_clear", None)
                if callable(clear):
                    clear()
            with outside_world(closure(full)), installed(state):
                result = None
                try:
                    result = call_python(full, entry, list(args))
                    if entry.get("returns_self"):
                        # A frozen record's `__post_init__` set its fields in place; the Lean side
                        # returns the record it leaves.
                        result = args[0]
                    want = ("ok", None)
                except CallBudget:
                    # A loop driven by outside answers that this example's draws keep going (a
                    # stream that never ends): the example is set aside, not the test; only if
                    # every example is does the test say so (Unsatisfiable, below).
                    SET_ASIDE[full][f"over {World.BUDGET} drawn outside calls"] += 1
                    if getattr(data.conjecture_data, "frozen", False):
                        return  # (its data ran out: Hypothesis can be asked nothing more of it)
                    reject()
                except BaseException as e:
                    # Any exception the code raises is an outcome (SystemExit too); the test
                    # machinery's own (pytest's, Hypothesis's, an interrupt) are not.
                    if isinstance(e, (KeyboardInterrupt, GeneratorExit)) or \
                            type(e).__module__.split(".")[0] in ("_pytest", "pytest", "hypothesis"):
                        raise
                    want = ("raise", type(e).__name__)
                # Module state the function changed (a registry, a cache), as it is now.
                globals_after = {g: encode_any(resolve(g)) for f in closure(full)
                                 for g in FUNCS[f].get("globals_written", [])}
            # The state after: arguments and result, through a fresh registry.
            Heap.current = Heap()
            after_args = [enc_arg(p, a) for p, a in zip(params, args, strict=False)]
            if want[0] == "ok":
                want = ("ok", encode(entry["ret"], result))
            after_heap = Heap.current.objs
        finally:
            World.current = None
        globs = [[g, state_enc[g] if g in state_enc else encode_any(got)]
                 for f in closure(full) for g in _globals_used(f)
                 if g in state_enc or (got := _resolve_or(g, _ABSENT)) is not _ABSENT]  # absent: none given
        if world.unmodelled:
            SET_ASIDE[full]["a generator object in the result (the harness cannot compare it yet)"] += 1
        assume(not world.unmodelled)
        reply = lean(full, before, world.answers, heap_for(before_heap, world.answer_objs), globs)
        assert "error" not in reply, reply
        got = ("ok", reply["ok"]) if "ok" in reply else ("raise", reply.get("raise"))
        for g, want_g in globals_after.items():
            # (objects the call made compared by first appearance, as the trace and heap are)
            # (and a set's items in no particular order, by the global's declared type)
            gty = FUNCS.get(g, {}).get("ret") or {}

            def unordered(j: Any, gty: dict = gty) -> Any:
                if gty.get("kind") == "set" and isinstance(j, dict) and set(j) == {"list"}:
                    return {"list": sorted(j["list"], key=_dumps)}
                return j
            assert unordered(renumber_new(reply.get("globals", {}).get(g), len(before_heap))) == \
                unordered(renumber_new(want_g, len(before_heap))), ("module state differs after the call", full, g)
        # Lean casts an `Any` to the type mypy expects at once; Python does not check, so a stand-in
        # answer of the wrong shape only fails on the Lean side. Such examples prove nothing.
        if reply.get("cast_failed"):
            SET_ASIDE[full][str(reply.get("cast_what") or reply.get("msg", "flagged"))[:120]] += 1
        assume(not reply.get("cast_failed"))
        if want[0] == "ok" and got[0] == "ok":
            # A result holding heap objects is compared below, through the canonical heap: the two
            # sides number their objects independently.
            if '"ref"' not in _dumps(entry["ret"]):
                # (a function object by which function it is: renumber_new, as in the trace)
                n0 = len(before_heap)
                # (and a heap object inside it, an exception's own object, by its class: compared
                # structure for structure below)
                assert unaddressed(renumber_new(normalise(entry["ret"], got[1]), n0)) == \
                    unaddressed(renumber_new(normalise(entry["ret"], want[1]), n0)), (full, args)
        else:
            # (a heap object in it, an exception made and returned, by its class here: each side
            # numbers objects by its own heap, and the objects themselves, the result's included,
            # are compared structure for structure below, `canonical`)
            assert unaddressed(got) == unaddressed(want), (full, args, reply)
        # Objects the call creates are numbered on each side by its own heap; in the trace they are
        # compared by first appearance (objects from before the call keep their shared numbers).
        n_before = len(before_heap)
        assert renumber_new(reply.get("trace", []), n_before) == renumber_new(world.calls, n_before), \
            ("outside calls differ", full, args, {k: reply.get(k) for k in ("raise", "msg") if k in reply})
        # (the result normalised by its declared type: a set's items in a fixed order)
        got_roots = before + ([normalise(entry["ret"], reply["ok"])] if "ok" in reply else [])
        want_roots = after_args + ([normalise(entry["ret"], want[1])] if want[0] == "ok" else [])
        if before_heap or after_heap or reply.get("heap"):
            got_c = canonical(normalise_value(got_roots), normalise_heap(reply.get("heap", [])))
            want_c = canonical(normalise_value(want_roots), normalise_heap(after_heap))
            assert got_c == want_c, ("objects differ after the call", full, first_difference(got_c, want_c))
        COMPARED[full] += 1

    if entry.get("kind") == "const":
        reply = lean(full, [])
        assert normalise(entry["ret"], reply.get("ok")) == normalise(entry["ret"], source_constants()[full])
        return
    try:
        check()
    except Unsatisfiable:
        # Every drawn example reached something the model flags as not modelled (a SystemExit's
        # `code`): nothing compared, so nothing claimed. Said so, not hidden.
        why = SET_ASIDE[full].most_common(1)
        pytest.skip(f"{full}: every drawn example reaches something not modelled"
                    + (f" (mostly: {why[0][0]})" if why else ""))
    if not COMPARED[full]:
        # (every example set aside, some without Hypothesis counting them: its data ran out)
        why = SET_ASIDE[full].most_common(1)
        pytest.skip(f"{full}: no drawn example could be compared" + (f" (mostly: {why[0][0]})" if why else ""))


# --------------------------------------------------------------------------- the data model
# Each builtin `Py.PyObject` instance (spec/PyExtracted/Object.lean) against CPython's own dunders.

_INT = st.integers(min_value=-10**20, max_value=10**20)
_FLOAT = st.floats(allow_nan=False, width=64)
DATA_MODEL_VALUES: dict[str, st.SearchStrategy] = {
    "str": TEXT, "int": _INT, "bool": st.booleans(), "float": _FLOAT,
    "list_int": st.lists(_INT, max_size=4), "list_str": st.lists(TEXT, max_size=4),
    "opt_str": st.none() | TEXT, "pair": st.tuples(_INT, TEXT),
    "list_opt_int": st.lists(st.none() | st.integers(-3, 3), max_size=4),
    "dict_str_int": st.dictionaries(st.sampled_from(["a", "b", "c"]), st.integers(-2, 2), max_size=3),
}
_ENC_TY = {"str": {"kind": "str"}, "int": {"kind": "int"}, "bool": {"kind": "bool"}, "float": {"kind": "float"},
           "list_int": {"kind": "list", "args": [{"kind": "int"}]},
           "list_str": {"kind": "list", "args": [{"kind": "str"}]},
           "opt_str": {"kind": "opt", "args": [{"kind": "str"}]},
           "pair": {"kind": "tuple", "args": [{"kind": "int"}, {"kind": "str"}]},
           "list_opt_int": {"kind": "list", "args": [{"kind": "opt", "args": [{"kind": "int"}]}]},
           "dict_str_int": {"kind": "dict", "args": [{"kind": "str"}, {"kind": "int"}]}}
_OPS = {"repr": (1, repr), "str": (1, str), "bool": (1, bool), "len": (1, len),
        "eq": (2, lambda a, b: a == b), "lt": (2, lambda a, b: a < b)}
_SKIP: set[tuple[str, str]] = set()


@pytest.mark.parametrize("op", sorted(_OPS))
@pytest.mark.parametrize("ty", sorted(DATA_MODEL_VALUES))
@settings(max_examples=60, deadline=None, suppress_health_check=list(HealthCheck))
@given(data=st.data())
def test_data_model_agrees_with_cpython(op: str, ty: str, lean: Lean, data: st.DataObject) -> None:
    if (op, ty) in _SKIP:
        return
    n, fn = _OPS[op]
    vals = [data.draw(DATA_MODEL_VALUES[ty]) for _ in range(n)]
    try:
        want: tuple = ("ok", fn(*vals))
    except Exception as exc:
        want = ("raise", type(exc).__name__)
    reply = lean(f"obj.{op}.{ty}", [encode(_ENC_TY[ty], v) for v in vals])
    got = ("ok", reply["ok"]) if "ok" in reply else ("raise", reply.get("raise"))
    assert got == want, (op, ty, vals, reply)


# Each generated `Py.PyObject` instance of a `src/` class against the class itself.
def _outside_inside(ty: dict | None, seen: frozenset[str] = frozenset()) -> bool:
    """The type holds an outside or heap object somewhere: its dunders answer through the oracle,
    which the functions using the class exercise (test_extracted_agrees_with_python)."""
    if not ty:
        return False
    k = ty.get("kind")
    if k in ("ext", "ref", "any"):
        return True
    if k == "user":
        name = ty["name"]
        if name in seen:
            return False
        return any(_outside_inside(ft, seen | {name}) for _, ft in MAN["types"].get(name, {}).get("fields", []))
    return any(_outside_inside(a, seen) for a in ty.get("args", []))


CLASS_INSTANCES = sorted(c for c in MAN.get("instances", [])
                         if not _outside_inside({"kind": "user", "name": c}))
_CLASS_OPS = {"repr": repr, "str": str, "bool": bool, "len": len, "eq": lambda a, b: a == b}


@pytest.mark.parametrize("op", sorted(_CLASS_OPS))
@pytest.mark.parametrize("cls", CLASS_INSTANCES)
@settings(max_examples=12, deadline=None, database=None, derandomize=True,
          suppress_health_check=list(HealthCheck),
          phases=[Phase.explicit, Phase.reuse, Phase.generate])  # no shrinking: records are big
@given(data=st.data())
def test_class_instance_agrees_with_cpython(op: str, cls: str, lean: Lean, data: st.DataObject) -> None:
    ty = {"kind": "user", "name": cls}
    module = MAN["types"][cls]["module"]
    n = 2 if op == "eq" else 1
    vals = [data.draw(strategy(ty, module)) for _ in range(n)]
    if n == 2 and data.draw(st.booleans()):
        vals[1] = vals[0]  # equal values too, not only (almost always) different ones
    try:
        want: tuple = ("ok", _CLASS_OPS[op](*vals))
    except Exception as exc:
        want = ("raise", type(exc).__name__)
    reply = lean(f"obj.{op}.{cls}", [encode(ty, v) for v in vals])
    got = ("ok", reply["ok"]) if "ok" in reply else ("raise", reply.get("raise"))
    assert got == want, (op, cls, vals, reply)
