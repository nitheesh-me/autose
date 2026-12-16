#!/usr/bin/env python3
"""How much of AutoSE's Python the Lean model mirrors, measured rather than asserted.

Run through `python scripts/trace.py --correspondence` (see the model-python-in-lean skill).
It reuses trace.py's parsing (claims, `lake exe trace` tags, `@mirrors` markers) and adds:

  Part 1  DR -> claims -> Lean theorems, one table per DR, with permalinks and flags
          (claims with no theorem, out-of-scope claims with no reason, theorems resting on
          axioms beyond propext / Quot.sound / Classical.choice, untagged `..._before`
          witnesses).
  Part 2  for every Python module with at least one `@[py_mirror]`, each function and class:
          its mirrors, the differential tests that check them, branch / line / exception-path
          coverage of the function under the differential tests alone (coverage.py, --branch,
          one dynamic context per test), and the class's state against the Lean structure
          that models it.

Writes spec/CORRESPONDENCE.md and spec/correspondence.json. Permalinks point at the commit
the report was made from (`git rev-parse HEAD`), so the files are not part of
`trace.py --check`: regenerate them when the model or the differential tests change.

State correspondence. A Lean structure models a Python class when one of these holds:

  * declared: a line `py_state <python.Class>[: py_attr=leanField, other=-(reason), ...]` in
    the docstring of the structure (or of a mirror `def`, whose parameters then count as
    fields). `attr=-(reason)` says the attribute is abstracted away on purpose, and why;
    several `py_state` lines for one class merge. A line `py_model_only field ...: reason`
    in a structure's docstring says those Lean fields have no Python counterpart on purpose;
  * inferred: the structure's name, or a backticked name in its docstring, is the class's
    name, or the structure sits in a module holding the class's mirrors and shares at least
    two field names with it; and at least one field name matches.

Field names match after lower-casing and removing underscores (`max_iterations` ~
`maxIterations`). A Python attribute also counts as modelled when it is a parameter of one of
the class's mirror definitions.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import defaultdict
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from types import ModuleType
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "spec"
SRC = ROOT / "src"
TESTS = ROOT / "tests" / "model"
REPO_URL = "https://github.com/nitheesh-me/autose"
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
JSON_PATH = SPEC / "correspondence.json"
MD_PATH = SPEC / "CORRESPONDENCE.md"


def load_trace() -> ModuleType:
    """scripts/trace.py as a module (its name clashes with the standard library's `trace`)."""
    spec = importlib.util.spec_from_file_location("autose_trace", ROOT / "scripts" / "trace.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules.setdefault("autose_trace", module)
    spec.loader.exec_module(module)
    return module


def norm(name: str) -> str:
    """`_max_iterations`, `maxIterations` and `max_iterations` all become `maxiterations`."""
    return name.replace("_", "").lower()


# --------------------------------------------------------------------------------------------
# Python: functions, exception paths and object state, from ast


@dataclass
class PyFunction:
    qualname: str  # relative to the module: `f`, `Class.method`
    lineno: int  # the `def` line
    body_start: int  # first line of the body (the docstring excluded)
    end: int
    cls: str | None
    raises: list[int] = field(default_factory=list)
    excepts: list[tuple[int, str]] = field(default_factory=list)  # (first body line, type)
    #: Each `try` with handlers: the line an exception is dispatched from (its first `except`
    #: line) and, in order, each handler's first body line and the names it catches.
    tries: list[tuple[int, list[tuple[int, list[str]]]]] = field(default_factory=list)
    self_reads: set[str] = field(default_factory=set)


@dataclass
class PyClass:
    qualname: str
    lineno: int
    end: int
    dataclass: bool
    fields: dict[str, int] = field(default_factory=dict)  # attribute -> line it is set on
    methods: set[str] = field(default_factory=set)


def _is_dataclass(node: ast.ClassDef) -> bool:
    for dec in node.decorator_list:
        target = dec.func if isinstance(dec, ast.Call) else dec
        name = target.attr if isinstance(target, ast.Attribute) else getattr(target, "id", "")
        if name == "dataclass":
            return True
    return any(getattr(b, "id", getattr(b, "attr", "")) in ("NamedTuple", "TypedDict")
               for b in node.bases)


def _body_start(node: ast.FunctionDef | ast.AsyncFunctionDef) -> int:
    body = node.body
    if (len(body) > 1 and isinstance(body[0], ast.Expr)
            and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str)):
        return body[1].lineno
    return body[0].lineno


def _scan_function(fn: PyFunction, node: ast.AST, self_name: str | None) -> None:
    for sub in ast.walk(node):
        if isinstance(sub, ast.Raise):
            fn.raises.append(sub.lineno)
        elif isinstance(sub, ast.ExceptHandler):
            kind = ast.unparse(sub.type) if sub.type is not None else "BaseException"
            fn.excepts.append((sub.body[0].lineno, kind))
        elif isinstance(sub, ast.Try) and sub.handlers:
            fn.tries.append((sub.handlers[0].lineno, [
                (h.body[0].lineno,
                 [ast.unparse(e) for e in h.type.elts] if isinstance(h.type, ast.Tuple)
                 else [ast.unparse(h.type) if h.type is not None else "BaseException"])
                for h in sub.handlers]))
        elif (self_name and isinstance(sub, ast.Attribute) and isinstance(sub.ctx, ast.Load)
              and isinstance(sub.value, ast.Name) and sub.value.id == self_name):
            fn.self_reads.add(sub.attr)
    fn.raises.sort()
    fn.excepts.sort()


def _is_protocol(node: ast.ClassDef) -> bool:
    """Whether *node* is a `typing.Protocol` class (it names `Protocol` among its bases)."""
    return any(ast.unparse(base).split(".")[-1].split("[")[0] == "Protocol"
               for base in node.bases)


def _declaration_only(node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    """Whether *node*'s body is only a docstring and `...` (or `pass`): nothing runs."""
    for stmt in node.body:
        if isinstance(stmt, ast.Pass):
            continue
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and (
                isinstance(stmt.value.value, str) or stmt.value.value is Ellipsis):
            continue
        return False
    return True


def parse_python(source: str) -> tuple[list[PyFunction], list[PyClass]]:
    """Top-level functions and (nested) class methods, and each class's instance state.

    A function nested in a function belongs to the outer one. State is a dataclass /
    NamedTuple field (a class-level annotation that is not a ClassVar) or any `self.x = ...`
    / `self.x: T = ...` / `self.x += ...` in one of the class's methods.
    """
    tree = ast.parse(source)
    functions: list[PyFunction] = []
    classes: list[PyClass] = []

    def visit(body: Iterable[ast.stmt], prefix: str, cls: PyClass | None,
              protocol: bool = False) -> None:
        for node in body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and protocol \
                    and _declaration_only(node):
                # A `Protocol`'s method with no body is a declaration: nothing runs, and its
                # implementations are counted where they are (discussion #215).
                cls.methods.add(node.name)  # type: ignore[union-attr]
                continue
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                self_name = None
                if cls is not None and node.args.args and not any(
                        getattr(d, "id", "") == "staticmethod" for d in node.decorator_list):
                    self_name = node.args.args[0].arg
                fn = PyFunction(prefix + node.name, node.lineno, _body_start(node),
                                node.end_lineno or node.lineno,
                                cls.qualname if cls else None)
                _scan_function(fn, node, self_name)
                functions.append(fn)
                if cls is not None:
                    cls.methods.add(node.name)
                    if self_name:
                        for sub in ast.walk(node):
                            targets: list[ast.expr] = []
                            if isinstance(sub, ast.Assign):
                                targets = list(sub.targets)
                            elif isinstance(sub, (ast.AnnAssign, ast.AugAssign)):
                                targets = [sub.target]
                            for t in targets:
                                for leaf in ast.walk(t):
                                    if (isinstance(leaf, ast.Attribute)
                                            and isinstance(leaf.value, ast.Name)
                                            and leaf.value.id == self_name):
                                        cls.fields.setdefault(leaf.attr, leaf.lineno)
            elif isinstance(node, ast.ClassDef):
                inner = PyClass(prefix + node.name, node.lineno,
                                node.end_lineno or node.lineno, _is_dataclass(node))
                for item in node.body:
                    if (isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name)
                            and "ClassVar" not in ast.unparse(item.annotation)):
                        inner.fields.setdefault(item.target.id, item.lineno)
                classes.append(inner)
                visit(node.body, inner.qualname + ".", inner, _is_protocol(node))
                for name in list(inner.fields):
                    if name in inner.methods:
                        del inner.fields[name]

    visit(tree.body, "", None)
    return functions, classes


# --------------------------------------------------------------------------------------------
# Lean: declaration lines, structures, binders, docstrings, `..._before` witnesses

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|opaque|class)\s+([^\s:({\[]+)")
STATE = re.compile(r"^\s*py_state\s+([\w.]+)\s*(?::\s*(.*))?$")
FIELD = re.compile(r"^\s+((?:[A-Za-z_][\w'?!]*\s+)*[A-Za-z_][\w'?!]*)\s*:(?![:=])")
BINDER = re.compile(r"[({\[]\s*([A-Za-z_][\w'\s]*?)\s*:(?!=)")


@dataclass
class LeanDecl:
    name: str  # as written after the keyword (may carry a namespace prefix)
    kind: str
    line: int
    doc: str
    fields: list[str] = field(default_factory=list)  # structures: fields; defs: parameters
    py_state: list[tuple[str, dict[str, str]]] = field(default_factory=list)
    #: python class -> attribute -> why it is abstracted (`attr=-(reason)`; "" if no reason)
    abstracted: dict[str, dict[str, str]] = field(default_factory=dict)
    #: Lean field -> why it has no Python counterpart (`py_model_only f g: reason`)
    model_only: dict[str, str] = field(default_factory=dict)


def _docstring_before(lines: list[str], index: int) -> str:
    """The `/-- ... -/` block that ends just above line *index* (attributes may intervene)."""
    j = index - 1
    while j >= 0 and lines[j].strip().startswith("@["):
        j -= 1
    if j < 0 or not lines[j].rstrip().endswith("-/"):
        return ""
    end = j
    while j >= 0 and "/--" not in lines[j]:
        j -= 1
    if j < 0:
        return ""
    return "\n".join(lines[j:end + 1])


PAIR = re.compile(r"([A-Za-z_]\w*)\s*=\s*(?:-\s*(?:\(([^()]*)\))?|([\w'.?!]+))")
MODEL_ONLY = re.compile(r"^\s*py_model_only\s+([\w'?!\s]+?)\s*:\s*(.*)$")


def _doc_lines(doc: str) -> list[str]:
    return [raw.replace("/--", "").replace("-/", "") for raw in doc.splitlines()]


def _py_state(doc: str) -> list[tuple[str, dict[str, str]]]:
    """`py_state` declarations, one entry per class (several lines for a class merge)."""
    merged: dict[str, dict[str, str]] = {}
    for raw in _doc_lines(doc):
        m = STATE.match(raw)
        if m:
            mapping = merged.setdefault(m.group(1), {})
            for attr, _reason, lean in PAIR.findall(m.group(2) or ""):
                mapping[attr] = lean or "-"
    return list(merged.items())


def _abstracted(doc: str) -> dict[str, dict[str, str]]:
    """python class -> abstracted attribute -> its stated reason ("" when none is given)."""
    out: dict[str, dict[str, str]] = {}
    for raw in _doc_lines(doc):
        m = STATE.match(raw)
        if m:
            for attr, reason, lean in PAIR.findall(m.group(2) or ""):
                if not lean:
                    out.setdefault(m.group(1), {})[attr] = " ".join(reason.split())
    return out


def _model_only(doc: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for raw in _doc_lines(doc):
        m = MODEL_ONLY.match(raw)
        if m:
            for name in m.group(1).split():
                out[name] = " ".join(m.group(2).split())
    return out


def parse_lean(text: str) -> list[LeanDecl]:
    lines = text.splitlines()
    decls: list[LeanDecl] = []
    i = 0
    while i < len(lines):
        m = DECL.match(lines[i])
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        doc = _docstring_before(lines, i)
        decl = LeanDecl(name, kind, i + 1, doc, py_state=_py_state(doc),
                        abstracted=_abstracted(doc), model_only=_model_only(doc))
        decls.append(decl)
        if kind in ("structure", "class"):
            j = i + 1
            in_comment = False
            while j < len(lines) and (not lines[j].strip() or lines[j].startswith((" ", "\t"))):
                line = lines[j]
                if in_comment:
                    in_comment = "-/" not in line
                elif "/-" in line and "-/" not in line:
                    in_comment = True
                elif not line.strip().startswith(("deriving", "--", "/-")) and "::" not in line:
                    fm = FIELD.match(line)
                    if fm and line[: len(line) - len(line.lstrip())] in ("  ", "\t"):
                        decl.fields.extend(fm.group(1).split())
                j += 1
            i = j
            continue
        if kind in ("def", "abbrev"):
            header = lines[i][m.end():]
            j = i + 1
            while ":=" not in header and " where" not in header and "|" not in header \
                    and j < len(lines) and j < i + 12:
                header += " " + lines[j]
                j += 1
            header = header.split(":=")[0]
            for b in BINDER.findall(header):
                decl.fields.extend(b.split())
        i += 1
    return decls


def before_witnesses(text: str) -> list[tuple[str, int]]:
    return [(d.name, d.line) for d in parse_lean(text)
            if d.kind in ("theorem", "lemma") and d.name.endswith("_before")]


@dataclass
class LeanIndex:
    """Every `.lean` file under spec/AutoSEModel, parsed once."""

    files: dict[str, list[LeanDecl]]  # relative path -> declarations

    @classmethod
    def load(cls, root: Path = SPEC / "AutoSEModel") -> LeanIndex:
        return cls({str(p.relative_to(ROOT)): parse_lean(p.read_text(encoding="utf-8"))
                    for p in sorted(root.rglob("*.lean"))})

    def locate(self, decl: str, module: str) -> tuple[str, int | None]:
        path = "spec/" + module.replace(".", "/") + ".lean"
        last = decl.rsplit(".", 1)[-1]
        for d in self.files.get(path, []):
            if d.name == last or d.name.endswith("." + last) or decl.endswith("." + d.name):
                return path, d.line
        return path, None

    def find(self, decl: str, module: str) -> LeanDecl | None:
        path, line = self.locate(decl, module)
        return next((d for d in self.files.get(path, []) if d.line == line), None)


# --------------------------------------------------------------------------------------------
# Differential tests and coverage.py


def mirror_tests(test_dir: Path = TESTS) -> dict[str, list[str]]:
    """python name -> differential tests (`file::function`) decorated `@mirrors(name)`."""
    found: dict[str, list[str]] = defaultdict(list)
    for path in sorted(test_dir.glob("test_differential*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            for dec in node.decorator_list:
                if (isinstance(dec, ast.Call) and getattr(dec.func, "id", "") == "mirrors"
                        and dec.args and isinstance(dec.args[0], ast.Constant)):
                    found[str(dec.args[0].value)].append(f"{path.name}::{node.name}")
    return found


def run_coverage(data_file: Path) -> None:
    """Run tests/model/test_differential*.py alone under coverage.py with branch coverage."""
    rc = data_file.with_suffix(".rc")
    rc.write_text(f"[run]\nbranch = True\nsource = src\ndynamic_context = test_function\n"
                  f"data_file = {data_file}\n", encoding="utf-8")
    tests = [str(p.relative_to(ROOT)) for p in sorted(TESTS.glob("test_differential*.py"))]
    # A fixed Hypothesis seed: the same code and tests take the same paths on every run, so
    # the strict gate does not pass or fail by the luck of the examples drawn.
    # `tests/model/conftest.py` records, in this file, the exceptions each `try` dispatched:
    # an `except (A, B)` arm counts as taken only once each of A and B was caught there.
    caught = caught_file(data_file)
    subprocess.run(  # noqa: S603 - our own interpreter, fixed arguments
        [sys.executable, "-m", "coverage", "run", f"--rcfile={rc}", "-m", "pytest", "-q",
         "-p", "no:cacheprovider", "--hypothesis-seed=0", *tests],
        cwd=ROOT, check=False, env={**os.environ, "AUTOSE_CAUGHT": str(caught)},
    )


def caught_file(data_file: Path) -> Path:
    """Where a coverage run's dispatched exceptions are kept, beside its data file."""
    return data_file.with_name(data_file.name + ".caught.json")


@dataclass
class FileCoverage:
    executed: set[int]
    missing: set[int]
    branches_hit: set[tuple[int, int]]
    branches_missed: set[tuple[int, int]]
    contexts: dict[int, set[str]]
    #: From the run's `caught.json`: for each line an exception was dispatched to a `try`'s
    #: handlers from, the class names (the whole MRO) of each exception seen there. `None`
    #: when the data has no such file (coverage recorded elsewhere).
    caught: dict[int, list[list[str]]] | None = None


def load_coverage(data_file: Path) -> dict[str, FileCoverage]:
    """Per source file (relative to the repo): lines and branch arcs hit and missed."""
    import coverage  # optional dependency: only the --correspondence mode needs it

    rc = data_file.with_suffix(".rc")
    if not rc.exists():
        rc.write_text(f"[run]\nbranch = True\nsource = src\ndata_file = {data_file}\n",
                      encoding="utf-8")
    cov = coverage.Coverage(data_file=str(data_file), config_file=str(rc))
    # Nothing inside a function may be left out: `# pragma: no cover` is measured like any
    # other line (the strict gate reports it as a dead-code candidate instead).
    cov.set_option("report:exclude_lines", [r"(?!x)x"])
    cov.load()
    data = cov.get_data()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "cov.json"
        cov.json_report(outfile=str(out))
        report = json.loads(out.read_text(encoding="utf-8"))
    result: dict[str, FileCoverage] = {}
    measured = {Path(f).resolve(): f for f in data.measured_files()}
    for name, info in report["files"].items():
        path = (ROOT / name).resolve()  # an absolute name stays absolute; links resolve
        contexts: dict[int, set[str]] = {}
        raw = measured.get(path)
        if raw is not None:
            contexts = {ln: {c for c in cs if c}
                        for ln, cs in data.contexts_by_lineno(raw).items()}
        rel = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else name
        found = FileCoverage(
            set(info["executed_lines"]), set(info["missing_lines"]),
            {(a[0], a[1]) for a in info.get("executed_branches", [])},
            {(a[0], a[1]) for a in info.get("missing_branches", [])},
            contexts)
        seen = result.get(rel)
        if seen is not None:
            # One file under two names (a linked checkout, or the data was recorded in
            # another worktree): what either name executed counts.
            found.executed |= seen.executed
            found.branches_hit |= seen.branches_hit
            found.missing = (found.missing | seen.missing) - found.executed
            found.branches_missed = (found.branches_missed | seen.branches_missed) \
                - found.branches_hit
            for ln, cs in seen.contexts.items():
                found.contexts.setdefault(ln, set()).update(cs)
        result[rel] = found
    _refuse_mismatched_data(result, data_file)
    caught = caught_file(data_file)
    if not caught.exists():
        print(f"correspondence: no {caught.name} beside the coverage data (Python without "
              "sys.monitoring, or data recorded elsewhere): an `except (A, B)` arm counts as "
              "taken once any of its types is caught", file=sys.stderr)
    if caught.exists():
        recorded = json.loads(caught.read_text(encoding="utf-8"))
        by_rel: dict[str, dict[int, list[list[str]]]] = {}
        for name, lines in recorded.items():
            path = Path(name).resolve()
            rel = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else name
            into = by_rel.setdefault(rel, {})
            for ln, seen in lines.items():
                into.setdefault(int(ln), []).extend(seen)
        for rel, found in result.items():
            found.caught = by_rel.get(rel, {})
    return result


class CoverageMismatch(RuntimeError):
    """The coverage data does not describe this checkout's `src/`."""


def _refuse_mismatched_data(result: dict[str, FileCoverage], data_file: Path) -> None:
    """Fail loudly when the data covers almost none of this checkout's `src/`.

    Data recorded in another worktree, or against another commit, otherwise drops out
    file by file and the report shows near-zero coverage as if it were true (a run at
    886abe4 published 3/3822 branches this way)."""
    ours = [rel for rel in result if rel.startswith("src/")]
    executed = sum(len(result[rel].executed) for rel in ours)
    if not ours or executed < 50:
        raise CoverageMismatch(
            f"{data_file}: the coverage data matches {len(ours)} files under src/ with "
            f"{executed} executed lines; it was probably recorded in another checkout or "
            "commit. Rerun `trace.py --correspondence` here to record fresh data.")


def _arc(a: tuple[int, int]) -> str:
    return f"L{a[0]}->" + (f"L{a[1]}" if a[1] > 0 else "exit")


def function_coverage(fn: PyFunction, cov: FileCoverage | None,
                      inner: list[tuple[int, int]]) -> dict[str, Any]:
    """Lines, branches and exception paths of *fn*; *inner* are ranges owned by other
    reported functions (methods of a class nested inside it) and are left out."""

    def own(line: int) -> bool:
        return fn.body_start <= line <= fn.end and not any(a <= line <= b for a, b in inner)

    if cov is None:
        return {"measured": False}
    executed = {ln for ln in cov.executed if own(ln)}
    missing = {ln for ln in cov.missing if own(ln)}
    hit = sorted(a for a in cov.branches_hit if own(a[0]))
    missed = sorted(a for a in cov.branches_missed if own(a[0]))
    tests = sorted({c for ln in executed for c in cov.contexts.get(ln, ())})
    caught = _caught_by_arm(fn, cov.caught) if cov.caught is not None else None

    def except_entry(ln: int, t: str) -> dict[str, Any]:
        entry: dict[str, Any] = {"line": ln, "type": t, "taken": ln in cov.executed}
        names = next((ns for _, arms in fn.tries for body, ns in arms if body == ln), [])
        if caught is not None and len(names) > 1:
            missing = [n for n in names if n not in caught.get(ln, set())]
            if missing:
                entry["taken"] = False
                entry["not_caught"] = missing
        return entry

    return {
        "measured": True,
        "lines": {"hit": len(executed), "total": len(executed) + len(missing)},
        "branches": {"hit": len(hit), "total": len(hit) + len(missed),
                     "missed": [_arc(a) for a in missed]},
        "raises": [{"line": ln, "taken": ln in cov.executed} for ln in fn.raises if own(ln)],
        "excepts": [except_entry(ln, t) for ln, t in fn.excepts if own(ln)],
        "exercised_by": len(tests),
    }


def _caught_by_arm(fn: PyFunction,
                   caught: dict[int, list[list[str]]]) -> dict[int, set[str]]:
    """For each handler (by its first body line), which of its named types caught something.

    An exception is dispatched from a `try`'s first `except` line and taken by the first
    handler one of whose names is a class in its MRO (compared by the name's last part, as
    `urllib.error.HTTPError` is `HTTPError`). The most specific name of that handler the
    exception matches is counted as caught."""
    found: dict[int, set[str]] = {}
    for dispatch, arms in fn.tries:
        for mro in caught.get(dispatch, []):
            classes = set(mro)
            for body, names in arms:
                hits = [n for n in names if n.rsplit(".", 1)[-1] in classes]
                if hits:
                    # Only the most specific name the exception matches counts: catching a
                    # `WorkspaceEscapeError` is no evidence for a `ValueError` beside it.
                    rank = {cls: i for i, cls in enumerate(mro)}
                    best = min(rank[n.rsplit(".", 1)[-1]] for n in hits)
                    found.setdefault(body, set()).update(
                        n for n in hits if rank[n.rsplit(".", 1)[-1]] == best)
                    break
    return found


# --------------------------------------------------------------------------------------------
# State: Python attributes against Lean structure fields


def match_structures(py: PyClass, module: str, mirror_files: set[str],
                     index: LeanIndex) -> list[dict[str, Any]]:
    """Lean structures (or mirror defs) that model *py*'s state, declared or inferred."""
    full = f"{module}.{py.qualname}"
    short = py.qualname.rsplit(".", 1)[-1]
    py_norm = {norm(f) for f in py.fields}
    out = []
    for path, decls in index.files.items():
        for d in decls:
            declared = next((m for c, m in d.py_state if c == full), None)
            if declared is not None:
                out.append({"lean": d.name, "file": path, "line": d.line, "how": "declared",
                        "kind": d.kind, "fields": d.fields, "mapping": declared,
                        "reasons": d.abstracted.get(full, {}),
                        "model_only": d.model_only})
                continue
            if d.kind not in ("structure", "class") or not d.fields:
                continue
            overlap = len(py_norm & {norm(f) for f in d.fields})
            lean_name, py_name = norm(d.name.rsplit(".", 1)[-1]), norm(short)
            named = lean_name in (py_name, "s" + py_name) \
                or re.search(rf"`{re.escape(short)}[`.(]", d.doc) is not None
            # A structure that declares the class it models (`py_state`) is not also guessed
            # to model another class from the field names they happen to share.
            nearby = path in mirror_files and overlap >= 2 and not d.py_state
            if overlap >= 1 and (named or nearby):
                out.append({"lean": d.name, "file": path, "line": d.line, "how": "inferred",
                            "kind": d.kind, "fields": d.fields, "mapping": {}, "reasons": {},
                            "model_only": d.model_only})
    return out


def class_state(py: PyClass, structures: list[dict[str, Any]],
                mirror_params: dict[str, str]) -> dict[str, Any]:
    """Which of *py*'s attributes the model keeps, which it abstracts, and Lean-only fields.

    *mirror_params* maps a normalised parameter name of one of the class's mirror defs to
    `decl.param`.
    """
    lean_fields: dict[str, str] = {}  # norm -> "Struct.field"
    explicit: dict[str, str] = {}
    reasons: dict[str, str] = {}
    model_only: set[str] = set()
    structure_keys: set[str] = set()  # a def's parameters are never "Lean-only"
    # The structure named like the class (`Journal`, `SJournal` for `Journal`) claims a shared
    # field name before any other structure the class was matched with.
    own = py.qualname.rsplit(".", 1)[-1]
    structures = sorted(structures, key=lambda s: s["lean"].rsplit(".", 1)[-1] not in (own, "S" + own))
    for s in structures:
        for f in s["fields"]:
            lean_fields.setdefault(norm(f), f"{s['lean']}.{f}")
            if s.get("kind", "structure") in ("structure", "class"):
                structure_keys.add(norm(f))
        explicit.update(s["mapping"])
        reasons.update(s.get("reasons", {}))
        model_only |= {norm(f) for f in s.get("model_only", {})}
    modelled, abstracted, used = [], [], set()
    for attr in sorted(py.fields):
        target = explicit.get(attr)
        if target == "-":
            entry = {"python": attr, "declared": True}
            if reasons.get(attr):
                entry["reason"] = reasons[attr]
            abstracted.append(entry)
            continue
        key = norm(target) if target else norm(attr)
        if key in lean_fields:
            modelled.append({"python": attr, "lean": lean_fields[key]})
            used.add(key)
        elif key in mirror_params:
            modelled.append({"python": attr, "lean": mirror_params[key]})
        else:
            abstracted.append({"python": attr, "declared": False})
    lean_only = sorted(v for k, v in lean_fields.items()
                       if k in structure_keys and k not in used and k not in model_only)
    return {"modelled": modelled, "abstracted": abstracted, "lean_only": lean_only}


# --------------------------------------------------------------------------------------------
# The report


def git_head() -> str:
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,  # noqa: S607
                          check=True, capture_output=True, text=True).stdout.strip()


#: What the report measures: a change here not yet committed means the commit it names is not the
#: code it measured (its permalinks may point at other lines).
MEASURED = ["src", "tests", "scripts", "spec/AutoSEModel", "spec/AutoSEModel.lean", "spec/PyExtracted",
            "spec/claims", "spec/scope", "docs/DecisionRecords"]
#: Files the report itself (and trace.py, pyextract) write: their own changes do not count.
WRITTEN = {"spec/CORRESPONDENCE.md", "spec/correspondence.json", "spec/COVERAGE.md", "spec/coverage.json",
           "spec/EXTRACTION-STATUS.md", "spec/PyExtracted/manifest.json"}


def uncommitted() -> list[str]:
    """The measured files that differ from the commit (git status), report outputs aside."""
    out = subprocess.run(["git", "status", "--porcelain", "--", *MEASURED], cwd=ROOT,  # noqa: S603, S607
                         check=True, capture_output=True, text=True).stdout
    return [ln[3:] for ln in out.splitlines() if ln[3:] not in WRITTEN]


def permalink(sha: str, path: str, line: int | None) -> str:
    return f"{REPO_URL}/blob/{sha}/{path}" + (f"#L{line}" if line else "")


def all_modules() -> dict[str, Path]:
    out = {}
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        out[module.removesuffix(".__init__")] = path
    return out


def part1(trace_report: dict, tags: list[dict], index: LeanIndex,
          tests: dict[str, list[str]]) -> dict[str, Any]:
    where = {t["decl"]: t["module"] for t in tags}
    axioms = {t["decl"]: t["axioms"] for t in tags}

    def link(decl: str) -> dict[str, Any]:
        path, line = index.locate(decl, where.get(decl, "AutoSEModel"))
        return {"decl": decl, "file": path, "line": line, "axioms": axioms.get(decl, [])}

    titles: dict[str, str] = {}
    claims_by_id: dict[str, dict] = {}
    for path in sorted((SPEC / "claims").glob("*.toml")):
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
        titles[doc["dr"]] = doc.get("title", "")
        for c in doc.get("claim", []):
            claims_by_id[c["id"]] = c
    drs: dict[str, dict[str, Any]] = {}
    for r in trace_report["claims"]:
        status = "unmodelled" if r["status"] == "modelled-unproven" else r["status"]
        row = {
            "id": r["id"], "kind": r["kind"], "quote": r["quote"],
            "scope": claims_by_id.get(r["id"], {}).get("scope", ""),
            "status": status, "reason": r.get("reason", ""),
            "theorems": [link(d) for d in r["proved_by"]]
            + [{**link(w["decl"]), "issue": w["issue"]} for w in r["refuted_by"]],
            "python": r["python"],
            "differential_tests": sorted({t for n in r["python"] for t in tests.get(n, [])}),
        }
        dr = drs.setdefault(r["dr"], {"dr": r["dr"], "title": titles.get(r["dr"], ""),
                                      "claims": []})
        dr["claims"].append(row)
    for dr in drs.values():
        counts = {k: sum(1 for c in dr["claims"] if c["status"] == k)
                  for k in ("proved", "refuted", "unmodelled", "out-of-scope")}
        in_scope = len(dr["claims"]) - counts["out-of-scope"]
        dr["counts"] = counts
        dr["settled_pct"] = (round(100 * (counts["proved"] + counts["refuted"]) / in_scope, 1)
                             if in_scope else None)
    rows = [c for dr in drs.values() for c in dr["claims"]]
    tagged = {(t["module"], t["decl"].rsplit(".", 1)[-1]) for t in tags}
    befores = []
    for lean_file, decls in index.files.items():
        module = lean_file.removeprefix("spec/").removesuffix(".lean").replace("/", ".")
        for d in decls:
            if d.kind in ("theorem", "lemma") and d.name.endswith("_before") and \
                    (module, d.name.rsplit(".", 1)[-1]) not in tagged:
                befores.append({"decl": d.name, "file": lean_file, "line": d.line})
    extra = sorted(
        ({**link(t["decl"]), "extra": sorted(set(t["axioms"]) - STANDARD_AXIOMS)}
         for t in tags if t["theorem"] and set(t["axioms"]) - STANDARD_AXIOMS),
        key=lambda e: e["decl"])
    unique_extra = list({e["decl"]: e for e in extra}.values())
    return {
        "drs": list(drs.values()),
        "flags": {
            "no_theorem": [c["id"] for c in rows if c["status"] == "unmodelled"],
            "out_of_scope_without_reason": [c["id"] for c in rows
                                            if c["status"] == "out-of-scope" and not c["reason"]],
            "nonstandard_axioms": unique_extra,
            "untagged_before_witnesses": sorted(befores, key=lambda b: (b["file"], b["line"])),
        },
        "totals": {k: sum(1 for c in rows if c["status"] == k)
                   for k in ("proved", "refuted", "unmodelled", "out-of-scope")},
    }


def part2(tags: list[dict], index: LeanIndex, tests: dict[str, list[str]],
          coverage_by_file: dict[str, FileCoverage] | None) -> dict[str, Any]:
    mirrors: dict[str, list[dict]] = defaultdict(list)
    for t in tags:
        if t["tag"]["kind"] == "mirror":
            mirrors[t["tag"]["python"]].append(t)
    modules = all_modules()
    mirrored_modules = sorted({m for name in mirrors for m in modules
                               if name.startswith(m + ".")
                               and not any(o != m and o.startswith(m + ".")
                                           and name.startswith(o + ".") for o in modules)})
    out_modules: list[dict[str, Any]] = []
    for module in mirrored_modules:
        path = modules[module]
        rel = str(path.relative_to(ROOT))
        source = path.read_text(encoding="utf-8")
        functions, classes = parse_python(source)
        cov = None if coverage_by_file is None else coverage_by_file.get(rel)
        cls_by_name = {c.qualname: c for c in classes}
        fn_rows: list[dict[str, Any]] = []
        for fn in functions:
            name = f"{module}.{fn.qualname}"
            inner = [(o.lineno, o.end) for o in functions
                     if o is not fn and fn.lineno < o.lineno <= fn.end]
            lean = [dict(zip(("decl", "file", "line"),
                             (t["decl"], *index.locate(t["decl"], t["module"])), strict=True))
                    for t in mirrors.get(name, [])]
            row: dict[str, Any] = {
                "python": name, "line": fn.lineno, "class": fn.cls,
                "mirrored_by": lean, "differential_tests": sorted(tests.get(name, [])),
            }
            if coverage_by_file is not None:
                row["coverage"] = function_coverage(fn, cov, inner)
            owner = cls_by_name.get(fn.cls) if fn.cls else None
            if owner is not None:
                reads = sorted(fn.self_reads & set(owner.fields))
                if reads:
                    row["state_reads"] = reads
            fn_rows.append(row)
        class_rows: list[dict[str, Any]] = []
        for c in classes:
            full = f"{module}.{c.qualname}"
            own_mirrors = [t for n, ts in mirrors.items()
                           if n == full or n.startswith(full + ".") for t in ts]
            if not own_mirrors or not c.fields:
                class_rows.append({"python": full, "line": c.lineno,
                                   "mirrored": bool(own_mirrors), "fields": sorted(c.fields)})
                continue
            mirror_files = {index.locate(t["decl"], t["module"])[0] for t in own_mirrors}
            structures = match_structures(c, module, mirror_files, index)
            params: dict[str, str] = {}
            for t in own_mirrors:
                d = index.find(t["decl"], t["module"])
                if d is not None and d.kind in ("def", "abbrev"):
                    for p in d.fields:
                        params.setdefault(norm(p), f"{t['decl']}({p})")
            state = class_state(c, structures, params)
            class_rows.append({
                "python": full, "line": c.lineno, "mirrored": True,
                "fields": sorted(c.fields),
                "lean_structures": [{k: s[k] for k in ("lean", "file", "line", "how")}
                                    for s in structures],
                **state,
            })
            # Per function: which of the state it reads the model keeps.
            kept = {m["python"] for m in state["modelled"]}
            for row in fn_rows:
                if row["class"] == c.qualname and "state_reads" in row:
                    row["state_modelled"] = [a for a in row["state_reads"] if a in kept]
                    row["state_abstracted"] = [a for a in row["state_reads"] if a not in kept]
        out_modules.append({"module": module, "file": rel,
                            "loc": len(source.splitlines()),
                            "functions": fn_rows, "classes": class_rows,
                            "totals": _module_totals(fn_rows, class_rows)})
    unmirrored: list[dict[str, Any]] = []
    for module, path in modules.items():
        if module in mirrored_modules:
            continue
        source = path.read_text(encoding="utf-8")
        functions, classes = parse_python(source)
        unmirrored.append({"module": module, "file": str(path.relative_to(ROOT)),
                           "loc": len(source.splitlines()), "functions": len(functions),
                           "classes": len(classes)})
    unmirrored.sort(key=lambda m: -m["loc"])
    return {"modules": out_modules, "unmirrored_modules": unmirrored,
            "totals": _module_totals([f for m in out_modules for f in m["functions"]],
                                     [c for m in out_modules for c in m["classes"]])}


def _module_totals(fns: list[dict], classes: list[dict]) -> dict[str, Any]:
    mirrored = [f for f in fns if f["mirrored_by"]]
    measured = [f["coverage"] for f in fns if f.get("coverage", {}).get("measured")]
    mirrored_cov = [f["coverage"] for f in mirrored if f.get("coverage", {}).get("measured")]
    state_classes = [c for c in classes if c["mirrored"] and "modelled" in c]

    def total(rows: list[dict], key: str) -> dict[str, int]:
        return {"hit": sum(r[key]["hit"] for r in rows),
                "total": sum(r[key]["total"] for r in rows)}

    raises = [r for c in measured for r in c["raises"]]
    excepts = [e for c in measured for e in c["excepts"]]
    return {
        "functions": len(fns),
        "functions_mirrored": len(mirrored),
        "mirrors_diff_tested": sum(1 for f in mirrored if f["differential_tests"]),
        "branches": total(measured, "branches") if measured else None,
        "branches_in_mirrored": total(mirrored_cov, "branches") if mirrored_cov else None,
        "lines": total(measured, "lines") if measured else None,
        "raises": {"taken": sum(r["taken"] for r in raises), "total": len(raises)},
        "excepts": {"taken": sum(e["taken"] for e in excepts), "total": len(excepts)},
        "classes_mirrored": sum(1 for c in classes if c["mirrored"]),
        "state_fields": sum(len(c["fields"]) for c in state_classes),
        "state_fields_modelled": sum(len(c["modelled"]) for c in state_classes),
        "lean_only_fields": sum(len(c["lean_only"]) for c in state_classes),
    }


def pct(hit: int, total: int) -> str:
    return f"{100 * hit / total:.1f}%" if total else "n/a"


def weakest(p2: dict, n: int = 5) -> list[dict[str, Any]]:
    """Modules ranked by branches the differential tests never take, scaled by how little of
    the module is mirrored: the places where the model says least about the code."""
    scored = []
    for m in p2["modules"]:
        t = m["totals"]
        b = t["branches"] or {"hit": 0, "total": 0}
        unmirrored = 1 - t["functions_mirrored"] / max(1, t["functions"])
        missed = b["total"] - b["hit"]
        score = missed * (0.5 + unmirrored) + 2 * (t["state_fields"] -
                                                    t["state_fields_modelled"])
        scored.append({"module": m["module"], "score": round(score, 1),
                       "functions": f"{t['functions_mirrored']}/{t['functions']}",
                       "branches": f"{b['hit']}/{b['total']}",
                       "state": f"{t['state_fields_modelled']}/{t['state_fields']}",
                       "missed_branches": missed})
    scored.sort(key=lambda s: -s["score"])
    return scored[:n]


def build(coverage_by_file: dict[str, FileCoverage] | None,
          tags: list[dict] | None = None,
          full_coverage: dict[str, FileCoverage] | None = None,
          only: list[str] | None = None) -> dict[str, Any]:
    trace = load_trace()
    if tags is None:
        tags = trace.lean_tags()
    trace_report, _ = trace.build(allow_unfiled=True, tags=tags)
    index = LeanIndex.load()
    tests = mirror_tests()
    sha = git_head()
    dirty = uncommitted()
    if dirty:
        print(f"correspondence: {len(dirty)} measured file(s) not committed (e.g. {dirty[0]}): the "
              f"report names {sha[:12]} but measures the working tree; commit first, then regenerate",
              file=sys.stderr)
    p1 = part1(trace_report, tags, index, tests)
    visible = [t for t in tags if not (t["tag"]["kind"] == "refutes"
                                       and t["tag"]["claim"].startswith("GHSA-"))]
    p2 = part2(visible, index, tests, coverage_by_file)
    scope = load_scope(functions_by_module={
        m: {f.qualname for f in parse_python(p.read_text(encoding="utf-8"))[0]}
        for m, p in all_modules().items()})
    gate = strict_gaps(visible, index, tests, coverage_by_file, scope, full_coverage, only)
    return {"commit": sha, "uncommitted": len(dirty), "part1": p1, "part2": p2, "weakest": weakest(p2),
            "strict": gate}


# --------------------------------------------------------------------------------------------
# The strict gate: `trace.py --correspondence --strict`
#
# Python -> Lean (completeness). Every function and method in src/ is exactly one of:
#   * out of scope: listed, as a whole function or a whole module, in spec/scope/functions.toml
#     with a kind (io-glue, ui-layout, third-party-adapter) and a reason;
#   * mirrored and exercised: it has an @[py_mirror], an @mirrors differential test, and the
#     differential tests execute every line, every branch arc, every `raise` and every
#     `except` arm of it. Nothing inside a function can be excluded: `# pragma: no cover` is
#     ignored, and reported as a dead-code candidate.
# State. Every attribute of a mirrored class maps to a Lean field (declared or inferred) or is
#   declared abstracted with a reason (`py_state C: attr=-(reason)`).
# Lean -> Python (soundness). Every @[py_mirror] names an existing Python name that is not out
#   of scope; a mirror of a constant or class has a differential test; every @mirrors marker
#   names a mirrored function; every field of a Lean structure that models a Python class maps
#   to an attribute or is declared `py_model_only` with a reason.
# Dead code. Branches no input can reach are candidates to delete, never to exclude: a short
#   static pass (constant conditions, `isinstance` / `is None` tests the annotations decide,
#   statements after a `return`/`raise`), `# pragma: no cover` lines, and, given a coverage
#   file of the whole test suite (`--full-coverage-data`), branches in in-scope functions
#   that no test reaches. Candidates are reported, never deleted, and do not fail the gate.

SCOPE_PATH = SPEC / "scope" / "functions.toml"
SCOPE_KINDS = {
    "io-glue": "pure I/O glue",
    "ui-layout": "UI layout",
    "third-party-adapter": "third-party adapter",
}
_SCOPE_KEYS = {"module": {"name", "kind", "reason"},
               "function": {"names", "kind", "reason"}}


@dataclass
class Scope:
    """spec/scope/functions.toml: whole modules and whole functions out of scope, with why."""

    modules: dict[str, dict[str, str]] = field(default_factory=dict)
    functions: dict[str, dict[str, str]] = field(default_factory=dict)
    problems: list[str] = field(default_factory=list)

    def entry(self, module: str, qualname: str | None = None) -> dict[str, str] | None:
        """The entry that puts *module* (or its function *qualname*) out of scope."""
        if module in self.modules:
            return self.modules[module]
        if qualname is None:
            return None
        return self.functions.get(f"{module}.{qualname}")

    def covers_name(self, python: str, modules: Iterable[str]) -> dict[str, str] | None:
        """The entry, if any, covering the dotted Python name *python*."""
        if python in self.functions:
            return self.functions[python]
        for m in modules:
            if (python == m or python.startswith(m + ".")) and m in self.modules:
                return self.modules[m]
        return None


def load_scope(path: Path = SCOPE_PATH,
               functions_by_module: dict[str, set[str]] | None = None) -> Scope:
    """Read and validate the scope file. *functions_by_module* (module -> qualnames) checks
    that each listed name is a whole function or a whole module that exists."""
    scope = Scope()
    if not path.exists():
        return scope
    rel = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
    try:
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as exc:
        scope.problems.append(f"{rel}: {exc}")
        return scope
    for key in set(doc) - set(_SCOPE_KEYS):
        scope.problems.append(f"{rel}: unknown table [[{key}]]: only whole modules "
                              "([[module]]) and whole functions ([[function]]) may be listed")
    for table, allowed in _SCOPE_KEYS.items():
        for n, entry in enumerate(doc.get(table, []), 1):
            where = f"{rel}: [[{table}]] #{n}"
            extra = set(entry) - allowed
            if extra:
                scope.problems.append(
                    f"{where}: keys {sorted(extra)} not allowed; a scope entry is a whole "
                    "function or module, never a line or branch range")
            kind, reason = entry.get("kind", ""), " ".join(str(entry.get("reason", "")).split())
            if kind not in SCOPE_KINDS:
                scope.problems.append(f"{where}: kind {kind!r} is not one of "
                                      f"{', '.join(sorted(SCOPE_KINDS))}")
            if len(reason) < 20:
                scope.problems.append(f"{where}: needs a reason stated plainly")
            info = {"kind": kind, "reason": reason}
            names = [entry.get("name", "")] if table == "module" else entry.get("names", [])
            if not names or not all(isinstance(x, str) and x for x in names):
                scope.problems.append(f"{where}: no name")
                continue
            for name in names:
                target = scope.modules if table == "module" else scope.functions
                if name in scope.modules or name in scope.functions:
                    scope.problems.append(f"{where}: {name} is listed twice")
                target[name] = info
                if functions_by_module is None:
                    continue
                if table == "module":
                    if name not in functions_by_module:
                        scope.problems.append(f"{where}: no module {name} in src/")
                    continue
                module = max((m for m in functions_by_module if name.startswith(m + ".")),
                             key=len, default=None)
                if module is None or \
                        name[len(module) + 1:] not in functions_by_module[module]:
                    scope.problems.append(f"{where}: {name} is not a function or method in "
                                          "src/ (a class is listed by its methods)")
                elif module in scope.modules:
                    scope.problems.append(f"{where}: {name} is already out of scope with "
                                          f"its module {module}")
    return scope


# -- the static dead-code pass ----------------------------------------------------------------

_PRAGMA = re.compile(r"#\s*pragma:\s*no\s*(?:cover|branch)")
_ANY = {"Any", "object", "None", "typing.Any"}


def _annotation_bases(node: ast.expr | None) -> set[str] | None:
    """The runtime classes an annotation admits (`dict[str, Any]` -> {dict}; `X | None` ->
    {X, None}); None when it cannot tell (a string, a TypeVar, a Protocol...)."""
    if node is None:
        return None
    if isinstance(node, ast.Constant) and node.value is None:
        return {"None"}
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        left, right = _annotation_bases(node.left), _annotation_bases(node.right)
        return None if left is None or right is None else left | right
    if isinstance(node, ast.Subscript):
        head = ast.unparse(node.value)
        if head in ("Optional", "typing.Optional"):
            inner = _annotation_bases(node.slice)
            return None if inner is None else inner | {"None"}
        if head in ("Union", "typing.Union") and isinstance(node.slice, ast.Tuple):
            union: set[str] = set()
            for e in node.slice.elts:
                part = _annotation_bases(e)
                if part is None:
                    return None
                union |= part
            return union
        return _annotation_bases(node.value)
    if isinstance(node, (ast.Name, ast.Attribute)):
        name = ast.unparse(node)
        builtins = {"str", "int", "float", "bool", "bytes", "list", "dict", "tuple", "set",
                    "frozenset"}
        return {name} if name in builtins else None
    return None


def _checked_types(node: ast.expr) -> set[str]:
    elts = node.elts if isinstance(node, ast.Tuple) else [node]
    return {ast.unparse(e) for e in elts}


def _own_nodes(fn: ast.AST) -> Iterable[ast.AST]:
    """Nodes of *fn*'s body, not descending into nested functions, classes or lambdas."""
    stack = list(ast.iter_child_nodes(fn))
    while stack:
        node = stack.pop()
        yield node
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef,
                                 ast.Lambda)):
            stack.extend(ast.iter_child_nodes(node))


def static_dead_code(source: str) -> list[dict[str, Any]]:
    """Candidate unreachable code found without running anything: `{"line", "why"}`."""
    tree = ast.parse(source)
    found: list[dict[str, Any]] = []
    for n, text in enumerate(source.splitlines(), 1):
        if _PRAGMA.search(text):
            found.append({"line": n, "why": "excluded from coverage by a pragma"})
    for fn in ast.walk(tree):
        if isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
            _static_function(fn, found)
    for node in ast.walk(tree):
        for body_name in ("body", "orelse", "finalbody"):
            body = getattr(node, body_name, None)
            if not isinstance(body, list):
                continue
            for i, stmt in enumerate(body[:-1]):
                if isinstance(stmt, (ast.Return, ast.Raise, ast.Continue, ast.Break)):
                    found.append({"line": body[i + 1].lineno,
                                  "why": f"follows a `{type(stmt).__name__.lower()}` in the "
                                         "same block"})
                    break
    found.sort(key=lambda f: (f["line"], f["why"]))
    return found


def _static_function(fn: ast.FunctionDef | ast.AsyncFunctionDef,
                     found: list[dict[str, Any]]) -> None:
    args = fn.args
    params = args.posonlyargs + args.args + args.kwonlyargs
    defaults: dict[str, ast.expr] = {}
    for a, default in zip(reversed(args.posonlyargs + args.args), reversed(args.defaults),
                          strict=False):
        defaults[a.arg] = default
    for a, kw_default in zip(args.kwonlyargs, args.kw_defaults, strict=True):
        if kw_default is not None:
            defaults[a.arg] = kw_default
    stored = {n.id for n in _own_nodes(fn) if isinstance(n, ast.Name)
              and isinstance(n.ctx, (ast.Store, ast.Del))}
    bases: dict[str, set[str]] = {}
    for a in params:
        b = _annotation_bases(a.annotation)
        if b is not None and a.arg not in stored and not b & _ANY - {"None"}:
            d = defaults.get(a.arg)
            if isinstance(d, ast.Constant) and d.value is None:
                b = b | {"None"}
            bases[a.arg] = b
    for node in _own_nodes(fn):
        test = getattr(node, "test", None) if isinstance(
            node, (ast.If, ast.While, ast.IfExp, ast.Assert)) else None
        if test is None:
            continue
        inner = test.operand if isinstance(test, ast.UnaryOp) and isinstance(
            test.op, ast.Not) else test
        if isinstance(inner, ast.Constant) and not (
                isinstance(node, ast.While) and inner.value is True):
            found.append({"line": getattr(node, "lineno", 0),
                          "why": f"constant condition `{ast.unparse(test)}`"})
            continue
        for cond in ast.walk(test):
            if (isinstance(cond, ast.Call) and isinstance(cond.func, ast.Name)
                    and cond.func.id == "isinstance" and len(cond.args) == 2
                    and isinstance(cond.args[0], ast.Name) and cond.args[0].id in bases):
                have = bases[cond.args[0].id]
                if have <= _checked_types(cond.args[1]):
                    found.append({"line": cond.lineno,
                                  "why": f"`{ast.unparse(cond)}` cannot fail: "
                                         f"{cond.args[0].id} is annotated "
                                         f"{' | '.join(sorted(have))}"})
            elif (isinstance(cond, ast.Compare) and isinstance(cond.left, ast.Name)
                  and cond.left.id in bases and "None" not in bases[cond.left.id]
                  and len(cond.ops) == 1 and isinstance(cond.ops[0], (ast.Is, ast.IsNot))
                  and isinstance(cond.comparators[0], ast.Constant)
                  and cond.comparators[0].value is None):
                found.append({"line": cond.lineno,
                              "why": f"`{ast.unparse(cond)}` is decided: {cond.left.id} is "
                                     f"annotated {' | '.join(sorted(bases[cond.left.id]))}"})


# -- the gate ----------------------------------------------------------------------------------


def module_constants(source: str) -> set[str]:
    """Names a module assigns at top level (a mirror may name a constant)."""
    out: set[str] = set()
    for node in ast.parse(source).body:
        targets = node.targets if isinstance(node, ast.Assign) else \
            [node.target] if isinstance(node, ast.AnnAssign) else []
        out |= {t.id for t in targets if isinstance(t, ast.Name)}
    return out


def _owner(functions: list[PyFunction], line: int) -> PyFunction | None:
    """The innermost reported function whose `def` .. end range holds *line*."""
    best = None
    for f in functions:
        if f.lineno <= line <= f.end and (best is None or f.lineno >= best.lineno):
            best = f
    return best


EXTRACTION_MANIFEST = ROOT / "spec" / "PyExtracted" / "manifest.json"


def extracted_functions(path: Path = EXTRACTION_MANIFEST) -> set[str]:
    """Functions and methods scripts/pyextract translated (``ok``); each one has a differential
    test in tests/model/test_extracted.py. Empty when there is no extraction yet."""
    if not path.exists():
        return set()
    fns = json.loads(path.read_text(encoding="utf-8"))["functions"]
    return {name for name, f in fns.items()
            if f.get("ok") and f.get("kind") not in ("const", "global", "outside-global")}


def _path_gaps(cov: dict[str, Any], missed_lines: list[int]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    if cov["branches"]["missed"]:
        out["branches"] = cov["branches"]["missed"]
    raises = [r["line"] for r in cov["raises"] if not r["taken"]]
    excepts = [f"{e['type']} L{e['line']}"
               + (f" (never caught: {', '.join(e['not_caught'])})" if e.get("not_caught") else "")
               for e in cov["excepts"] if not e["taken"]]
    if raises:
        out["raises"] = raises
    if excepts:
        out["excepts"] = excepts
    if missed_lines:
        out["lines"] = missed_lines
    return out


def strict_gaps(tags: list[dict], index: LeanIndex, tests: dict[str, list[str]],
                coverage_by_file: dict[str, FileCoverage] | None, scope: Scope,
                full_coverage: dict[str, FileCoverage] | None = None,
                only: list[str] | None = None,
                modules: dict[str, Path] | None = None) -> dict[str, Any]:
    """Every gap between src/ and the Lean model under the strict contract (see above).

    *only* limits the gate to the modules it names: `pkg` is that module alone, `pkg.*` the
    package and every module under it.
    *modules* (dotted name -> file) defaults to every module under src/.
    """
    if modules is None:
        modules = all_modules()
    sources = {m: p.read_text(encoding="utf-8") for m, p in modules.items()}
    parsed = {m: parse_python(text) for m, text in sources.items()}
    function_names = {m: {f.qualname for f in fs} for m, (fs, _) in parsed.items()}
    names = {f"{m}.{q}" for m, qs in function_names.items() for q in qs}
    for m, text in sources.items():
        names.add(m)
        names |= {f"{m}.{c.qualname}" for c in parsed[m][1]}
        names |= {f"{m}.{n}" for n in module_constants(text)}
    mirrors: dict[str, list[dict]] = defaultdict(list)
    for t in tags:
        if t["tag"]["kind"] == "mirror":
            mirrors[t["tag"]["python"]].append(t)

    def selected(module: str) -> bool:
        # `--module pkg` is that module alone (a package is its `__init__`), as the plan's
        # batches name them; `--module pkg.*` is the package and every module below it.
        return not only or any(
            module == o.removesuffix(".*")
            or (o.endswith(".*") and module.startswith(o.removesuffix("*"))) for o in only)

    def module_of(python: str) -> str | None:
        return max((m for m in modules if python == m or python.startswith(m + ".")),
                   key=len, default=None)

    gaps: dict[str, dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    status_counts: dict[str, int] = defaultdict(int)
    extracted = extracted_functions()
    by_extraction: list[str] = []
    out_of_scope: list[dict[str, Any]] = []
    dead: list[dict[str, Any]] = []
    # Lean structures met while checking state, gathered across the classes they model
    # (one can model several), then checked once for Lean-only fields.
    structs: dict[tuple[str, int, str], dict[str, Any]] = {}

    def gap(direction: str, kind: str, module: str, where: str, **detail: Any) -> None:
        gaps[module][where].append({"direction": direction, "kind": kind, **detail})

    for problem in scope.problems:
        gap("python->lean", "scope-file", "spec/scope", "functions.toml", detail=problem)

    for module, path in modules.items():
        if not selected(module):
            continue
        rel = str(path.relative_to(ROOT))
        source = sources[module]
        functions, classes = parsed[module]
        cov = None if coverage_by_file is None else coverage_by_file.get(rel)
        full = None if full_coverage is None else full_coverage.get(rel)
        in_scope_fns: set[str] = set()
        for fn in functions:
            name = f"{module}.{fn.qualname}"
            where = f"{fn.qualname} L{fn.lineno}"
            entry = scope.entry(module, fn.qualname)
            mirrored, tested = bool(mirrors.get(name)), bool(tests.get(name))
            if entry is not None:
                if mirrored or tested:
                    gap("python->lean", "out-of-scope-but-mirrored", module, where,
                        detail="listed out of scope, yet it has a mirror or a differential "
                               "test: remove one or the other")
                status_counts["out-of-scope"] += 1
                out_of_scope.append({"python": name, **entry})
                continue
            in_scope_fns.add(fn.qualname)
            if name in extracted:
                # Translated mechanically (scripts/pyextract): every path of the Python has its
                # Lean counterpart by construction, and test_extracted checks it against CPython.
                status_counts["complete"] += 1
                by_extraction.append(name)
                continue
            if not mirrored:
                status_counts["unmirrored"] += 1
                gap("python->lean", "unmirrored", module, where,
                    detail="no @[py_mirror], and not listed out of scope")
                continue
            if not tested:
                status_counts["untested"] += 1
                gap("python->lean", "untested", module, where,
                    detail="mirrored, but no @mirrors differential test")
                continue
            if coverage_by_file is None:
                status_counts["unmeasured"] += 1
                continue
            inner = [(o.lineno, o.end) for o in functions
                     if o is not fn and fn.lineno < o.lineno <= fn.end]
            fc = function_coverage(fn, cov, inner)
            if not fc.get("measured"):
                status_counts["paths"] += 1
                gap("python->lean", "paths", module, where, detail="never imported by the "
                    "differential tests")
                continue
            own_missing = sorted(ln for ln in (cov.missing if cov else set())
                                 if fn.body_start <= ln <= fn.end
                                 and not any(a <= ln <= b for a, b in inner))
            paths = _path_gaps(fc, own_missing)
            if paths:
                status_counts["paths"] += 1
                gap("python->lean", "paths", module, where, **paths)
            else:
                status_counts["complete"] += 1
        # Dead-code candidates in in-scope functions.
        for cand in static_dead_code(source):
            owner = _owner(functions, cand["line"])
            if owner is not None and owner.qualname in in_scope_fns:
                dead.append({"module": module, "function": owner.qualname,
                             "line": cand["line"], "why": cand["why"], "source": "static"})
        if full is not None:
            for fn in functions:
                if fn.qualname not in in_scope_fns:
                    continue
                inner = [(o.lineno, o.end) for o in functions
                         if o is not fn and fn.lineno < o.lineno <= fn.end]
                fc = function_coverage(fn, full, inner)
                for arc in fc.get("branches", {}).get("missed", []):
                    dead.append({"module": module, "function": fn.qualname,
                                 "line": int(arc.split("->")[0][1:]), "arc": arc,
                                 "why": "no test in the whole suite takes this branch",
                                 "source": "coverage"})
        # State of each mirrored class.
        for c in classes:
            full_name = f"{module}.{c.qualname}"
            own = [t for n, ts in mirrors.items()
                   if n == full_name or n.startswith(full_name + ".") for t in ts]
            declared = any(cls == full_name for decls in index.files.values()
                           for d in decls for cls, _ in d.py_state)
            if not (own or declared) or not c.fields:
                continue
            if scope.entry(module) is not None:
                continue
            mirror_files = {index.locate(t["decl"], t["module"])[0] for t in own}
            structures = match_structures(c, module, mirror_files, index)
            params: dict[str, str] = {}
            for t in own:
                d = index.find(t["decl"], t["module"])
                if d is not None and d.kind in ("def", "abbrev"):
                    for p in d.fields:
                        params.setdefault(norm(p), f"{t['decl']}({p})")
            state = class_state(c, structures, params)
            where = f"{c.qualname} L{c.lineno} (class)"
            for a in state["abstracted"]:
                if not a["declared"]:
                    gap("state", "unmapped-field", module, where, field=a["python"],
                        detail="maps to no Lean field and is not declared abstracted")
                elif not a.get("reason"):
                    gap("state", "abstracted-without-reason", module, where,
                        field=a["python"], detail="declared `attr=-` with no `(reason)`")
            for s in structures:
                if s.get("kind") not in ("structure", "class"):
                    continue
                key = (s["file"], s["line"], s["lean"])
                rec = structs.setdefault(key, {"fields": set(s["fields"]), "used": set(),
                                                "model_only": dict(s.get("model_only", {})),
                                                "classes": set()})
                rec["classes"].add(full_name)
                # A field counts as used when it models an attribute of the class, whichever
                # of the matched structures the attribute was mapped to first (`Judged` and
                # `Verdict` both model `Verdict.passed`).
                modelled_keys = {norm(m["lean"].rsplit(".", 1)[-1]) for m in state["modelled"]}
                modelled_keys |= {norm(m["python"]) for m in state["modelled"]}
                rec["used"] |= {f for f in s["fields"] if norm(f) in modelled_keys}

    # Lean -> Python.
    for (lean_file, lean_line, lean), rec in sorted(structs.items()):
        for f in sorted(rec["fields"] - rec["used"]):
            reason = rec["model_only"].get(f)
            if reason is None:
                gap("lean->python", "lean-only-field", lean_file, f"{lean} L{lean_line}", field=f,
                    detail=f"maps to no attribute of {', '.join(sorted(rec['classes']))} "
                           "and is not declared py_model_only")
            elif not reason:
                gap("lean->python", "model-only-without-reason", lean_file, f"{lean} L{lean_line}",
                    field=f, detail="py_model_only with no reason")
        for f in sorted(set(rec["model_only"]) - rec["fields"]):
            gap("lean->python", "model-only-names-no-field", lean_file, f"{lean} L{lean_line}",
                field=f, detail="py_model_only names a field the structure does not have")
    for python, ts in sorted(mirrors.items()):
        target_module = module_of(python)
        if target_module is None or not selected(target_module):
            if target_module is None and not only:
                for t in ts:
                    lean_path, decl_line = index.locate(t["decl"], t["module"])
                    gap("lean->python", "orphan-mirror", lean_path, f"{t['decl']} L{decl_line}",
                        python=python, detail="names no Python module")
            continue
        for t in ts:
            lean_path, decl_line = index.locate(t["decl"], t["module"])
            where = f"{t['decl']} L{decl_line}"
            if python not in names:
                gap("lean->python", "orphan-mirror", lean_path, where, python=python,
                    detail="names no function, class or constant in src/")
            elif scope.covers_name(python, [target_module]) is not None:
                gap("lean->python", "mirror-of-out-of-scope", lean_path, where, python=python,
                    detail="its Python target is listed out of scope")
            elif python[len(target_module) + 1:] not in function_names.get(target_module, set()) \
                    and not tests.get(python):
                gap("lean->python", "untested-mirror", lean_path, where, python=python,
                    detail="mirrors a constant or class with no @mirrors differential test")
    for python, markers in sorted(tests.items()):
        target_module = module_of(python)
        if target_module is not None and not selected(target_module):
            continue
        if python not in mirrors:
            for marker in markers:
                gap("lean->python", "orphan-test-marker", "tests/model", marker, python=python,
                    detail="@mirrors names a Python name no @[py_mirror] mirrors")

    flat = [g for m in gaps.values() for w in m.values() for g in w]
    totals: dict[str, dict[str, int]] = {}
    for g in flat:
        counts = totals.setdefault(g["direction"], {})
        counts[g["kind"]] = counts.get(g["kind"], 0) + 1
    by_kind: dict[str, int] = defaultdict(int)
    for x in out_of_scope:
        by_kind[x["kind"]] += 1
    return {
        "ok": not flat,
        "modules": only or [],
        "functions": dict(status_counts),
        "complete_by_extraction": len(by_extraction),
        "totals": {d: {"total": sum(k.values()), **k} for d, k in sorted(totals.items())},
        "out_of_scope": {"total": len(out_of_scope), "by_kind": dict(by_kind),
                         "modules": sorted(scope.modules)},
        "gaps": {m: dict(sorted(ws.items())) for m, ws in sorted(gaps.items())},
        "dead_code": sorted(dead, key=lambda d: (d["module"], d["line"])),
    }


def render_gaps(result: dict[str, Any], limit: int = 0) -> str:
    """The gate's failure output: per module, per function, every gap on one line."""
    lines: list[str] = []
    t, fns = result["totals"], result["functions"]
    head = "strict: OK" if result["ok"] else "strict: FAIL"
    lines.append(f"{head}: functions " + ", ".join(f"{k} {v}" for k, v in sorted(fns.items()))
                 + f"; out of scope {result['out_of_scope']['total']}")
    for direction in ("python->lean", "state", "lean->python"):
        k = t.get(direction, {"total": 0})
        lines.append(f"  {direction}: {k['total']} gaps"
                     + ("" if k["total"] == 0 else " (" + ", ".join(
                         f"{kind} {n}" for kind, n in sorted(k.items()) if kind != "total")
                        + ")"))
    lines.append(f"  dead-code candidates: {len(result['dead_code'])} (not a failure)")
    shown = 0
    for module, wheres in result["gaps"].items():
        lines.append(module)
        for where, gs in wheres.items():
            for g in gs:
                bits = [g["kind"]]
                for key in ("field", "python"):
                    if key in g:
                        bits.append(f"{key} {g[key]}")
                for key in ("branches", "raises", "excepts", "lines"):
                    if key in g:
                        vals = g[key]
                        txt = ", ".join(f"L{v}" if isinstance(v, int) else str(v)
                                        for v in vals)
                        bits.append(f"{key}: {txt}")
                if "detail" in g and len(bits) == 1 + sum(k in g for k in ("field", "python")):
                    bits.append(g["detail"])
                lines.append(f"  {where}: " + "; ".join(bits))
                shown += 1
                if limit and shown >= limit:
                    lines.append(f"  ... (first {limit} gaps; the rest are in "
                                 f"{JSON_PATH.relative_to(ROOT)})")
                    return "\n".join(lines) + "\n"
    if result["dead_code"]:
        lines.append("dead-code candidates")
        for d in result["dead_code"]:
            lines.append(f"  {d['module']}.{d['function']} L{d['line']}: {d['why']}"
                         + (f" ({d['arc']})" if "arc" in d else ""))
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------------------------------------
# Markdown


def cell(text: str, limit: int = 0) -> str:
    text = " ".join(str(text).split()).replace("|", "\\|")
    return text[: limit - 1] + "…" if limit and len(text) > limit else text


class Links:
    """Reference-style permalinks (`[text][n]`), each URL defined once at the end of the
    document: the same theorem or mirror is linked from many rows."""

    def __init__(self, sha: str) -> None:
        self.sha = sha
        self.refs: dict[str, int] = {}

    def __call__(self, text: str, path: str, line: int | None = None) -> str:
        url = permalink(self.sha, path, line)
        n = self.refs.setdefault(url, len(self.refs) + 1)
        return f"[{text}][{n}]"

    def decl(self, d: dict) -> str:
        return self(f"`{d['decl'].rsplit('.', 1)[-1]}`", d["file"], d["line"])

    def definitions(self) -> list[str]:
        return [f"[{n}]: {url}" for url, n in self.refs.items()]


def theorem_links(theorems: list[dict], links: Links) -> str:
    out = []
    for t in theorems:
        label = links.decl(t)
        if "issue" in t:
            label += f" (refutes, #{t['issue']})" if isinstance(t["issue"], int) \
                else " (refutes)"
        out.append(label)
    return "<br>".join(out) or "—"


def render(report: dict) -> str:
    p1, p2, sha = report["part1"], report["part2"], report["commit"]
    links = Links(sha)
    t, f = p2["totals"], p1["flags"]
    b = t["branches"] or {"hit": 0, "total": 0}
    bm = t["branches_in_mirrored"] or {"hit": 0, "total": 0}
    ln = t["lines"] or {"hit": 0, "total": 0}
    in_scope = sum(p1["totals"].values()) - p1["totals"]["out-of-scope"]
    settled = p1["totals"]["proved"] + p1["totals"]["refuted"]
    L = [
        "# Python and Lean correspondence of AutoSE",
        "",
        f"Generated by `python scripts/trace.py --correspondence` at commit "
        f"[`{sha[:12]}`]({REPO_URL}/commit/{sha})"
        + (f" **with {report['uncommitted']} measured file(s) not yet committed** (the figures are "
           f"the working tree's; permalinks may point at other lines)" if report.get("uncommitted") else "")
        + ". Do not edit by hand. "
        "Coverage figures count the differential tests (`tests/model/test_differential*.py`) "
        "alone. [COVERAGE.md](COVERAGE.md) has the short list of proved and refuted claims; "
        "this file has the per-DR detail and the measured correspondence. Functions here "
        "are every `def` and method in a mirrored module, private and dunder ones included, "
        "so the totals are larger than COVERAGE.md's.",
        "",
        "## Executive summary",
        "",
        "| Measure | Value |",
        "|---|---|",
        f"| Claims | {sum(p1['totals'].values())}: proved {p1['totals']['proved']}, refuted "
        f"{p1['totals']['refuted']}, unmodelled {p1['totals']['unmodelled']}, out of scope "
        f"{p1['totals']['out-of-scope']}; {pct(settled, in_scope)} of in-scope settled |",
        f"| Functions mirrored | {t['functions_mirrored']} of {t['functions']} "
        f"({pct(t['functions_mirrored'], t['functions'])}) in {len(p2['modules'])} mirrored "
        "modules |",
        f"| Mirrored functions with a differential test | {t['mirrors_diff_tested']} of "
        f"{t['functions_mirrored']} ({pct(t['mirrors_diff_tested'], t['functions_mirrored'])}) |",
        f"| Branch coverage under differential tests | {b['hit']}/{b['total']} "
        f"({pct(b['hit'], b['total'])}) in mirrored modules; {bm['hit']}/{bm['total']} "
        f"({pct(bm['hit'], bm['total'])}) in mirrored functions |",
        f"| Line coverage under differential tests | {ln['hit']}/{ln['total']} "
        f"({pct(ln['hit'], ln['total'])}) |",
        f"| Exception paths taken | `raise` {t['raises']['taken']}/{t['raises']['total']}, "
        f"`except` {t['excepts']['taken']}/{t['excepts']['total']} |",
        f"| State fields modelled | {t['state_fields_modelled']} of {t['state_fields']} "
        f"({pct(t['state_fields_modelled'], t['state_fields'])}) across "
        f"{t['classes_mirrored']} mirrored classes; {t['lean_only_fields']} Lean fields have "
        "no Python counterpart |",
        f"| Modules with no mirror | {len(p2['unmirrored_modules'])} "
        f"({sum(m['loc'] for m in p2['unmirrored_modules'])} lines) |",
        f"| Flags | {len(f['no_theorem'])} in-scope claims without a theorem; "
        f"{len(f['out_of_scope_without_reason'])} out-of-scope claims without a reason; "
        f"{len(f['nonstandard_axioms'])} theorems on non-standard axioms; "
        f"{len(f['untagged_before_witnesses'])} untagged `_before` witnesses |",
        *strict_summary(report.get("strict")),
        "",
        "### Five weakest spots",
        "",
        "Ranked by branches the differential tests never take (weighted up where few functions "
        "are mirrored) plus unmodelled state fields.",
        "",
        "| Module | Functions mirrored | Branches hit | State fields modelled |",
        "|---|---|---|---|",
    ]
    L += [f"| [`{w['module']}`](#{anchor(w['module'])}) | {w['functions']} | {w['branches']} | "
          f"{w['state']} |" for w in report["weakest"]]
    L += ["", "## Part 1: Decision Records, claims and Lean", "",
          "| DR | Title | Claims | Proved | Refuted | Unmodelled | Out of scope | Settled |",
          "|---|---|---|---|---|---|---|---|"]
    for dr in p1["drs"]:
        c = dr["counts"]
        sp = "n/a" if dr["settled_pct"] is None else f"{dr['settled_pct']}%"
        L.append(f"| [{dr['dr']}](#{anchor(dr['dr'])}) | {cell(dr['title'], 60)} | "
                 f"{len(dr['claims'])} | {c['proved']} | {c['refuted']} | {c['unmodelled']} | "
                 f"{c['out-of-scope']} | {sp} |")
    L += ["", "### Flags", "", "**In-scope claims with no theorem:** "
          + (", ".join(f["no_theorem"]) or "none") + ".", "",
          "**Out-of-scope claims with no reason:** "
          + (", ".join(f["out_of_scope_without_reason"]) or "none") + ".", "",
          "**Theorems whose axioms go beyond `propext`, `Quot.sound`, `Classical.choice`:** "
          + ("none." if not f["nonstandard_axioms"] else "")]
    for e in f["nonstandard_axioms"]:
        L.append("- " + links(f"`{e['decl']}`", e["file"], e["line"]) + ": " + ", ".join(f"`{a}`" for a in e["extra"]))
    L += ["", "**Untagged `…_before` witnesses** (history: the code before a fix, not "
          f"coverage): {len(f['untagged_before_witnesses'])}.", "",
          "<details><summary>List</summary>", ""]
    L += ["- " + links(f"`{w['decl']}`", w["file"], w["line"])
          for w in f["untagged_before_witnesses"]]
    L += ["", "</details>", ""]
    for dr in p1["drs"]:
        c = dr["counts"]
        sp = "n/a" if dr["settled_pct"] is None else f"{dr['settled_pct']}%"
        L += [f"### {dr['dr']}", "",
              f"**{cell(dr['title'])}**: {len(dr['claims'])} claims; proved {c['proved']}, "
              f"refuted {c['refuted']}, unmodelled {c['unmodelled']}, out of scope "
              f"{c['out-of-scope']}; settled {sp}.", "",
              "| Claim ID | Kind | Quote (short) | Scope | Status | Lean theorem(s) | "
              "Python functions named | Differential test(s) |",
              "|---|---|---|---|---|---|---|---|"]
        for r in dr["claims"]:
            status = r["status"] + (f" ({cell(r['reason'], 60)})"
                                    if r["status"] == "out-of-scope" else "")
            L.append(f"| {r['id']} | {r['kind']} | {cell(r['quote'], 90)} | {r['scope']} | "
                     f"{status} | {theorem_links(r['theorems'], links)} | "
                     + ("<br>".join(f"`{p}`" for p in r["python"]) or "—") + " | "
                     + ("<br>".join(f"`{x.split('::')[1]}`" for x in r["differential_tests"])
                        or "—") + " |")
        L.append("")
    L += ["## Part 2: Python mirrored in Lean", "",
          "Per module: each function's mirrors, the differential tests that check them "
          "(`@mirrors`), and line / branch coverage of the function under the differential "
          "tests alone. `raise` and `except` columns count exception paths taken. Missed "
          "branches are listed by line (`L12->L15`; `exit` leaves the function) so a "
          "Hypothesis case or the mirror can be extended. Then each mirrored class's state: "
          "attributes the model keeps, those abstracted away, and Lean fields with no Python "
          "counterpart.", "",
          "| Module | Lines | Functions mirrored | Mirrors diff-tested | Branches hit | "
          "State fields modelled |", "|---|---|---|---|---|---|"]
    for m in p2["modules"]:
        mt = m["totals"]
        mb = mt["branches"] or {"hit": 0, "total": 0}
        L.append(f"| [`{m['module']}`](#{anchor(m['module'])}) | {m['loc']} | "
                 f"{mt['functions_mirrored']}/{mt['functions']} | "
                 f"{mt['mirrors_diff_tested']}/{mt['functions_mirrored']} | "
                 f"{mb['hit']}/{mb['total']} ({pct(mb['hit'], mb['total'])}) | "
                 f"{mt['state_fields_modelled']}/{mt['state_fields']} |")
    L.append("")
    for m in p2["modules"]:
        L += module_section(m, links)
    L += ["## Modules with no mirror", "", "| Module | Lines | Functions | Classes |",
          "|---|---|---|---|"]
    L += [f"| `{m['module']}` | {m['loc']} | {m['functions']} | {m['classes']} |"
          for m in p2["unmirrored_modules"]]
    L += ["", *links.definitions()]
    return "\n".join(L) + "\n"


def strict_summary(gate: dict[str, Any] | None) -> list[str]:
    """The strict gate's totals, as rows of the executive summary table."""
    if not gate:
        return []
    t = gate["totals"]
    fns = gate["functions"]

    def kinds(direction: str) -> str:
        k = t.get(direction, {"total": 0})
        return f"{k['total']}" + ("" if not k["total"] else " (" + ", ".join(
            f"{kind} {n}" for kind, n in sorted(k.items()) if kind != "total") + ")")

    oos = gate["out_of_scope"]
    return [
        f"| Strict gate (`trace.py --correspondence --strict`) | "
        f"{'passes' if gate['ok'] else 'fails'}: functions "
        + ", ".join(f"{k} {v}" for k, v in sorted(fns.items())) + " |",
        f"| Strict gaps, Python → Lean | {kinds('python->lean')} |",
        f"| Strict gaps, state | {kinds('state')} |",
        f"| Strict gaps, Lean → Python | {kinds('lean->python')} |",
        f"| Out of scope ([functions.toml](scope/functions.toml)) | {oos['total']} functions: "
        + ", ".join(f"{k} {v}" for k, v in sorted(oos["by_kind"].items()))
        + f"; whole modules: {len(oos['modules'])} |",
        f"| Dead-code candidates | {len(gate['dead_code'])} (listed in correspondence.json) |",
    ]


def anchor(text: str) -> str:
    return re.sub(r"[^a-z0-9 _-]", "", text.lower()).replace(" ", "-")


def module_section(m: dict, links: Links) -> list[str]:
    mt = m["totals"]
    b = mt["branches"] or {"hit": 0, "total": 0}
    L = [f"### {m['module']}", "",
         links(f"`{m['file']}`", m["file"]) + f", {m['loc']} lines. "
         f"{mt['functions_mirrored']}/{mt['functions']} functions mirrored, "
         f"{mt['mirrors_diff_tested']} with differential tests; branches "
         f"{b['hit']}/{b['total']} ({pct(b['hit'], b['total'])}); `raise` "
         f"{mt['raises']['taken']}/{mt['raises']['total']}, `except` "
         f"{mt['excepts']['taken']}/{mt['excepts']['total']}.", "",
         "| Function | Line | Mirrored by | Differential tests | Lines hit | Branches hit | "
         "raise taken | except taken | Missed branches and exception paths |",
         "|---|---|---|---|---|---|---|---|---|"]
    for fn in m["functions"]:
        cov = fn.get("coverage", {})
        name = fn["python"].removeprefix(m["module"] + ".")
        lean = "<br>".join(links.decl(x) for x in fn["mirrored_by"]) or "—"
        tests = len(fn["differential_tests"]) or "—"
        if cov.get("measured"):
            lines = f"{cov['lines']['hit']}/{cov['lines']['total']}"
            br = f"{cov['branches']['hit']}/{cov['branches']['total']}"
            rs = f"{sum(r['taken'] for r in cov['raises'])}/{len(cov['raises'])}" \
                if cov["raises"] else "—"
            ex = f"{sum(e['taken'] for e in cov['excepts'])}/{len(cov['excepts'])}" \
                if cov["excepts"] else "—"
            not_taken = [f"raise L{r['line']}" for r in cov["raises"] if not r["taken"]] + \
                [f"except {e['type']} L{e['line']}" for e in cov["excepts"] if not e["taken"]]
            missed = ", ".join(cov["branches"]["missed"][:12]
                               + (["…"] if len(cov["branches"]["missed"]) > 12 else [])
                               + not_taken[:6])
        else:
            lines = br = rs = ex = "n/a"
            missed = ""
        L.append(f"| `{name}` | {fn['line']} | {lean} | {tests} | {lines} | {br} | {rs} | {ex} | "
                 f"{cell(missed) or '—'} |")
    state = [c for c in m["classes"] if c["mirrored"] and "modelled" in c]
    if state:
        L += ["", "| Class | Lean structure(s) | Modelled | Abstracted away | Lean-only |",
              "|---|---|---|---|---|"]
        for c in state:
            structs = "<br>".join(links(f"`{s['lean']}`", s["file"], s["line"])
                                  + f" ({s['how']}, {Path(s['file']).name})"
                                  for s in c["lean_structures"]) or "—"
            modelled = ", ".join(f"`{x['python']}`→`{x['lean'].rsplit('.', 1)[-1]}`"
                                 for x in c["modelled"]) or "—"
            abstracted = ", ".join(f"`{x['python']}`" + (" (declared)" if x["declared"] else "")
                                   for x in c["abstracted"]) or "—"
            lean_only = ", ".join(f"`{x}`" for x in c["lean_only"]) or "—"
            L.append(f"| `{c['python'].removeprefix(m['module'] + '.')}` | {structs} | "
                     f"{len(c['modelled'])}/{len(c['fields'])}: {modelled} | {abstracted} | "
                     f"{lean_only} |")
    L.append("")
    return L


def dump_json(value: Any, indent: str = "") -> str:
    """Indented JSON, except that a value that fits in 600 characters, or holds no object or
    array, stays on one line: one function or claim is one line, small and diffable."""
    inline = json.dumps(value, ensure_ascii=False)
    if not isinstance(value, (dict, list)) or len(inline) <= 600 or not any(
            isinstance(v, (dict, list)) for v in (value.values() if isinstance(value, dict)
                                                  else value)):
        return inline
    inner = indent + " "
    if isinstance(value, dict):
        items = [f"{inner}{json.dumps(k)}: {dump_json(v, inner)}" for k, v in value.items()]
        return "{\n" + ",\n".join(items) + "\n" + indent + "}"
    return "[\n" + ",\n".join(inner + dump_json(v, inner) for v in value) + "\n" + indent + "]"


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--coverage-data", type=Path,
                        help="reuse this .coverage file instead of running the tests")
    parser.add_argument("--trace-json", type=Path,
                        help="reuse saved `lake exe trace` output instead of running it")
    parser.add_argument("--no-coverage", action="store_true",
                        help="skip coverage.py: mirrors, tests and state only")
    parser.add_argument("--strict", action="store_true",
                        help="fail (exit 1) on any gap in the strict contract, and print "
                             "them per module and function")
    parser.add_argument("--module", action="append", default=[],
                        help="with --strict: gate only this module (`pkg.*`: the package and "
                             "every module under it); repeatable")
    parser.add_argument("--full-coverage-data", type=Path,
                        help="a .coverage file of the whole test suite (branch coverage): "
                             "branches it never takes become dead-code candidates")
    parser.add_argument("--limit", type=int, default=0,
                        help="with --strict: print at most this many gaps")
    args = parser.parse_args(argv)

    coverage_by_file = None
    if not args.no_coverage:
        if args.coverage_data:
            coverage_by_file = load_coverage(args.coverage_data.resolve())
        else:
            with tempfile.TemporaryDirectory() as tmp:
                data = Path(tmp) / ".coverage"
                run_coverage(data)
                coverage_by_file = load_coverage(data)
    full = load_coverage(args.full_coverage_data.resolve()) if args.full_coverage_data else None
    tags = json.loads(args.trace_json.read_text(encoding="utf-8")) if args.trace_json else None
    report = build(coverage_by_file, tags, full, args.module or None)
    if not args.module:
        JSON_PATH.write_text(dump_json(report) + "\n", encoding="utf-8")
        MD_PATH.write_text(render(report), encoding="utf-8")
    t = report["part2"]["totals"]
    b = t["branches"] or {"hit": 0, "total": 0}
    print(f"correspondence: {t['functions_mirrored']}/{t['functions']} functions mirrored, "
          f"{t['mirrors_diff_tested']} diff-tested, branches {b['hit']}/{b['total']}, state "
          f"{t['state_fields_modelled']}/{t['state_fields']}"
          + ("" if args.module else f"; wrote {MD_PATH.relative_to(ROOT)} and "
             f"{JSON_PATH.relative_to(ROOT)}"))
    if args.strict:
        if args.no_coverage:
            print("strict: --no-coverage cannot check paths; run with coverage", file=sys.stderr)
            return 2
        sys.stdout.write(render_gaps(report["strict"], args.limit))
        return 0 if report["strict"]["ok"] else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
