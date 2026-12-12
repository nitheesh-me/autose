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

  * declared: a line `py_state <python.Class>[: py_attr=leanField, other=-, ...]` in the
    docstring of the structure (or of a mirror `def`, whose parameters then count as fields).
    `attr=-` says the attribute is abstracted away on purpose;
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
        elif (self_name and isinstance(sub, ast.Attribute) and isinstance(sub.ctx, ast.Load)
              and isinstance(sub.value, ast.Name) and sub.value.id == self_name):
            fn.self_reads.add(sub.attr)
    fn.raises.sort()
    fn.excepts.sort()


def parse_python(source: str) -> tuple[list[PyFunction], list[PyClass]]:
    """Top-level functions and (nested) class methods, and each class's instance state.

    A function nested in a function belongs to the outer one. State is a dataclass /
    NamedTuple field (a class-level annotation that is not a ClassVar) or any `self.x = ...`
    / `self.x: T = ...` / `self.x += ...` in one of the class's methods.
    """
    tree = ast.parse(source)
    functions: list[PyFunction] = []
    classes: list[PyClass] = []

    def visit(body: Iterable[ast.stmt], prefix: str, cls: PyClass | None) -> None:
        for node in body:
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
                visit(node.body, inner.qualname + ".", inner)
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


def _py_state(doc: str) -> list[tuple[str, dict[str, str]]]:
    found = []
    for raw in doc.splitlines():
        m = STATE.match(raw.replace("/--", "").replace("-/", ""))
        if m:
            mapping = {}
            for pair in (m.group(2) or "").split(","):
                if "=" in pair:
                    py, lean = (p.strip() for p in pair.split("=", 1))
                    mapping[py] = lean
            found.append((m.group(1), mapping))
    return found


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
        decl = LeanDecl(name, kind, i + 1, doc, py_state=_py_state(doc))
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
    subprocess.run(  # noqa: S603 - our own interpreter, fixed arguments
        [sys.executable, "-m", "coverage", "run", f"--rcfile={rc}", "-m", "pytest", "-q",
         "-p", "no:cacheprovider", *tests],
        cwd=ROOT, check=False,
    )


@dataclass
class FileCoverage:
    executed: set[int]
    missing: set[int]
    branches_hit: set[tuple[int, int]]
    branches_missed: set[tuple[int, int]]
    contexts: dict[int, set[str]]


def load_coverage(data_file: Path) -> dict[str, FileCoverage]:
    """Per source file (relative to the repo): lines and branch arcs hit and missed."""
    import coverage  # optional dependency: only the --correspondence mode needs it

    rc = data_file.with_suffix(".rc")
    if not rc.exists():
        rc.write_text(f"[run]\nbranch = True\nsource = src\ndata_file = {data_file}\n",
                      encoding="utf-8")
    cov = coverage.Coverage(data_file=str(data_file), config_file=str(rc))
    cov.load()
    data = cov.get_data()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "cov.json"
        cov.json_report(outfile=str(out))
        report = json.loads(out.read_text(encoding="utf-8"))
    result: dict[str, FileCoverage] = {}
    measured = {Path(f).resolve(): f for f in data.measured_files()}
    for name, info in report["files"].items():
        path = (ROOT / name).resolve() if not Path(name).is_absolute() else Path(name)
        contexts: dict[int, set[str]] = {}
        raw = measured.get(path)
        if raw is not None:
            contexts = {ln: {c for c in cs if c}
                        for ln, cs in data.contexts_by_lineno(raw).items()}
        rel = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else name
        result[rel] = FileCoverage(
            set(info["executed_lines"]), set(info["missing_lines"]),
            {(a[0], a[1]) for a in info.get("executed_branches", [])},
            {(a[0], a[1]) for a in info.get("missing_branches", [])},
            contexts)
    return result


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
    return {
        "measured": True,
        "lines": {"hit": len(executed), "total": len(executed) + len(missing)},
        "branches": {"hit": len(hit), "total": len(hit) + len(missed),
                     "missed": [_arc(a) for a in missed]},
        "raises": [{"line": ln, "taken": ln in cov.executed} for ln in fn.raises if own(ln)],
        "excepts": [{"line": ln, "type": t, "taken": ln in cov.executed}
                    for ln, t in fn.excepts if own(ln)],
        "exercised_by": len(tests),
    }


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
                            "fields": d.fields, "mapping": declared})
                continue
            if d.kind not in ("structure", "class") or not d.fields:
                continue
            overlap = len(py_norm & {norm(f) for f in d.fields})
            lean_name, py_name = norm(d.name.rsplit(".", 1)[-1]), norm(short)
            named = lean_name in (py_name, "s" + py_name) \
                or re.search(rf"`{re.escape(short)}[`.(]", d.doc) is not None
            nearby = path in mirror_files and overlap >= 2
            if overlap >= 1 and (named or nearby):
                out.append({"lean": d.name, "file": path, "line": d.line, "how": "inferred",
                            "fields": d.fields, "mapping": {}})
    return out


def class_state(py: PyClass, structures: list[dict[str, Any]],
                mirror_params: dict[str, str]) -> dict[str, Any]:
    """Which of *py*'s attributes the model keeps, which it abstracts, and Lean-only fields.

    *mirror_params* maps a normalised parameter name of one of the class's mirror defs to
    `decl.param`.
    """
    lean_fields: dict[str, str] = {}  # norm -> "Struct.field"
    explicit: dict[str, str] = {}
    for s in structures:
        for f in s["fields"]:
            lean_fields.setdefault(norm(f), f"{s['lean']}.{f}")
        explicit.update(s["mapping"])
    modelled, abstracted, used = [], [], set()
    for attr in sorted(py.fields):
        target = explicit.get(attr)
        if target == "-":
            abstracted.append({"python": attr, "declared": True})
            continue
        key = norm(target) if target else norm(attr)
        if key in lean_fields:
            modelled.append({"python": attr, "lean": lean_fields[key]})
            used.add(key)
        elif key in mirror_params:
            modelled.append({"python": attr, "lean": mirror_params[key]})
        else:
            abstracted.append({"python": attr, "declared": False})
    lean_only = sorted(v for k, v in lean_fields.items() if k not in used)
    return {"modelled": modelled, "abstracted": abstracted, "lean_only": lean_only}


# --------------------------------------------------------------------------------------------
# The report


def git_head() -> str:
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,  # noqa: S607
                          check=True, capture_output=True, text=True).stdout.strip()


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
          tags: list[dict] | None = None) -> dict[str, Any]:
    trace = load_trace()
    if tags is None:
        tags = trace.lean_tags()
    trace_report, _ = trace.build(allow_unfiled=True, tags=tags)
    index = LeanIndex.load()
    tests = mirror_tests()
    sha = git_head()
    p1 = part1(trace_report, tags, index, tests)
    visible = [t for t in tags if not (t["tag"]["kind"] == "refutes"
                                       and t["tag"]["claim"].startswith("GHSA-"))]
    p2 = part2(visible, index, tests, coverage_by_file)
    return {"commit": sha, "part1": p1, "part2": p2, "weakest": weakest(p2)}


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
        f"[`{sha[:12]}`]({REPO_URL}/commit/{sha}). Do not edit by hand. "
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
    tags = json.loads(args.trace_json.read_text(encoding="utf-8")) if args.trace_json else None
    report = build(coverage_by_file, tags)
    JSON_PATH.write_text(dump_json(report) + "\n", encoding="utf-8")
    MD_PATH.write_text(render(report), encoding="utf-8")
    t = report["part2"]["totals"]
    b = t["branches"] or {"hit": 0, "total": 0}
    print(f"correspondence: {t['functions_mirrored']}/{t['functions']} functions mirrored, "
          f"{t['mirrors_diff_tested']} diff-tested, branches {b['hit']}/{b['total']}, state "
          f"{t['state_fields_modelled']}/{t['state_fields']}; wrote "
          f"{MD_PATH.relative_to(ROOT)} and {JSON_PATH.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
