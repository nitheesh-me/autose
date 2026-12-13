"""Python grammar coverage of the extraction, for the report.

Which productions of Python's own grammar (the ASDL behind the `ast` module) occur in `src/`, and
how many of those occurrences lie in definitions `scripts/pyextract` translated. Every node is
charged to the innermost definition in `spec/PyExtracted/manifest.json` whose lines hold it.

A few productions are split into the variants the translator treats differently (a nested `def`,
a chained assignment, `**` in a call or a dict, a format spec, `is`, `try`/`finally`), and each
direct refusal reason that names a construct is charged to its production.
"""

from __future__ import annotations

import ast
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

#: The ASDL types of Python's grammar, in the order `Parser/Python.asdl` lists them, with the
#: `ast` base class whose subclasses are their constructors (or the one class of a product type).
ASDL_TYPES: list[tuple[str, Any]] = [
    ("stmt", ast.stmt), ("expr", ast.expr), ("boolop", ast.boolop),
    ("operator", ast.operator), ("unaryop", ast.unaryop), ("cmpop", ast.cmpop),
    ("comprehension", ast.comprehension), ("excepthandler", ast.excepthandler),
    ("arguments", ast.arguments), ("arg", ast.arg), ("keyword", ast.keyword), ("alias", ast.alias),
    ("withitem", ast.withitem), ("match_case", ast.match_case), ("pattern", ast.pattern),
]
if hasattr(ast, "type_param"):
    ASDL_TYPES.append(("type_param", ast.type_param))

#: Direct refusal reasons (`reason_key`) that name one construct, and its production.
REASON_PRODUCTION = {
    "lambda": "Lambda", "walrus": "NamedExpr", "star-expr": "Starred", "match": "Match",
    "nested-def": "FunctionDef · nested", "global/nonlocal": "Global", "del": "Delete",
    "local-import": "Import", "format-spec": "FormattedValue · format spec",
    "is-compare": "Compare · is", "chained-assign": "Assign · chained", "slice-value": "Slice",
    "dict-splat": "Dict · ** unpack", "call-kwargs-into-**": "Call · **kwargs",
    "varargs": "arguments · *args / **kwargs", "try-finally": "Try · finally",
    "bare-raise": "Raise · re-raise", "generator/async": "Yield", "assert": "Assert",
    "set-comprehension": "SetComp", "async": "AsyncFunctionDef",
}


def productions() -> list[tuple[str, list[str]]]:
    """ASDL type -> its constructors (deprecated aliases such as `ast.Num` left out)."""
    out = []
    for name, base in ASDL_TYPES:
        subs = [c.__name__ for c in base.__subclasses__()
                if c.__module__ == "ast" and not c.__name__.startswith("_")]
        out.append((name, sorted(subs) if subs else [base.__name__]))
    return out


def _variants(node: ast.AST, parents: list[ast.AST]) -> list[str]:
    """The finer productions a node also counts toward."""
    v = []
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and \
            any(isinstance(p, (ast.FunctionDef, ast.AsyncFunctionDef)) for p in parents):
        v.append("FunctionDef · nested")
    if isinstance(node, ast.Assign):
        if len(node.targets) > 1:
            v.append("Assign · chained")
        if isinstance(node.targets[0], (ast.Tuple, ast.List)):
            v.append("Assign · unpacking")
    if isinstance(node, ast.Call):
        if any(k.arg is None for k in node.keywords):
            v.append("Call · **kwargs")
        if any(isinstance(a, ast.Starred) for a in node.args):
            v.append("Call · *args")
    if isinstance(node, ast.Dict) and any(k is None for k in node.keys):
        v.append("Dict · ** unpack")
    if isinstance(node, ast.FormattedValue) and node.format_spec is not None:
        v.append("FormattedValue · format spec")
    if isinstance(node, ast.Compare):
        if len(node.ops) > 1:
            v.append("Compare · chained")
        if any(isinstance(o, (ast.Is, ast.IsNot)) for o in node.ops):
            v.append("Compare · is")
    if isinstance(node, ast.Try) and node.finalbody:
        v.append("Try · finally")
    if isinstance(node, ast.Raise) and node.exc is None:
        v.append("Raise · re-raise")
    if isinstance(node, ast.arguments) and (node.vararg or node.kwarg):
        v.append("arguments · *args / **kwargs")
    return v


def _reason_line(reason: str) -> int:
    """The source line a refusal names (``… (line N)``), or 0."""
    tail = reason.rsplit("(line ", 1)
    return int(tail[1].rstrip(")")) if len(tail) == 2 and tail[1].rstrip(")").isdigit() else 0


def _owner(spans: list[tuple[int, int, str]], line: int) -> str | None:
    """The innermost definition whose lines hold ``line``."""
    best = None
    for lo, hi, name in spans:
        if lo <= line <= hi and (best is None or hi - lo < best[1] - best[0]):
            best = (lo, hi, name)
    return best[2] if best else None


def compute(root: Path, man: dict[str, Any]) -> dict[str, Any]:
    fns: dict[str, dict[str, Any]] = man["functions"]
    by_module: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    for name, f in fns.items():
        if f.get("line"):
            by_module[f["module"]].append((f["line"], f.get("end_line") or f["line"], name))

    # production -> [translated, refused]; and per module the same for the heatmap.
    counts: dict[str, list[int]] = defaultdict(lambda: [0, 0])
    import_kind: dict[tuple[str, int], str] = {}  # (module, line) -> Import / ImportFrom
    def_nodes: dict[str, int] = defaultdict(int)  # definition -> AST nodes it holds (for the treemap)
    per_mod: dict[str, dict[str, list[int]]] = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    for module, spans in sorted(by_module.items()):
        rel = module.replace(".", "/")
        path = root / "src" / f"{rel}.py"
        if not path.exists():
            path = root / "src" / rel / "__init__.py"
        if not path.exists():
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for n in ast.walk(tree):
            if isinstance(n, (ast.Import, ast.ImportFrom)):
                import_kind[(module, n.lineno)] = type(n).__name__

        def visit(node: ast.AST, parents: list[ast.AST], line: int,
                  spans: list[tuple[int, int, str]] = spans, module: str = module) -> None:
            line = getattr(node, "lineno", line)
            if isinstance(node, ast.ClassDef):
                # A class is charged to its own translation (manifest "types"), not a function's.
                qual = ".".join([p.name for p in parents if isinstance(p, ast.ClassDef)] + [node.name])
                t = man["types"].get(f"{module}.{qual}")
                if t is not None:
                    slot = 0 if t.get("ok") else 1
                    counts["ClassDef"][slot] += 1
                    per_mod[module]["ClassDef"][slot] += 1
            elif not isinstance(node, (ast.expr_context, ast.Module)):
                owner = _owner(spans, line)
                if owner is not None:
                    def_nodes[owner] += 1
                    slot = 0 if fns[owner]["ok"] else 1
                    for prod in [type(node).__name__, *_variants(node, parents)]:
                        counts[prod][slot] += 1
                        per_mod[module][prod][slot] += 1
            for child in ast.iter_child_nodes(node):
                visit(child, [*parents, node], line, spans, module)

        visit(tree, [], 1)

    refused_by: dict[str, int] = defaultdict(int)
    for f in fns.values():
        if not f["ok"]:
            key = f.get("reason_key", "")
            prod = REASON_PRODUCTION.get(key) or (key[5:] if key.startswith("stmt:") else None)
            if key == "local-import":
                prod = import_kind.get((f["module"], _reason_line(f.get("reason", ""))), "Import")
            if prod:
                refused_by[prod] += 1

    groups = []
    seen_total = 0
    for asdl, cons in productions():
        rows = []
        names = list(cons)
        names += sorted({v for v in counts if " · " in v and v.split(" · ")[0] in cons}
                        | {v for v in REASON_PRODUCTION.values() if " · " in v and v.split(" · ")[0] in cons})
        for c in names:
            t, r = counts.get(c, [0, 0])
            rows.append({"production": c, "translated": t, "refused": r, "total": t + r,
                         "refused_directly": refused_by.get(c, 0), "variant": " · " in c})
            if " · " not in c and t + r:
                seen_total += 1
        groups.append({"asdl": asdl, "rows": rows})

    # Heatmap: packages (a module's containing package) x the most frequent plain productions.
    plain = sorted((p for p in counts if " · " not in p), key=lambda p: -sum(counts[p]))[:12]
    per_pkg: dict[str, dict[str, list[int]]] = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    pkg_modules: dict[str, int] = defaultdict(int)
    for module, prods in per_mod.items():
        pkg = module.rsplit(".", 1)[0] if "." in module else module
        pkg_modules[pkg] += 1
        for prod, (t, r) in prods.items():
            per_pkg[pkg][prod][0] += t
            per_pkg[pkg][prod][1] += r
    heat = []
    for pkg in sorted(per_pkg):
        cells = []
        for p in plain:
            t, r = per_pkg[pkg].get(p, [0, 0])
            cells.append([t, t + r])
        tot = [sum(v[0] for k, v in per_pkg[pkg].items() if " · " not in k),
               sum(v[0] + v[1] for k, v in per_pkg[pkg].items() if " · " not in k)]
        heat.append({"package": pkg, "modules": pkg_modules[pkg], "cells": cells, "all": tot})

    n_cons = sum(len(c) for _, c in productions())
    return {
        "python": ".".join(map(str, sys.version_info[:3])),
        "def_nodes": dict(def_nodes),
        "groups": groups, "columns": plain, "heatmap": heat,
        "productions": n_cons, "productions_seen": seen_total,
        # A production is supported when some occurrence lies in a translated definition.
        "productions_supported": sum(1 for g in groups for r in g["rows"]
                                     if not r["variant"] and r["translated"]),
        "nodes": [sum(v[0] for k, v in counts.items() if " · " not in k),
                  sum(v[0] + v[1] for k, v in counts.items() if " · " not in k)],
    }
