"""Python AST coverage by the coverage tool, for the report's AST coverage tab.

coverage.py records which statements of `src/` the differential tests executed and which branch
arcs they took. Here every node of Python's AST, every alternative of CPython's grammar matched in
`src/`, and every definition takes the state of the statement holding it:

* executed - the statement ran;
* partial - it ran, and it is a branch (`if`, `while`, `for`, `try`, `match`, `with`) with an arc
  coverage.py saw missed;
* missed - it never ran (a file the tests never import counts as wholly missed).

Lines coverage.py does not count (docstrings, `pragma: no cover`) are left out.
"""

from __future__ import annotations

import ast
from collections import defaultdict
from pathlib import Path
from typing import Any

from . import ast_coverage, grammar_coverage

BRANCHES = (ast.If, ast.While, ast.For, ast.AsyncFor, ast.Try, ast.Match, ast.With, ast.AsyncWith)
EXECUTED, PARTIAL, MISSED = 0, 1, 2


def statement_lines(tree: ast.AST) -> dict[int, int]:
    """Each line inside a statement -> the first line of the innermost statement holding it."""
    out: dict[int, int] = {}

    def visit(node: ast.AST) -> None:
        if isinstance(node, ast.stmt):
            for ln in range(node.lineno, (node.end_lineno or node.lineno) + 1):
                out[ln] = node.lineno
        for child in ast.iter_child_nodes(node):
            visit(child)

    visit(tree)
    return out


class FileState:
    """The coverage state of one `src/` file's statements."""

    def __init__(self, tree: ast.AST, fc: Any | None) -> None:
        self.stmt = statement_lines(tree)
        self.fc = fc
        self.missed_from = {a for a, _ in fc.arcs_missed} if fc is not None else set()

    def state(self, line: int, branch: bool = False) -> int | None:
        s = self.stmt.get(line)
        if s is None:
            return None
        fc = self.fc
        if fc is None:
            return MISSED  # never imported by the tests
        if s in fc.excluded or s not in fc.statements:
            return None
        if s not in fc.executed:
            return MISSED
        return PARTIAL if branch and s in self.missed_from else EXECUTED


def compute(root: Path, filecov: dict[str, Any] | None, man: dict[str, Any] | None,
            cache: Path, source: str = "") -> dict[str, Any] | None:
    if not filecov:
        return None
    fns = (man or {}).get("functions", {})
    spans: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    for name, f in fns.items():
        if f.get("line"):
            rel = f["module"].replace(".", "/")
            path = f"src/{rel}.py" if (root / "src" / f"{rel}.py").exists() else f"src/{rel}/__init__.py"
            spans[path].append((f["line"], f.get("end_line") or f["line"], name))

    counts: dict[str, list[int]] = defaultdict(lambda: [0, 0, 0])
    defs: dict[str, list[int]] = defaultdict(lambda: [0, 0, 0])
    states: dict[str, FileState] = {}
    for rel, path in grammar_coverage.src_files(root).items():
        tree = ast.parse(path.read_text(encoding="utf-8"))
        fs = states[rel] = FileState(tree, filecov.get(rel))

        def visit(node: ast.AST, parents: list[ast.AST], fs: FileState = fs, rel: str = rel) -> None:
            line = getattr(node, "lineno", None)
            if line is not None and not isinstance(node, (ast.expr_context, ast.Module)):
                st = fs.state(line, isinstance(node, BRANCHES))
                if st is not None:
                    for prod in [type(node).__name__, *ast_coverage._variants(node, parents)]:  # noqa: SLF001
                        counts[prod][st] += 1
                    if isinstance(node, ast.stmt):
                        owner = ast_coverage._owner(spans.get(rel, []), line)  # noqa: SLF001
                        if owner is not None:
                            defs[owner][st] += 1
            for child in ast.iter_child_nodes(node):
                visit(child, [*parents, node])

        visit(tree, [])

    groups = []
    for asdl, cons in ast_coverage.productions():
        names = list(cons) + sorted({v for v in counts if " · " in v and v.split(" · ")[0] in cons})
        rows = []
        for c in names:
            ex, pa, mi = counts.get(c, [0, 0, 0])
            rows.append({"production": c, "executed": ex, "partial": pa, "missed": mi,
                         "total": ex + pa + mi, "variant": " · " in c})
        groups.append({"asdl": asdl, "rows": rows})

    def classify(rel: str, line: int) -> int | None:
        fs = states.get(rel)
        st = fs.state(line) if fs else None
        return None if st is None else (0 if st != MISSED else 1)

    gr = grammar_coverage.rules_view(grammar_coverage.alt_hits(root, cache), classify)
    plain = [v for k, v in counts.items() if " · " not in k]
    return {
        "source": source,
        "nodes": [sum(v[0] for v in plain), sum(v[1] for v in plain), sum(v[2] for v in plain)],
        "groups": groups, "grammar": gr,
        "defs": {k: v for k, v in defs.items()},
        "files_measured": sum(1 for r in states if r in filecov), "files": len(states),
    }
