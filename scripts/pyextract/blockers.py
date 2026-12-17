"""Which constructs to support next, for the biggest jumps in what translates.

The translator stops at a definition's first unsupported construct, so the manifest records one
blocker per definition. A definition translates only when all of its blockers are gone and all of
its callees translate, so supporting one construct alone often frees little. This estimates every
refused definition's complete blocker set:

* its own refusal (the manifest's ``reason_key``), for semantic blockers (types, untyped values);
* every syntactic construct in it (an AST node kind, or a variant the translator treats apart)
  that has no occurrence in any translated definition;

then simulates supporting blockers greedily, each step taking the one that frees the most
definitions once callees are followed, and prints the order with the cumulative count.

    uv run python -m scripts.pyextract.blockers [--steps 15]
"""

from __future__ import annotations

import argparse
import ast
import json
from collections import defaultdict
from pathlib import Path

from scripts.report import ast_coverage

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "spec" / "PyExtracted" / "manifest.json"


def blocker_sets(man: dict) -> tuple[dict[str, set[str]], dict[str, set[str]]]:
    """(definition -> its own blockers, definition -> the definitions it calls)."""
    fns = man["functions"]
    cov = ast_coverage.compute(ROOT, man)
    unsupported = {r["production"] for g in cov["groups"] for r in g["rows"]
                   if r["total"] and not r["translated"]}
    spans: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    for name, f in fns.items():
        if f.get("line"):
            spans[f["module"]].append((f["line"], f.get("end_line") or f["line"], name))
    own: dict[str, set[str]] = {n: set() for n, f in fns.items() if not f["ok"]}
    for module, sp in spans.items():
        rel = module.replace(".", "/")
        path = ROOT / "src" / f"{rel}.py"
        if not path.exists():
            path = ROOT / "src" / rel / "__init__.py"
        tree = ast.parse(path.read_text(encoding="utf-8"))

        def visit(node: ast.AST, parents: list[ast.AST], sp: list = sp) -> None:
            line = getattr(node, "lineno", None)
            if line is not None:
                owner = ast_coverage._owner(sp, line)  # noqa: SLF001
                if owner in own:
                    for prod in [type(node).__name__, *ast_coverage._variants(node, parents)]:  # noqa: SLF001
                        if prod in unsupported:
                            own[owner].add("syntax:" + prod)
            for child in ast.iter_child_nodes(node):
                visit(child, [*parents, node])

        visit(tree, [])
    for n in own:
        key = fns[n].get("reason_key", "")
        if key not in ("calls-blocked", "type-blocked", "instance-blocked"):
            own[n].add(key)
        elif key == "type-blocked" and fns[n].get("blocked_by"):
            own[n].add("type:" + fns[n]["blocked_by"])
    calls = {n: set(f.get("calls", [])) for n, f in fns.items()}
    for n, f in fns.items():
        if not f["ok"] and f.get("reason_key") == "calls-blocked" and f.get("blocked_by"):
            calls.setdefault(n, set()).add(f["blocked_by"])
    return own, calls


def freed(own: dict[str, set[str]], calls: dict[str, set[str]], supported: set[str]) -> set[str]:
    """Refused definitions that would translate with `supported` blockers gone."""
    ok = {n for n, bs in own.items() if bs <= supported}
    changed = True
    while changed:
        changed = False
        for n in list(ok):
            if any(c in own and c not in ok for c in calls.get(n, ())):
                ok.discard(n)
                changed = True
    return ok


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--steps", type=int, default=15)
    args = ap.parse_args()
    man = json.loads(MANIFEST.read_text(encoding="utf-8"))
    own, calls = blocker_sets(man)
    total = len(man["functions"])
    done = sum(1 for f in man["functions"].values() if f["ok"])
    print(f"{done}/{total} translate; {len(own)} refused; blockers per refused definition: "
          f"{sum(len(b) for b in own.values()) / max(1, len(own)):.1f} on average")
    candidates = set().union(*own.values()) if own else set()
    supported: set[str] = set()
    base = 0
    for step in range(args.steps):
        best = max(candidates - supported, key=lambda b: len(freed(own, calls, supported | {b})), default=None)
        if best is None:
            break
        gain = len(freed(own, calls, supported | {best}))
        if gain == base:
            # No single blocker frees anything more: report the pair that does best.
            pairs = sorted(((len(freed(own, calls, supported | {a, b})), a, b)
                            for a in candidates - supported for b in candidates - supported if a < b),
                           reverse=True)[:1]
            if not pairs or pairs[0][0] == base:
                break
            gain, a, b = pairs[0]
            supported |= {a, b}
            print(f"{step + 1:2}. + {a} + {b}: {done + gain} translate (+{gain - base})")
        else:
            supported.add(best)
            print(f"{step + 1:2}. + {best}: {done + gain} translate (+{gain - base})")
        base = gain
    alone = sorted(((len(freed(own, calls, {b})), b) for b in candidates), reverse=True)[:12]
    print("\nalone, without the others:", ", ".join(f"{b} {n}" for n, b in alone))


if __name__ == "__main__":
    main()
