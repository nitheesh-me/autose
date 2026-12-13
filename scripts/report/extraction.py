"""The mechanical Python -> Lean extraction (`scripts/pyextract`), for the report.

Reads `spec/PyExtracted/manifest.json`: which definitions translate, why the rest do not, and
which root construct keeps each one out (following calls to untranslated functions).
"""

from __future__ import annotations

import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from . import ast_coverage, grammar_coverage


def _root_blocker(name: str, fns: dict[str, dict[str, Any]], types: dict[str, dict[str, Any]],
                  memo: dict[str, str], seen: frozenset[str] = frozenset()) -> str:
    if name in memo:
        return memo[name]
    f = fns.get(name)
    if f is None:
        return "not extracted: " + name
    if f["ok"]:
        return ""
    key = f.get("reason_key", "")
    if key in ("calls-blocked", "type-blocked"):
        b = f.get("blocked_by", "")
        if b in seen:
            out = "cycle"
        elif b in fns:
            out = _root_blocker(b, fns, types, memo, seen | {name})
        elif b in types:
            out = "type: " + (types[b].get("reason", "").split(":")[0] or "blocked")
        else:
            out = key
    else:
        out = key
    memo[name] = out
    return out


def _grammar(root: Path, man: dict[str, Any]) -> dict[str, Any] | None:
    """Coverage of CPython's grammar; none (and the report says so) if it cannot be computed."""
    try:
        return grammar_coverage.compute(root, man, root / "build" / "report-cache")
    except Exception as exc:  # noqa: BLE001 - the report still renders without this section
        print(f"report: grammar coverage skipped: {type(exc).__name__}: {exc}")
        return None


def load(root: Path, commit: str, repo: str) -> dict[str, Any] | None:
    path = root / "spec" / "PyExtracted" / "manifest.json"
    if not path.exists():
        return None
    man = json.loads(path.read_text(encoding="utf-8"))
    fns: dict[str, dict[str, Any]] = man["functions"]
    types: dict[str, dict[str, Any]] = man["types"]
    memo: dict[str, str] = {}
    roots = {n: _root_blocker(n, fns, types, memo) for n in fns}
    kept = Counter(r for r in roots.values() if r)
    direct = Counter(f.get("reason_key", "") for f in fns.values()
                     if not f["ok"] and f.get("reason_key") not in ("calls-blocked", "type-blocked"))
    by_mod: dict[str, list[int]] = defaultdict(lambda: [0, 0])
    lean_lines: dict[str, list[str]] = {}
    rows = []
    for name, f in sorted(fns.items()):
        by_mod[f["module"]][1] += 1
        if f["ok"]:
            by_mod[f["module"]][0] += 1
        line = None
        lf = f.get("lean_file")
        if lf:
            if lf not in lean_lines:
                p = root / lf
                lean_lines[lf] = p.read_text(encoding="utf-8").splitlines() if p.exists() else []
            needle = f"def {f['lean']} "
            line = next((i + 1 for i, t in enumerate(lean_lines[lf]) if t.startswith(needle)), None)
        rows.append({
            "name": name, "module": f["module"], "ok": f["ok"], "kind": f.get("kind", ""),
            "reason": f.get("reason", ""), "root": roots[name],
            "outside": sorted(f.get("ext", {})), "heap": any(
                p[1].get("kind") == "ref" for p in f.get("params", [])),
            "while_loop": bool(f.get("while_loop")),
            "lean": f.get("lean", ""),
            "lean_url": f"{repo}/blob/{commit}/{lf}#L{line}" if lf and line else
            (f"{repo}/blob/{commit}/{lf}" if lf else None),
        })
    ok = sum(1 for f in fns.values() if f["ok"])
    return {
        "total": len(fns), "ok": ok,
        "types_total": len(types), "types_ok": sum(1 for t in types.values() if t["ok"]),
        "with_outside_calls": sum(1 for r in rows if r["ok"] and r["outside"]),
        "blockers": [{"key": k, "kept": n, "direct": direct.get(k, 0)} for k, n in kept.most_common(40)],
        "modules": [{"module": m, "ok": a, "total": t} for m, (a, t) in sorted(by_mod.items())],
        "functions": {r["name"]: r for r in rows},
        "ast": ast_coverage.compute(root, man),
        "grammar": _grammar(root, man),
    }
