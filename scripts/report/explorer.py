"""The code explorer: `src/` as a file tree, each definition with its Lean translation and the
theorems about it.

For every Python file: its definitions (functions, methods, module constants) in source order,
each with
* its Python source lines;
* its mechanical translation from `spec/PyExtracted` (or why it is not translated);
* the hand-written Lean mirrors that `@[py_mirror]` ties to it;
* the theorems: those proving or refuting a claim that names it, and every theorem whose statement
  is about its translation (names the translated definition), claim-tagged or not.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

#: A translated definition's name in Lean: `Py.«a».«b»…`.
EXTRACTED_NAME = re.compile(r"Py(?:\.«[^»]+»)+")


def _module_of(rel: Path) -> str:
    parts = list(rel.with_suffix("").parts)
    if parts[-1] == "__init__":
        parts.pop()
    return ".".join(parts)


def _lean_def(lines: list[str], name: str) -> tuple[int, list[str]] | None:
    """The generated definition `name`: from its `def` line to the blank line that ends it."""
    needle = f"def {name} "
    for i, t in enumerate(lines):
        if t.startswith(needle):
            j = i + 1
            while j < len(lines) and lines[j].strip() and not lines[j].startswith("def "):
                j += 1
            return i + 1, lines[i:j]
    return None


def compute(root: Path, man: dict[str, Any] | None, model: dict[str, Any], lean: Any) -> dict[str, Any]:
    src = root / "src"
    fns_man: dict[str, dict[str, Any]] = (man or {}).get("functions", {})
    commit, repo = model["meta"]["commit"], model["meta"]["repo"]
    functions = model.get("functions", {})
    theorems = model.get("theorems", {})

    # Every theorem whose statement names a translated definition.
    lean_to_py = {f["lean"]: n for n, f in fns_man.items() if f.get("ok") and f.get("lean")}
    about: dict[str, list[str]] = {}
    for d in lean.decls.values():
        if d.kind not in ("theorem", "lemma"):
            continue
        stmt = lean.statement(d.file, d.line)
        for m in set(EXTRACTED_NAME.findall(stmt)):
            py = lean_to_py.get(m)
            if py is not None:
                about.setdefault(py, []).append(d.name)

    # The claim table and the Lean index can qualify a name differently: match by short name
    # within the same file.
    by_short: dict[tuple[str, str | None], str] = {}
    for k, t in theorems.items():
        by_short.setdefault((k.rsplit(".", 1)[-1], t.get("file")), k)

    def theorem(decl: str) -> dict[str, Any]:
        d0 = lean.find(decl)
        t = theorems.get(decl) or theorems.get(
            by_short.get((decl.rsplit(".", 1)[-1], d0.file if d0 else None), ""))
        if t is not None:
            return {"decl": decl, "statement": t.get("statement", ""), "url": t.get("url"),
                    "claims": list(t.get("claims", [])), "file": t.get("file"), "line": t.get("line")}
        d = lean.find(decl)
        if d is None:
            return {"decl": decl, "statement": "", "url": None, "claims": [], "file": None, "line": None}
        return {"decl": d.name, "statement": lean.statement(d.file, d.line), "claims": [],
                "url": f"{repo}/blob/{commit}/{d.file}#L{d.line}", "file": d.file, "line": d.line}

    gen_cache: dict[str, list[str]] = {}
    files = []
    for p in sorted(src.rglob("*.py")):
        if "__pycache__" in p.parts or "egg-info" in str(p):
            continue
        rel = p.relative_to(src)
        module = _module_of(rel)
        text = p.read_text(encoding="utf-8").splitlines()
        defs = []
        for name, f in fns_man.items():
            if f["module"] != module:
                continue
            item: dict[str, Any] = {
                "name": name, "qualname": name[len(module) + 1:], "line": f["line"],
                "end_line": f.get("end_line") or f["line"], "kind": f.get("kind", ""),
                "ok": f["ok"], "reason": f.get("reason", ""), "lean": None, "mirrors": [],
                "theorems": [],
            }
            if f["ok"] and f.get("lean_file"):
                lf = f["lean_file"]
                if lf not in gen_cache:
                    gp = root / lf
                    gen_cache[lf] = gp.read_text(encoding="utf-8").splitlines() if gp.exists() else []
                got = _lean_def(gen_cache[lf], f["lean"])
                if got is not None:
                    start, lines = got
                    item["lean"] = {"file": lf, "start": start, "lines": lines,
                                    "url": f"{repo}/blob/{commit}/{lf}#L{start}"}
            fm = functions.get(name)
            seen: set[str] = set()
            if fm is not None:
                item["mirrors"] = [{"decl": mb["decl"], "url": mb.get("url")} for mb in fm.get("mirrored_by", [])]
                for t in theorems.values():
                    if set(t.get("claims", [])) & set(fm.get("claims", [])) and t["decl"] not in seen:
                        seen.add(t["decl"])
                        item["theorems"].append(theorem(t["decl"]) | {"on": "claim"})
            for decl in about.get(name, []):
                th = theorem(decl) | {"on": "translation"}
                if decl in seen:
                    item["theorems"] = [th if x["decl"] == decl else x for x in item["theorems"]]
                else:
                    seen.add(decl)
                    item["theorems"].append(th)
            item["theorems"].sort(key=lambda x: (x["on"] != "translation", x["decl"]))
            defs.append(item)
        defs.sort(key=lambda x: (x["line"], x["name"]))
        files.append({
            "path": str(rel), "module": module, "lines": text, "defs": defs,
            "url": f"{repo}/blob/{commit}/src/{rel}",
            "counts": {"defs": len(defs), "translated": sum(1 for d in defs if d["ok"]),
                       "mirrored": sum(1 for d in defs if d["mirrors"]),
                       "theorems": len({t["decl"] for d in defs for t in d["theorems"]}),
                       "on_translation": len({t["decl"] for d in defs for t in d["theorems"]
                                              if t["on"] == "translation"})},
        })
    return {"files": files}
