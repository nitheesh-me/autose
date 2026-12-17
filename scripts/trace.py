#!/usr/bin/env python3
"""Traceability between Decision Records, the Lean model, the Python code and the tests.

Reads:
  spec/claims/*.toml       the claim register (one file per DR, plus CODE.toml)
  `lake exe trace`         every @[py_mirror]/@[dr_claim]/@[dr_refutes] tag, with axioms
  src/**.py                every function and class, by qualified name (via ast)
  tests/model/**.py        @mirrors("logic....") markers on differential tests

Writes spec/coverage.json and spec/COVERAGE.md. Each status is derived, never written by hand.

  python scripts/trace.py            regenerate both files
  python scripts/trace.py --check    also fail on a broken link or a stale output (CI)
  python scripts/trace.py --correspondence
                                     also write spec/CORRESPONDENCE.md and correspondence.json
                                     (runs the differential tests under coverage.py; slow,
                                     needs coverage, pytest and hypothesis; see
                                     scripts/correspondence.py)
  python scripts/trace.py --correspondence --strict [--module M ...]
                                     also fail on any gap in the strict contract (every
                                     function mirrored with every path exercised, or out of
                                     scope in spec/scope/functions.toml; all state mapped;
                                     no orphan mirrors), printed per module and function.
                                     Not part of --check yet.

Checks (any failure exits 1 under --check):
  * a claim's quote is not in its DR (or source file) any more;
  * a claim's or tag's Python name no longer exists in src/;
  * a Lean tag names a claim that is not registered;
  * a @[dr_claim] theorem depends on sorryAx;
  * a refuted claim has no issue number (pass --allow-unfiled while issues are being filed);
  * coverage.json / COVERAGE.md differ from what this run generates.
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import subprocess
import sys
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "spec"
SRC = ROOT / "src"
TESTS = ROOT / "tests" / "model"
MIRRORS = re.compile(r"""@mirrors\(\s*["']([\w.]+)["']\s*\)""")


def normalise(text: str) -> str:
    return " ".join(text.split())


def python_names() -> set[str]:
    """Every module, top-level def/class and method under src/, as dotted names."""
    names: set[str] = set()
    for path in SRC.rglob("*.py"):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        if module.endswith(".__init__"):
            module = module[: -len(".__init__")]
        names.add(module)
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                names.add(f"{module}.{node.name}")
                if isinstance(node, ast.ClassDef):
                    for item in node.body:
                        if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
                            names.add(f"{module}.{node.name}.{item.name}")
            elif isinstance(node, (ast.Assign, ast.AnnAssign)):
                targets = node.targets if isinstance(node, ast.Assign) else [node.target]
                for target in targets:
                    if isinstance(target, ast.Name):
                        names.add(f"{module}.{target.id}")
    return names


def pure_functions(modules: set[str], names: set[str]) -> list[str]:
    """Functions and methods in the modelled modules: the denominator for mirror coverage."""
    return sorted(
        n for n in names
        if any(n.startswith(m + ".") for m in modules) and n.split(".")[-1][0].islower()
    )


def load_claims() -> tuple[dict[str, dict], list[str]]:
    claims: dict[str, dict] = {}
    problems: list[str] = []
    for path in sorted((SPEC / "claims").glob("*.toml")):
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
        dr_file = doc.get("file", "")
        for claim in doc.get("claim", []):
            source = claim.get("file") or dr_file
            text = (ROOT / source).read_text(encoding="utf-8") if source else ""
            if normalise(claim["quote"]) not in normalise(text):
                problems.append(f"{claim['id']}: quote not found in {source}")
            if claim["scope"] == "out-of-scope" and not claim.get("reason"):
                problems.append(f"{claim['id']}: out-of-scope without a reason")
            if claim["id"] in claims:
                problems.append(f"{claim['id']}: registered twice")
            claims[claim["id"]] = {**claim, "dr": doc["dr"], "title": doc.get("title", ""),
                                   "dr_status": doc.get("status", ""), "source": source}
    return claims, problems


def lean_tags() -> list[dict]:
    out = subprocess.run(
        ["lake", "exe", "trace"],  # noqa: S607 - lake, the Lean build tool, from PATH
        cwd=SPEC, check=True, capture_output=True, text=True,
    ).stdout
    return json.loads(out)


def test_markers() -> Counter[str]:
    found: Counter[str] = Counter()
    if TESTS.exists():
        for path in TESTS.rglob("*.py"):
            found.update(MIRRORS.findall(path.read_text(encoding="utf-8")))
    return found


def build(allow_unfiled: bool, tags: list[dict] | None = None) -> tuple[dict, list[str]]:
    names = python_names()
    claims, problems = load_claims()
    if tags is None:
        tags = lean_tags()
    tested = test_markers()

    for cid, claim in claims.items():
        for name in claim.get("python", []):
            if name not in names:
                problems.append(f"{cid}: python name {name} does not exist")

    # A refutation reported privately names its security advisory (GHSA-…) as an extra
    # string in @[dr_refutes]; it stands in for the issue number of the decl's other tags.
    advisories: dict[str, str] = {
        t["decl"]: t["tag"]["claim"] for t in tags
        if t["tag"]["kind"] == "refutes" and t["tag"]["claim"].startswith("GHSA-")
    }
    tags = [t for t in tags
            if not (t["tag"]["kind"] == "refutes" and t["tag"]["claim"].startswith("GHSA-"))]

    proved: dict[str, list[str]] = defaultdict(list)
    refuted: dict[str, list[dict]] = defaultdict(list)
    unproven: dict[str, list[str]] = defaultdict(list)
    mirrors: dict[str, list[str]] = defaultdict(list)
    # Bridges (`@[py_refines "logic.x.f"]`): the extracted function computes what its mirror does.
    bridges: dict[str, list[str]] = defaultdict(list)
    # A DR's headline (`DR_NNN.holds : DR_NNN.spec`, or `holds_except` when some of its rules
    # are refuted) is tagged with the bare DR id: `@[dr_claim "DR-NNN"]`.
    headlines: dict[str, dict[str, str]] = {}
    for t in tags:
        tag = t["tag"]
        if tag["kind"] == "mirror":
            mirrors[tag["python"]].append(t["decl"])
            if tag["python"] not in names:
                problems.append(f"{t['decl']}: mirrors {tag['python']}, which does not exist")
            continue
        if tag["kind"] == "refines":
            if t["sorry"]:
                problems.append(f"{t['decl']}: bridges {tag['python']} but depends on sorryAx")
            elif not t["theorem"]:
                problems.append(f"{t['decl']}: @[py_refines] on a non-theorem")
            else:
                bridges[tag["python"]].append(t["decl"])
            continue
        cid = tag["claim"]
        if re.fullmatch(r"DR-\d{3}", cid) and tag["kind"] == "claim":
            if t["sorry"]:
                problems.append(f"{t['decl']}: the {cid} headline depends on sorryAx")
            else:
                headlines[cid] = {"decl": t["decl"], "status": (
                    "proved except some rules" if t["decl"].endswith("holds_except")
                    else "proved")}
            continue
        if cid not in claims:
            problems.append(f"{t['decl']}: tags unregistered claim {cid}")
            continue
        if t["sorry"]:
            unproven[cid].append(t["decl"])
            if tag["kind"] == "claim":
                problems.append(f"{t['decl']}: proves {cid} but depends on sorryAx")
            continue
        if tag["kind"] == "claim":
            proved[cid].append(t["decl"])
        else:
            report = tag.get("issue") or advisories.get(t["decl"])
            refuted[cid].append({"decl": t["decl"], "issue": report})
            if report is None and not allow_unfiled:
                problems.append(f"{t['decl']}: refutes {cid} but names no issue")

    for test_name in tested:
        if test_name not in names:
            problems.append(f"tests/model: @mirrors({test_name}) does not exist")

    rows = []
    for cid, claim in claims.items():
        if claim["scope"] == "out-of-scope":
            status = "out-of-scope"
        elif cid in refuted:
            status = "refuted"
        elif cid in proved:
            status = "proved"
        elif cid in unproven:
            status = "modelled-unproven"
        else:
            status = "unmodelled"
        rows.append({
            "id": cid, "dr": claim["dr"], "kind": claim["kind"], "status": status,
            "quote": claim["quote"], "python": claim.get("python", []),
            "proved_by": sorted(proved.get(cid, [])), "refuted_by": refuted.get(cid, []),
            "reason": claim.get("reason", ""),
        })

    modules = {".".join(n.split(".")[:k]) for n in mirrors for k in range(2, 5)
               if ".".join(n.split(".")[:k]) in names and
               (SRC / Path(*n.split(".")[:k])).with_suffix(".py").exists()}
    functions = pure_functions(modules, names)
    fn_rows = [{
        "python": fn,
        "status": ("mirrored+diff-tested" if fn in mirrors and tested[fn]
                   else "mirrored" if fn in mirrors else "untouched"),
        "lean": sorted(mirrors.get(fn, [])),
    } for fn in functions]
    # Mirrors of names outside those modules (constants, classes) are listed too.
    for fn in sorted(set(mirrors) - set(functions)):
        fn_rows.append({"python": fn, "lean": sorted(mirrors[fn]),
                        "status": "mirrored+diff-tested" if tested[fn] else "mirrored"})

    manifest = json.loads((SPEC / "PyExtracted" / "manifest.json").read_text())["functions"]
    extracted = {k for k, v in manifest.items() if v.get("ok")}
    consts = {t["decl"]: {c.replace("«", "").replace("»", "") for c in t.get("consts", [])} for t in tags}
    for py in list(bridges):
        if py not in mirrors:
            problems.append(f"{', '.join(bridges[py])}: bridges {py}, which has no @[py_mirror]")
        if py not in extracted:
            problems.append(f"{', '.join(bridges[py])}: bridges {py}, which is not extracted")
            continue
        # A bridge relates the two: its statement names the translated definition and a mirror of
        # it (a theorem about only one of them, or neither, bridges nothing).
        lean = (manifest[py].get("lean") or "").replace("«", "").replace("»", "")
        for decl in bridges[py]:
            named = consts.get(decl, set())
            if lean not in named or not any(m in named for m in mirrors.get(py, [])):
                problems.append(f"{decl}: bridges {py}, but its statement does not name both "
                                f"{lean or 'the translation'} and a mirror of it")
    for r in fn_rows:
        r["bridged"] = sorted(bridges.get(r["python"], []))
    bridgeable = sorted(py for py in mirrors if py in extracted)
    # A proved claim carries over to the translated code when every Python name it constrains has
    # a bridged mirror (or it is proved on the translation itself, in a `DR…Py` module).
    on_extracted = {t["tag"]["claim"] for t in tags if t["tag"]["kind"] == "claim" and not t["sorry"]
                    and t["module"].endswith("Py")}
    carried = [r["id"] for r in rows if r["status"] == "proved" and (
        r["id"] in on_extracted or (r["python"] and all(p in bridges for p in r["python"])))]

    in_scope = [r for r in rows if r["status"] != "out-of-scope"]
    settled = [r for r in in_scope if r["status"] in ("proved", "refuted")]
    mirrored = [r for r in fn_rows if r["status"] != "untouched"]
    summary = {
        "claims": len(rows),
        "in_scope": len(in_scope),
        "by_status": dict(sorted(Counter(r["status"] for r in rows).items())),
        "settled_pct": round(100 * len(settled) / max(1, len(in_scope)), 1),
        "modelled_modules": sorted(modules),
        "functions_in_modelled_modules": len([r for r in fn_rows if r["python"] in functions]),
        "functions_mirrored": len([r for r in mirrored if r["python"] in functions]),
        "mirrors_diff_tested": len([r for r in fn_rows if r["status"] == "mirrored+diff-tested"]),
        "mirrors_total": len(mirrored),
        "lean_theorems": len({t["decl"] for t in tags if t["theorem"]}),
        "sorry_free": all(not t["sorry"] for t in tags),
        "bridges": len([p for p in bridges if p in bridgeable]),
        "bridgeable": len(bridgeable),
        "claims_on_extracted": len(carried),
        "claims_proved": len([r for r in rows if r["status"] == "proved"]),
    }
    by_dr: defaultdict[str, Counter[str]] = defaultdict(Counter)
    for r in rows:
        by_dr[r["dr"]][r["status"]] += 1
    heads = {dr: headlines.get(dr, {"decl": "", "status": "missing"}) for dr in sorted(by_dr)}
    summary["headlines"] = dict(sorted(Counter(h["status"] for h in heads.values()).items()))
    report = {"summary": summary, "headlines": heads,
              "by_dr": {dr: dict(c) for dr, c in sorted(by_dr.items())},
              "claims": rows, "python": fn_rows}
    return report, problems


def markdown(report: dict) -> str:
    s = report["summary"]
    lines = [
        "# Formal coverage of AutoSE",
        "",
        "Generated by `python scripts/trace.py`. Do not edit by hand. The per-DR tables "
        "(each claim's kind, scope, status, theorem permalinks and differential tests) and the "
        "measured Python and Lean correspondence are in [CORRESPONDENCE.md](CORRESPONDENCE.md), "
        "regenerated by `python scripts/trace.py --correspondence`.",
        "",
        f"- **Claims:** {s['claims']} registered, {s['in_scope']} in scope for the model; "
        f"**{s['settled_pct']}%** of those settled (proved or refuted).",
        "- **By status:** " + ", ".join(f"{k} {v}" for k, v in s["by_status"].items()) + ".",
        f"- **Python:** {s['functions_mirrored']} of {s['functions_in_modelled_modules']} functions "
        f"in the modelled modules are mirrored in Lean; {s['mirrors_diff_tested']} of "
        f"{s['mirrors_total']} mirrors are checked by differential tests.",
        f"- **Lean:** {s['lean_theorems']} tagged theorems; "
        + ("none depends on `sorry`." if s["sorry_free"] else "**some depend on `sorry`.**"),
        f"- **Bridges** (`@[py_refines]`): {s['bridges']} of {s['bridgeable']} mirrors with an "
        f"extracted counterpart are proved to compute what it computes; {s['claims_on_extracted']} "
        f"of {s['claims_proved']} proved claims hold of the translated Python.",
        "- **DR headlines** (`DR_NNN.holds : DR_NNN.spec`): "
        + ", ".join(f"{k} {v}" for k, v in s["headlines"].items()) + ".",
        "",
        "## Refuted claims",
        "",
        "| Claim | Witness | Issue | Claim text |",
        "|---|---|---|---|",
    ]
    for r in report["claims"]:
        if r["status"] == "refuted":
            for w in r["refuted_by"]:
                issue = (f"#{w['issue']}" if isinstance(w["issue"], int)
                         else "private advisory" if w["issue"] else "not filed")
                lines.append(f"| {r['id']} | `{w['decl']}` | {issue} | {r['quote'][:110]} |")
    lines += ["", "## Proved claims", "", "| Claim | Theorem | Claim text |", "|---|---|---|"]
    for r in report["claims"]:
        if r["status"] == "proved":
            lines.append(f"| {r['id']} | `{', '.join(r['proved_by'])}` | {r['quote'][:110]} |")
    lines += ["", "## By Decision Record", "",
              "| DR | headline | proved | refuted | unmodelled | out of scope |",
              "|---|---|---|---|---|---|"]
    for dr, c in report["by_dr"].items():
        h = report["headlines"][dr]
        head = h["status"] + (f" (`{h['decl']}`)" if h["decl"] else "")
        lines.append(f"| {dr} | {head} | {c.get('proved', 0)} | {c.get('refuted', 0)} | "
                     f"{c.get('unmodelled', 0) + c.get('modelled-unproven', 0)} | "
                     f"{c.get('out-of-scope', 0)} |")
    lines += ["", "## Python mirrored in Lean", "", "| Python | Lean | Status |", "|---|---|---|"]
    for r in report["python"]:
        if r["status"] != "untouched":
            lines.append(f"| `{r['python']}` | `{', '.join(r['lean'])}` | {r['status']} |")
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="fail on problems or stale output")
    parser.add_argument("--allow-unfiled", action="store_true",
                        help="do not require an issue number on refutations yet")
    parser.add_argument("--correspondence", action="store_true",
                        help="also regenerate spec/CORRESPONDENCE.md (runs coverage.py; slow)")
    parser.add_argument("--coverage-data", type=Path,
                        help="with --correspondence: reuse this .coverage file")
    parser.add_argument("--strict", action="store_true",
                        help="with --correspondence: fail on any gap in the strict "
                             "Python/Lean contract (see scripts/correspondence.py)")
    parser.add_argument("--module", action="append", default=[],
                        help="with --strict: gate only this module (`pkg.*`: the package and every "
                             "module under it); repeatable")
    parser.add_argument("--full-coverage-data", type=Path,
                        help="with --correspondence: whole-suite .coverage for dead code")
    args = parser.parse_args()
    if args.strict and not args.correspondence:
        parser.error("--strict needs --correspondence")

    report, problems = build(args.allow_unfiled)
    rendered_json = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    rendered_md = markdown(report)
    json_path, md_path = SPEC / "coverage.json", SPEC / "COVERAGE.md"

    if args.check:
        for path, text in ((json_path, rendered_json), (md_path, rendered_md)):
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                problems.append(f"{path.relative_to(ROOT)} is stale: run scripts/trace.py")
    else:
        json_path.write_text(rendered_json, encoding="utf-8")
        md_path.write_text(rendered_md, encoding="utf-8")

    for p in problems:
        print(f"trace: {p}", file=sys.stderr)
    s = report["summary"]
    print(f"{s['in_scope']} in-scope claims, {s['settled_pct']}% settled; "
          f"{s['by_status']}; {s['functions_mirrored']}/{s['functions_in_modelled_modules']} "
          "functions mirrored")
    if args.correspondence and not args.check:
        import correspondence  # scripts/ is on sys.path when this file runs as a script

        extra = ["--coverage-data", str(args.coverage_data)] if args.coverage_data else []
        if args.full_coverage_data:
            extra += ["--full-coverage-data", str(args.full_coverage_data)]
        if args.strict:
            extra.append("--strict")
            for module in args.module:
                extra += ["--module", module]
        if correspondence.main(extra) != 0:
            return 1
    return 1 if (problems and args.check) else 0


if __name__ == "__main__":
    sys.exit(main())
