"""Assemble one JSON-ready model from the inputs. Every page is rendered from this alone.

The pure pieces (link resolution, branch marks, history, similarity) are module-level
functions with small inputs so the tests can reach them without a repository.
"""

from __future__ import annotations

import math
import re
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from typing import Any

from .covdata import HYPOTHESIS, FileCoverage
from .inputs import (
    CLAIM_ID,
    ISSUE_REF,
    REPO_URL,
    DecisionRecord,
    LeanSources,
    PySource,
    TestFunction,
    function_nodes,
)

STATUSES = ("proved", "refuted", "unmodelled", "out-of-scope")

# --------------------------------------------------------------------------------------------
# Paths of the pages, relative to the output root


def slug(text: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]+", "_", text).strip("_") or "_"


def dr_page(dr: str) -> str:
    return f"dr/{slug(dr)}.html"


def module_page(module: str) -> str:
    return f"mod/{slug(module)}.html"


def function_page(name: str) -> str:
    return f"fn/{slug(name)}.html"


# --------------------------------------------------------------------------------------------
# Link resolution


@dataclass
class NameIndex:
    """What a dotted Python name in a claim can point at."""

    functions: set[str] = field(default_factory=set)  # full names with a function page
    classes: set[str] = field(default_factory=set)  # full class names (mirrored modules)
    modules: set[str] = field(default_factory=set)  # every module with a page
    members: set[str] = field(default_factory=set)  # constants and other assigned names
    all_modules: set[str] = field(default_factory=set)  # every module in src/

    def module_of(self, name: str) -> str | None:
        best = None
        for m in self.all_modules | self.modules:
            if (name == m or name.startswith(m + ".")) and (best is None or len(m) > len(best)):
                best = m
        return best


def resolve_python(name: str, index: NameIndex) -> dict[str, Any]:
    """Where a claim's Python name leads: a function page, a class (an anchor on its
    module's page), a module page, or nowhere (`unresolved`, with the module if known)."""
    module = index.module_of(name)
    if name in index.functions:
        return {"name": name, "kind": "function", "module": module,
                "href": function_page(name)}
    if name in index.classes:
        return {"name": name, "kind": "class", "module": module,
                "href": module_page(module or "") + "#" + slug(name)}
    if name in index.modules:
        return {"name": name, "kind": "module", "module": name, "href": module_page(name)}
    if module and module in index.modules and name in index.members:
        return {"name": name, "kind": "member", "module": module,
                "href": module_page(module)}
    return {"name": name, "kind": "unresolved", "module": module, "href": None}


def issue_refs(text: str, known: set[int] | None) -> list[int]:
    """`#N` and `nitheesh-me/autose#N` in *text*; only numbers in *known* when given."""
    nums = {int(n) for n in ISSUE_REF.findall(text or "")}
    if known is not None:
        nums &= known
    return sorted(nums)


def pr_issue_numbers(pr: dict[str, Any]) -> list[int]:
    """The issues a PR addresses: GitHub's closing references, the numbers in a
    `fix/<n>-<m>-slug` branch name, and `(#n)` in the title."""
    nums = set(pr.get("closes") or [])
    branch = pr.get("headRefName") or ""
    m = re.match(r"^[a-z]+/((?:\d+-)+)", branch + "-")
    if m:
        nums |= {int(x) for x in m.group(1).split("-") if x}
    nums |= {int(x) for x in re.findall(r"\(#(\d+)\)", pr.get("title") or "")}
    nums.discard(pr.get("number"))
    return sorted(nums)


# --------------------------------------------------------------------------------------------
# Branch marks


def arc_label(target: int) -> str:
    return "exit" if target < 0 else f"L{target}"


def branch_marks(first: int, last: int, body_start: int, fc: FileCoverage | None,
                 inner: Iterable[tuple[int, int]] = (), out_of_scope: bool = False
                 ) -> list[dict[str, Any]]:
    """One mark per source line from *first* to *last*:

        hit       a statement the differential tests ran, every branch from it taken
        partial   ran, but at least one branch from it never taken (`missed` lists where to)
        missed    a statement never run
        (a `# pragma: no cover` line is measured like any other, as the strict gate does,
        and carries `pragma: True`)
        oos       the whole function is out of scope
        inner     a line of a nested function or class reported on its own
        ""        not a statement (docstring, blank, comment, the `def` line itself)
    """
    inner = list(inner)
    out: list[dict[str, Any]] = []
    for n in range(first, last + 1):
        mark = ""
        missed: list[str] = []
        if any(a <= n <= b for a, b in inner):
            mark = "inner"
        elif n < body_start:
            mark = ""
        elif out_of_scope:
            mark = "oos"
        elif fc is not None and n in fc.statements:
            if n in fc.executed:
                missed = [arc_label(b) for a, b in sorted(fc.arcs_missed) if a == n]
                mark = "partial" if missed else "hit"
            else:
                mark = "missed"
        row: dict[str, Any] = {"n": n, "mark": mark, "missed": missed}
        if fc is not None and n in fc.excluded and mark not in ("inner", "oos"):
            row["pragma"] = True
        out.append(row)
    return out


def mark_counts(marks: list[dict[str, Any]]) -> dict[str, int]:
    return dict(Counter(m["mark"] for m in marks if m["mark"]))


# --------------------------------------------------------------------------------------------
# History


TILE_KEYS = ("proved", "refuted", "unmodelled", "out_of_scope", "functions_mirrored",
             "mirrors_diff_tested", "branch_pct", "state_fields", "dead_code")


def history_entry(commit: str, when: str, stats: dict[str, float | None]) -> dict[str, Any]:
    return {"commit": commit, "date": when,
            "stats": {k: stats.get(k) for k in TILE_KEYS if stats.get(k) is not None}}


def update_history(history: list[dict[str, Any]], entry: dict[str, Any], limit: int = 60
                   ) -> tuple[list[dict[str, Any]], dict[str, Any] | None]:
    """Append *entry*, replacing the last one when it is for the same commit (a rerun), and
    return the new history with the entry the trend compares against: the latest earlier
    entry for another commit, or None on the first run."""
    kept = [h for h in history if h.get("commit") != entry["commit"]]
    previous = kept[-1] if kept else None
    return (kept + [entry])[-limit:], previous


def trends(current: dict[str, Any], previous: dict[str, Any] | None) -> dict[str, float | None]:
    """Change of each statistic since *previous* (None where either side lacks it)."""
    if previous is None:
        return dict.fromkeys(current.get("stats", {}))
    before = previous.get("stats", {})
    out: dict[str, float | None] = {}
    for k, v in current.get("stats", {}).items():
        b = before.get(k)
        out[k] = None if b is None or v is None else round(float(v) - float(b), 2)
    return out


# --------------------------------------------------------------------------------------------
# Similarity: TF-IDF always, embeddings when available


WORD = re.compile(r"[a-z]{3,}")
STOP = {"the", "and", "for", "with", "that", "this", "from", "are", "not", "its", "into", "when", "than", "then", "each", "which", "what", "does", "any", "only", "one", "all", "has", "have", "was", "but", "can", "will", "own", "their", "them", "they"}


def words(text: str) -> list[str]:
    text = re.sub(r"([a-z])([A-Z])", r"\1 \2", text).replace("_", " ").lower()
    return [w for w in WORD.findall(text) if w not in STOP]


class Tfidf:
    def __init__(self, docs: list[str]) -> None:
        self.df: Counter[str] = Counter(w for d in docs for w in set(words(d)))
        self.n = max(len(docs), 1)
        self.vectors = [self.vector(d) for d in docs]

    def vector(self, text: str) -> dict[str, float]:
        c = Counter(words(text))
        v = {w: (1 + math.log(k)) * math.log(self.n / (1 + self.df.get(w, 0)) + 1)
             for w, k in c.items()}
        norm = math.sqrt(sum(x * x for x in v.values())) or 1.0
        return {w: x / norm for w, x in v.items()}

    @staticmethod
    def cosine(a: dict[str, float], b: dict[str, float]) -> float:
        if len(a) > len(b):
            a, b = b, a
        return sum(x * b.get(w, 0.0) for w, x in a.items())


def sparse_rows(queries: list[dict[str, float]], docs: list[dict[str, float]]
                ) -> list[list[float]]:
    """Cosine of every query against every document (both unit TF-IDF vectors)."""
    inv: dict[str, list[tuple[int, float]]] = defaultdict(list)
    for j, d in enumerate(docs):
        for w, y in d.items():
            inv[w].append((j, y))
    out = []
    for q in queries:
        row = [0.0] * len(docs)
        for w, x in q.items():
            for j, y in inv.get(w, ()):
                row[j] += x * y
        out.append(row)
    return out


def dense_rows(queries: list[list[float]], docs: list[list[float]]) -> list[list[float]]:
    """Dot product of every query vector with every document vector."""
    try:
        import numpy as np
    except ImportError:  # pure Python: slower, same numbers
        import operator
        return [[sum(map(operator.mul, q, d)) for d in docs] for q in queries]
    return [[float(x) for x in row] for row in np.asarray(queries) @ np.asarray(docs).T]


def zscores(xs: list[float]) -> list[float]:
    if not xs:
        return []
    m = sum(xs) / len(xs)
    s = math.sqrt(sum((x - m) ** 2 for x in xs) / len(xs)) or 1.0
    return [(x - m) / s for x in xs]


# --------------------------------------------------------------------------------------------
# The model


@dataclass
class Inputs:
    """Everything read from disk, git and GitHub; the tests build these by hand."""

    commit: str
    generated: str
    coverage_json: dict[str, Any] | None
    correspondence: dict[str, Any] | None
    claim_files: dict[str, dict[str, Any]]
    decision_records: dict[str, DecisionRecord]
    lean: LeanSources
    python: dict[str, PySource]  # rel path -> source
    all_modules: dict[str, str]  # every module in src/ -> rel path
    tests: list[TestFunction]
    github: dict[str, Any]
    git_prs: dict[int, dict[str, Any]]
    git_issue_commits: dict[int, list[dict[str, str]]]
    scope_groups: list[dict[str, Any]]
    scope_functions: dict[str, dict[str, Any]]
    filecov: dict[str, FileCoverage] | None
    history: list[dict[str, Any]]
    docs_present: dict[str, bool] = field(default_factory=dict)
    coverage_source: str = ""
    dead_code_fallback: list[dict[str, Any]] = field(default_factory=list)


def blob(commit: str, path: str, line: int | None = None) -> str:
    return f"{REPO_URL}/blob/{commit}/{path}" + (f"#L{line}" if line else "")


def build(inp: Inputs, models: Any = None) -> dict[str, Any]:
    corr = inp.correspondence or {}
    p1 = corr.get("part1", {})
    p2 = corr.get("part2", {})
    commit = inp.commit or corr.get("commit", "")

    # -- modules and functions from correspondence part 2 --------------------------------
    modules: list[dict[str, Any]] = []
    functions: dict[str, dict[str, Any]] = {}
    classes: dict[str, dict[str, Any]] = {}
    for m in p2.get("modules", []):
        mod = m["module"]
        fn_names = []
        for f in m.get("functions", []):
            name = f["python"]
            qual = name[len(mod) + 1:]
            fn_names.append(name)
            functions[name] = {
                "name": name, "module": mod, "qualname": qual, "file": m["file"],
                "class": f.get("class"), "line": f.get("line"),
                "mirrored_by": [dict(x, url=blob(commit, x["file"], x.get("line")))
                                for x in f.get("mirrored_by", [])],
                "differential_tests": list(f.get("differential_tests", [])),
                "coverage": f.get("coverage", {"measured": False}),
                "state_reads": f.get("state_reads", []),
                "state_modelled": f.get("state_modelled", []),
                "state_abstracted": f.get("state_abstracted", []),
                "claims": [], "claims_via_class": [], "exercised_by": [],
                "href": function_page(name)}
        for c in m.get("classes", []):
            classes[c["python"]] = dict(c, module=mod)
        modules.append({"module": mod, "file": m["file"], "loc": m.get("loc"),
                        "totals": m.get("totals", {}), "functions": fn_names,
                        "classes": [c["python"] for c in m.get("classes", [])],
                        "href": module_page(mod)})
    module_names = {m["module"] for m in modules}
    members = {f"{m['module']}.{n}" for m in modules
               for n in (inp.python[m["file"]].names if m["file"] in inp.python else ())}
    index = NameIndex(functions=set(functions), classes=set(classes), modules=module_names,
                      all_modules=set(inp.all_modules), members=members)

    # -- spans, sources and branch marks of each function --------------------------------
    sources: dict[str, list[str]] = {}
    for m in modules:
        src = inp.python.get(m["file"])
        if src is not None:
            sources[m["file"]] = src.lines
    spans = _spans(inp, modules)
    oos_fn = _scope_lookup(inp.scope_functions, module_names | set(inp.all_modules))
    for name, f in functions.items():
        span = spans.get(name)
        fc = (inp.filecov or {}).get(f["file"]) if inp.filecov is not None else None
        scope = oos_fn(name)
        f["out_of_scope"] = scope
        if span is None:
            f.update(end=f["line"], body_start=f["line"], marks=[], doc="")
            continue
        first, body, last, inner = span
        f.update(end=last, body_start=body)
        f["marks"] = branch_marks(first, last, body, fc, inner, scope is not None)
        f["mark_counts"] = mark_counts(f["marks"])
        src = inp.python.get(f["file"])
        f["doc"] = (src.docstrings.get(f["qualname"], "") if src else "")
        if fc is not None:
            ran: set[str] = set()
            for n in range(body, last + 1):
                if not any(a <= n <= b for a, b in inner):
                    ran |= fc.contexts.get(n, set())
            f["exercised_by"] = sorted(ran)

    # -- Lean declarations used -----------------------------------------------------------
    lean_blocks: dict[str, dict[str, Any]] = {}

    def lean_block(decl: str, file: str | None, line: int | None) -> dict[str, Any] | None:
        if decl in lean_blocks:
            return lean_blocks[decl]
        d = inp.lean.find(decl, file)
        if file is None or line is None:
            if d is None:
                return None
            file, line = d.file, d.line
        start, lines = inp.lean.block(file, line)
        out = {"decl": decl, "file": file, "line": line, "start": start, "lines": lines,
               "kind": d.kind if d else "", "url": blob(commit, file, line)}
        lean_blocks[decl] = out
        return out

    for f in functions.values():
        for mb in f["mirrored_by"]:
            lean_block(mb["decl"], mb.get("file"), mb.get("line"))

    # -- GitHub ---------------------------------------------------------------------------
    issues = {i["number"]: dict(i, kind="issue", claims=[], prs=[], drs=[], tests=[])
              for i in inp.github.get("issues", [])}
    prs: dict[int, dict[str, Any]] = {}
    for p in inp.github.get("prs", []):
        prs[p["number"]] = dict(p, kind="pr", issues=pr_issue_numbers(p), claims=[])
    for n, p in inp.git_prs.items():  # offline: merge commits name the PR and its branch
        if n not in prs:
            prs[n] = dict(p, kind="pr", title=p.get("headRefName", ""), state="MERGED",
                          url=f"{REPO_URL}/pull/{n}", issues=pr_issue_numbers(p), claims=[])
    known: set[int] | None = set(issues) | set(prs) if (issues or prs) else None
    for p in prs.values():
        p["issues"] = [i for i in p["issues"] if i in issues or known is None]
        for i in p["issues"]:
            if i in issues:
                issues[i]["prs"].append(p["number"])

    # -- tests ----------------------------------------------------------------------------
    tests: dict[str, dict[str, Any]] = {}
    for tf in inp.tests:
        tests[tf.id] = {"id": tf.id, "file": tf.file, "name": tf.name, "line": tf.line,
                        "claims": tf.claims, "issues": issue_refs(" ".join(
                            f"#{n}" for n in tf.issues), known),
                        "mirrors": tf.mirrors, "xfail": tf.xfail,
                        "differential": tf.differential,
                        "url": blob(commit, tf.file, tf.line)}
    short_test = {f"{t['file'].rsplit('/', 1)[-1]}::{t['name']}": tid
                  for tid, t in tests.items()}

    def test_id(ref: str) -> str:
        return short_test.get(ref, ref)

    for f in functions.values():
        f["differential_tests"] = [test_id(t) for t in f["differential_tests"]]
        f["exercised_by"] = [test_id(t) if t != HYPOTHESIS else t for t in f["exercised_by"]]

    # -- claims ---------------------------------------------------------------------------
    corr_claims = {c["id"]: c for d in p1.get("drs", []) for c in d.get("claims", [])}
    cov_claims = {c["id"]: c for c in (inp.coverage_json or {}).get("claims", [])}
    # Bridges (`@[py_refines]`): the translated function proved to compute what its mirror does.
    for row in (inp.coverage_json or {}).get("python", []):
        if row.get("bridged") and row["python"] in functions:
            functions[row["python"]]["bridged_by"] = list(row["bridged"])
    claims: dict[str, dict[str, Any]] = {}
    tests_by_claim: dict[str, list[str]] = defaultdict(list)
    for tid, t in tests.items():
        for cid in t["claims"]:
            tests_by_claim[cid].append(tid)
    scope_group = {cid: g["name"] for g in inp.scope_groups for cid in g["claims"]}
    theorems: dict[str, dict[str, Any]] = {}
    order: list[str] = []
    for dr, cf in inp.claim_files.items():
        for raw in cf["claims"]:
            cid = raw.get("id", "")
            if not cid:
                continue
            order.append(cid)
            cc, vc = corr_claims.get(cid, {}), cov_claims.get(cid, {})
            status = cc.get("status") or vc.get("status") or (
                "out-of-scope" if raw.get("scope") == "out-of-scope" else "unmodelled")
            ths = []
            for t in cc.get("theorems", []):
                ths.append({"decl": t["decl"], "file": t.get("file"), "line": t.get("line"),
                            "axioms": t.get("axioms", [])})
            def decl_of(x: object) -> str:
                # `refuted_by` entries may be {"decl", "issue"} objects or bare names.
                return x["decl"] if isinstance(x, dict) else str(x)
            if not ths:
                for decl in [decl_of(x) for x in list(vc.get("proved_by", [])) + list(vc.get("refuted_by", []))]:
                    d = inp.lean.find(decl)
                    ths.append({"decl": decl, "file": d.file if d else None,
                                "line": d.line if d else None, "axioms": []})
            refuted = {decl_of(x) for x in vc.get("refuted_by", [])}
            for t in ths:
                t["role"] = "refutes" if t["decl"] in refuted or status == "refuted" \
                    else "proves"
                if t["file"] and t["line"]:
                    t["statement"] = inp.lean.statement(t["file"], t["line"])
                    t["doc"] = inp.lean.docstring(t["file"], t["line"])
                    t["url"] = blob(commit, t["file"], t["line"])
                else:
                    t.update(statement="", doc="", url=None)
                th = theorems.setdefault(t["decl"], {k: t.get(k) for k in (
                    "decl", "file", "line", "statement", "doc", "url", "axioms")} | {
                        "claims": []})
                th["claims"].append(cid)
            python = list(cc.get("python") or vc.get("python") or raw.get("python") or [])
            resolved = [resolve_python(p, index) for p in python]
            for r in resolved:
                if not r["href"] and r["module"] in inp.all_modules:
                    r["url"] = blob(commit, inp.all_modules[r["module"]])
            diff = [test_id(t) for t in cc.get("differential_tests", [])]
            linked = list(dict.fromkeys(diff + tests_by_claim.get(cid, [])))
            text = " ".join([raw.get("quote", ""), raw.get("reason", "")]
                            + [t.get("doc", "") for t in ths])
            refs = set(issue_refs(text, known))
            for tid in linked:
                refs |= set(tests.get(tid, {}).get("issues", []))
            claims[cid] = {
                "id": cid, "dr": dr, "kind": raw.get("kind") or cc.get("kind", ""),
                "status": status, "scope": raw.get("scope", cc.get("scope", "")),
                "quote": raw.get("quote", cc.get("quote", "")),
                "reason": raw.get("reason", cc.get("reason", "")),
                "theorems": ths, "python": resolved, "tests": linked,
                "issues": sorted(i for i in refs if i in issues or known is None),
                "prs": sorted(i for i in refs if i in prs),
                "scope_group": scope_group.get(cid), "suggestions": {}}

    # claim -> functions, and functions -> claims
    for cid, c in claims.items():
        for p in c["python"]:
            if p["kind"] == "function":
                functions[p["name"]]["claims"].append(cid)
            elif p["kind"] == "class":
                for fname in (n for n in functions if n.startswith(p["name"] + ".")):
                    functions[fname]["claims_via_class"].append(cid)
    # issues and PRs -> claims
    for cid, c in claims.items():
        for n in c["issues"]:
            if n in issues:
                issues[n]["claims"].append(cid)
        for n in c["prs"]:
            prs[n]["claims"].append(cid)
        for n in c["issues"]:
            for pn in issues.get(n, {}).get("prs", []):
                if cid not in prs[pn]["claims"]:
                    prs[pn]["claims"].append(cid)
    for tid, t in tests.items():
        for n in t["issues"]:
            if n in issues:
                issues[n]["tests"].append(tid)

    # -- Decision Records -----------------------------------------------------------------
    corr_drs = {d["dr"]: d for d in p1.get("drs", [])}
    flags = p1.get("flags", {})
    no_theorem = set(flags.get("no_theorem", []))
    oos_no_reason = set(flags.get("out_of_scope_without_reason", []))
    drs: list[dict[str, Any]] = []
    for dr, cf in inp.claim_files.items():
        ids = [c["id"] for c in cf["claims"] if c.get("id") in claims]
        counts = Counter(claims[i]["status"] for i in ids)
        in_scope = sum(v for k, v in counts.items() if k != "out-of-scope")
        settled = counts["proved"] + counts["refuted"]
        md = inp.decision_records.get(dr)
        dflags = []
        for i in ids:
            if i in no_theorem:
                dflags.append({"claim": i, "flag": "in scope, no theorem"})
            if i in oos_no_reason:
                dflags.append({"claim": i, "flag": "out of scope without a reason"})
            for p in claims[i]["python"]:
                if p["kind"] != "unresolved" or claims[i]["status"] == "out-of-scope":
                    continue
                if p["module"] is None:
                    dflags.append({"claim": i, "flag": f"names {p['name']}, which is not "
                                   "in src/"})
                elif p["module"] in module_names:
                    dflags.append({"claim": i, "flag": f"names {p['name']}, which "
                                   f"{p['module']} does not define"})
        drs.append({
            "id": dr, "title": cf.get("title") or corr_drs.get(dr, {}).get("title", ""),
            "status": (md.status if md else "") or cf.get("status", ""),
            "date": md.date if md else "", "file": cf.get("file", ""),
            "url": blob(commit, cf["file"]) if cf.get("file") else None,
            "claims_url": blob(commit, cf.get("toml", "")),
            "claims": ids, "counts": {s: counts.get(s, 0) for s in STATUSES},
            "in_scope": in_scope,
            "settled_pct": round(100 * settled / in_scope, 1) if in_scope else None,
            "issues": [n for n in (md.issues if md else []) if known is None or n in known],
            "amendments": md.amendments if md else 0, "flags": dflags,
            "href": dr_page(dr)})
        if md:
            for n in md.issues:
                if n in issues:
                    issues[n]["drs"].append(dr)

    # -- modules: per-module orphans and strict gaps --------------------------------------
    strict = corr.get("strict") or {}
    gaps = strict.get("gaps", {}) if isinstance(strict, dict) else {}
    for m in modules:
        fns = [functions[n] for n in m["functions"]]
        m["unclaimed"] = [f["name"] for f in fns if not f["claims"]
                          and not f["claims_via_class"] and not f["out_of_scope"]]
        m["unmirrored"] = [f["name"] for f in fns if not f["mirrored_by"]
                           and not f["out_of_scope"]]
        m["mirrored_untested"] = [f["name"] for f in fns if f["mirrored_by"]
                                  and not f["differential_tests"]]
        m["class_state"] = [_class_row(classes[c], commit) for c in m["classes"]]
        m["lean_only"] = sorted({lo for c in m["class_state"] for lo in c["lean_only"]})
        m["gaps"] = gaps.get(m["module"], {}) if isinstance(gaps, dict) else {}
        m["drs"] = sorted({claims[c]["dr"] for f in fns
                           for c in f["claims"] + f["claims_via_class"]})
        m["out_of_scope"] = oos_fn(m["module"])

    # -- dead code ------------------------------------------------------------------------
    dead = list(strict.get("dead_code", [])) if isinstance(strict, dict) and \
        "dead_code" in strict else list(inp.dead_code_fallback)
    dead_source = "strict" if isinstance(strict, dict) and "dead_code" in strict \
        else "pragma"

    # -- summary, tiles, history ----------------------------------------------------------
    t2 = p2.get("totals", {})
    status_counts = Counter(c["status"] for c in claims.values())
    br = t2.get("branches") or {}
    stats: dict[str, float | None] = {
        "proved": status_counts.get("proved", 0),
        "refuted": status_counts.get("refuted", 0),
        "unmodelled": status_counts.get("unmodelled", 0),
        "out_of_scope": status_counts.get("out-of-scope", 0),
        "functions_mirrored": t2.get("functions_mirrored"),
        "mirrors_diff_tested": t2.get("mirrors_diff_tested"),
        "branch_pct": round(100 * br["hit"] / br["total"], 1) if br.get("total") else None,
        "state_fields": t2.get("state_fields_modelled"),
        "dead_code": len(dead),
        "bridges": (inp.coverage_json or {}).get("summary", {}).get("bridges"),
        "claims_on_extracted": (inp.coverage_json or {}).get("summary", {}).get("claims_on_extracted"),
    }
    cov_sum = (inp.coverage_json or {}).get("summary", {})
    entry = history_entry(commit, inp.generated, stats)
    history, previous = update_history(inp.history, entry)
    delta = trends(entry, previous)
    in_scope_total = sum(v for k, v in status_counts.items() if k != "out-of-scope")
    tiles = [
        _tile("proved", "Claims proved", stats, delta, history, "up",
              total=in_scope_total, href="dr/index.html"),
        _tile("refuted", "Claims refuted", stats, delta, history, "flat",
              total=in_scope_total, href="dr/index.html#refuted"),
        _tile("unmodelled", "Unmodelled", stats, delta, history, "down",
              total=in_scope_total, href="dr/index.html#unmodelled"),
        _tile("out_of_scope", "Out of scope", stats, delta, history, "down",
              total=len(claims), href="scope.html"),
        _tile("functions_mirrored", "Functions mirrored", stats, delta, history, "up",
              total=t2.get("functions"), href="corr/index.html"),
        _tile("mirrors_diff_tested", "Mirrors with differential tests", stats, delta,
              history, "up", total=t2.get("functions_mirrored"), href="corr/index.html"),
        _tile("branch_pct", "Branch coverage", stats, delta, history, "up", unit="%",
              detail=f"{br.get('hit', 0)}/{br.get('total', 0)} arcs in mirrored modules",
              href="corr/index.html"),
        _tile("state_fields", "State fields modelled", stats, delta, history, "up",
              total=t2.get("state_fields"), href="corr/index.html#state"),
        _tile("bridges", "Mirrors bridged to the translation", stats, delta, history, "up",
              total=cov_sum.get("bridgeable"), href="extract/index.html#bridges"),
        _tile("claims_on_extracted", "Claims holding of the translated Python", stats, delta,
              history, "up", total=cov_sum.get("claims_proved"), href="extract/index.html#bridges"),
        _tile("dead_code", "Dead-code candidates", stats, delta, history, "down",
              detail="from the strict gate" if dead_source == "strict"
              else "`# pragma: no cover` lines inside functions",
              href="corr/index.html#dead"),
    ]

    # -- correlation: graph, matrix, missing links ----------------------------------------
    graph = _graph(drs, claims, theorems, functions, tests, issues, prs)
    matrix = _matrix(drs, claims, functions, modules)
    missing = _missing(claims, functions, tests, models)
    related = _related_claims(claims, models)
    for cid, rel in related.items():
        claims[cid]["suggestions"]["related"] = rel

    # -- weakest spots --------------------------------------------------------------------
    weakest = {
        "modules": corr.get("weakest", [])[:5],
        "drs": sorted((d for d in drs if d["settled_pct"] is not None
                       and d["settled_pct"] < 100),
                      key=lambda d: (d["settled_pct"], d["id"]))[:5],
        "unmodelled": [cid for cid in order if claims[cid]["status"] == "unmodelled"][:10],
        "untested_mirrors": sorted(
            (f for f in functions.values() if f["mirrored_by"] and not f["differential_tests"]
             and f["coverage"].get("branches", {}).get("total")),
            key=lambda f: -f["coverage"]["branches"]["total"])[:5],
    }
    weakest["untested_mirrors"] = [f["name"] for f in weakest["untested_mirrors"]]

    # -- scope ----------------------------------------------------------------------------
    oos_claims = [cid for cid in order if claims[cid]["status"] == "out-of-scope"]
    groups = []
    for g in inp.scope_groups:
        ids = [c for c in g["claims"] if c in claims]
        groups.append(dict(g, claims=ids))
    grouped = {c for g in groups for c in g["claims"]}
    scope = {
        "groups": groups,
        "ungrouped": [c for c in oos_claims if c not in grouped],
        "functions": [{"name": k, **v} for k, v in sorted(inp.scope_functions.items())],
        "unmirrored_modules": p2.get("unmirrored_modules", []),
        "has_scope_md": bool(inp.scope_groups),
        "has_scope_file": bool(inp.scope_functions),
    }

    return {
        "meta": {
            "commit": commit, "short": commit[:12], "generated": inp.generated,
            "repo": REPO_URL, "correspondence_commit": corr.get("commit", ""),
            "inputs": inp.docs_present, "coverage_source": inp.coverage_source,
            "github_fetched": inp.github.get("fetched", 0),
            "github_source": inp.github.get("source", ""),
            "models": {"enabled": bool(models and models.enabled),
                       "calls": getattr(models, "calls", 0),
                       "cached": getattr(models, "hits", 0),
                       "failed": getattr(models, "failed", None)},
            "dead_code_source": dead_source,
        },
        "summary": {"tiles": tiles, "totals2": t2, "totals1": p1.get("totals", {}),
                    "flags": flags, "claims": len(claims),
                    "in_scope": in_scope_total},
        "history": history,
        "drs": drs, "claims": claims, "claim_order": order, "theorems": theorems,
        "modules": modules, "functions": functions, "classes": classes,
        "sources": sources, "lean_blocks": lean_blocks, "tests": tests,
        "issues": {str(k): v for k, v in sorted(issues.items())},
        "prs": {str(k): v for k, v in sorted(prs.items())},
        "issue_commits": {str(k): v[:5] for k, v in inp.git_issue_commits.items()
                          if k in issues or k in prs},
        "graph": graph, "matrix": matrix, "missing": missing, "weakest": weakest,
        "scope": scope, "dead_code": dead, "strict": {
            k: v for k, v in strict.items() if k != "gaps"} if isinstance(strict, dict)
        else {},
        "unmirrored_modules": p2.get("unmirrored_modules", []),
    }


def _tile(key: str, label: str, stats: dict[str, float | None], delta: dict[str, Any],
          history: list[dict[str, Any]], good: str, total: Any = None, unit: str = "",
          detail: str = "", href: str = "") -> dict[str, Any]:
    series = [h["stats"].get(key) for h in history if h.get("stats", {}).get(key) is not None]
    return {"key": key, "label": label, "value": stats.get(key), "total": total,
            "unit": unit, "delta": delta.get(key), "good": good, "series": series[-20:],
            "detail": detail, "href": href}


def _class_row(c: dict[str, Any], commit: str) -> dict[str, Any]:
    return {"python": c["python"], "line": c.get("line"), "mirrored": c.get("mirrored"),
            "fields": c.get("fields", []),
            "structures": [dict(s, url=blob(commit, s["file"], s.get("line")))
                           for s in c.get("lean_structures", [])],
            "modelled": c.get("modelled", []), "abstracted": c.get("abstracted", []),
            "lean_only": c.get("lean_only", [])}


def _spans(inp: Inputs, modules: list[dict[str, Any]]
           ) -> dict[str, tuple[int, int, int, list[tuple[int, int]]]]:
    """full name -> (def line, first body line, last line, nested reported ranges)."""
    import ast

    out: dict[str, tuple[int, int, int, list[tuple[int, int]]]] = {}
    for m in modules:
        src = inp.python.get(m["file"])
        if src is None:
            continue
        try:
            tree = ast.parse("\n".join(src.lines))
        except SyntaxError:
            continue
        found: list[tuple[str, int, int, int]] = []
        for qual, node in function_nodes(tree.body):
            b = node.body
            start = b[1].lineno if (len(b) > 1 and isinstance(b[0], ast.Expr)
                                    and isinstance(b[0].value, ast.Constant)
                                    and isinstance(b[0].value.value, str)) else b[0].lineno
            first = min([d.lineno for d in node.decorator_list] + [node.lineno])
            found.append((qual, first, start, node.end_lineno or node.lineno))
        for qual, first, start, end in found:
            inner = [(f, e) for q, f, _s, e in found if q != qual and first < f <= end]
            out[f"{m['module']}.{qual}"] = (first, start, end, inner)
    return out


def _scope_lookup(entries: dict[str, dict[str, Any]], modules: set[str]
                  ) -> Callable[[str], dict[str, Any] | None]:
    def find(name: str) -> dict[str, Any] | None:
        if name in entries:
            return entries[name]
        best = None
        for m in modules:
            if name.startswith(m + ".") and m in entries and (best is None or len(m) > len(best)):
                best = m
        return entries[best] if best else None
    return find


# --------------------------------------------------------------------------------------------
# Correlation


def _graph(drs: list[dict[str, Any]], claims: dict[str, dict[str, Any]],
           theorems: dict[str, dict[str, Any]], functions: dict[str, dict[str, Any]],
           tests: dict[str, dict[str, Any]], issues: dict[int, dict[str, Any]],
           prs: dict[int, dict[str, Any]]) -> dict[str, Any]:
    """Nodes [id, type, label, href, status] and edges [source, target, type]; ids are
    prefixed by type so the page can tell them apart."""
    nodes: dict[str, list[Any]] = {}
    edges: list[list[str]] = []

    def node(nid: str, typ: str, label: str, href: str | None, status: str = "") -> str:
        nodes.setdefault(nid, [nid, typ, label, href or "", status])
        return nid

    for d in drs:
        node("dr:" + d["id"], "dr", d["id"], d["href"])
        for cid in d["claims"]:
            c = claims[cid]
            node("claim:" + cid, "claim", cid, d["href"] + "#" + slug(cid), c["status"])
            edges.append(["dr:" + d["id"], "claim:" + cid, "has"])
            for t in c["theorems"]:
                node("lean:" + t["decl"], "theorem", t["decl"].rsplit(".", 1)[-1],
                     t.get("url"), t["role"])
                edges.append(["claim:" + cid, "lean:" + t["decl"], t["role"]])
            for p in c["python"]:
                if p["kind"] == "function":
                    edges.append(["claim:" + cid, "py:" + p["name"], "names"])
            for n in c["issues"]:
                if n in issues:
                    edges.append(["issue:" + str(n), "claim:" + cid, "about"])
    for name, f in functions.items():
        linked = f["claims"] or f["mirrored_by"] or f["differential_tests"]
        if not linked:
            continue
        node("py:" + name, "function", f["qualname"], f["href"],
             "mirrored" if f["mirrored_by"] else "")
        for mb in f["mirrored_by"]:
            node("lean:" + mb["decl"], "mirror", mb["decl"].rsplit(".", 1)[-1], mb.get("url"))
            edges.append(["py:" + name, "lean:" + mb["decl"], "mirrored by"])
        for tid in f["differential_tests"]:
            t = tests.get(tid)
            node("test:" + tid, "test", tid.rsplit("::", 1)[-1], t["url"] if t else None)
            edges.append(["test:" + tid, "py:" + name, "checks"])
            for mb in f["mirrored_by"]:
                edges.append(["test:" + tid, "lean:" + mb["decl"], "checks"])
    for n, i in issues.items():
        if i["claims"] or i["prs"]:
            node("issue:" + str(n), "issue", f"#{n}", i.get("url"), i.get("state", "").lower())
    for n, p in prs.items():
        if p["issues"] or p["claims"]:
            node("pr:" + str(n), "pr", f"PR #{n}", p.get("url"), p.get("state", "").lower())
            for i in p["issues"]:
                if "issue:" + str(i) in nodes:
                    edges.append(["pr:" + str(n), "issue:" + str(i), "fixes"])
    # theorem nodes that are also mirrors keep the theorem type
    edges = [e for e in edges if e[0] in nodes and e[1] in nodes]
    seen = set()
    uniq = []
    for e in edges:
        k = (e[0], e[1])
        if k not in seen:
            seen.add(k)
            uniq.append(e)
    return {"nodes": list(nodes.values()), "edges": uniq}


def _matrix(drs: list[dict[str, Any]], claims: dict[str, dict[str, Any]],
            functions: dict[str, dict[str, Any]], modules: list[dict[str, Any]]
            ) -> dict[str, Any]:
    """DR x module: the claims of the DR that name a function or class of the module, how
    many are settled, and the branch coverage of the functions they name."""
    cells: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for d in drs:
        for cid in d["claims"]:
            c = claims[cid]
            for p in c["python"]:
                mod = p.get("module")
                if not mod or p["kind"] == "unresolved":
                    continue
                cell = cells[d["id"]].setdefault(mod, {"claims": [], "settled": 0,
                                                       "fns": set()})
                if cid not in cell["claims"]:
                    cell["claims"].append(cid)
                    cell["settled"] += c["status"] in ("proved", "refuted")
                if p["kind"] == "function":
                    cell["fns"].add(p["name"])
                elif p["kind"] == "class":
                    cell["fns"] |= {n for n in functions if n.startswith(p["name"] + ".")}
    out_cells: dict[str, dict[str, dict[str, Any]]] = {}
    for dr, row in cells.items():
        for mod, cell in row.items():
            hit = total = 0
            for fn in cell["fns"]:
                b = functions.get(fn, {}).get("coverage", {}).get("branches")
                if b:
                    hit += b["hit"]
                    total += b["total"]
            out_cells.setdefault(dr, {})[mod] = {
                "claims": cell["claims"], "settled": cell["settled"],
                "functions": len(cell["fns"]), "b_hit": hit, "b_total": total}
    cols = sorted({m for row in out_cells.values() for m in row},
                  key=lambda m: (-sum(1 for r in out_cells.values() if m in r), m))
    rows = [d["id"] for d in drs if d["id"] in out_cells]
    known = {m["module"] for m in modules}
    return {"rows": rows, "cols": cols, "cells": out_cells,
            "mirrored": [c for c in cols if c in known]}


def function_text(f: dict[str, Any]) -> str:
    """What a function is about, for matching against claim quotes: its name in words,
    the first paragraph of its docstring."""
    name = re.sub(r"([a-z])([A-Z])", r"\1 \2", f["qualname"]).replace("_", " ")
    doc = (f.get("doc") or "").split("\n\n")[0]
    return f"{name.replace('.', ' ')}. {doc}"[:600]


def _missing(claims: dict[str, dict[str, Any]], functions: dict[str, dict[str, Any]],
             tests: dict[str, dict[str, Any]], models: Any) -> dict[str, Any]:
    named = {n for n, f in functions.items() if f["claims"] or f["claims_via_class"]}
    candidates = [n for n, f in functions.items()
                  if n not in named and not f["out_of_scope"]
                  and not f["qualname"].rsplit(".", 1)[-1].startswith("__")]
    live = [cid for cid, c in claims.items() if c["status"] != "out-of-scope" and c["quote"]]
    fn_texts = [function_text(functions[n]) for n in candidates]
    method = "tf-idf"
    semantic: list[dict[str, Any]] = []
    if candidates and live:
        tf = Tfidf(fn_texts + [claims[c]["quote"] for c in live])
        fvec = tf.vectors[:len(candidates)]
        f_emb = c_emb = None
        if models is not None:
            f_emb = models.embed(fn_texts, "title: none | text: ")
            c_emb = models.embed([claims[c]["quote"] for c in live],
                                 "task: code retrieval | query: ")
            if all(v is not None for v in f_emb) and all(v is not None for v in c_emb):
                method = "tf-idf + embeddinggemma-2"
            else:
                f_emb = c_emb = None
        lex_rows = sparse_rows(tf.vectors[len(candidates):], fvec)
        emb_rows = dense_rows([v for v in c_emb if v is not None],
                              [v for v in f_emb if v is not None]) \
            if f_emb is not None and c_emb is not None else None
        for ci, cid in enumerate(live):
            lex = lex_rows[ci]
            score = zscores(lex)
            emb = emb_rows[ci] if emb_rows is not None else None
            if emb is not None:
                score = [a + b for a, b in zip(score, zscores(emb), strict=True)]
            best = max(range(len(candidates)), key=lambda i: score[i])
            # rank within a claim by the z-scores; compare across claims by raw similarity
            raw = lex[best] + (emb[best] if emb is not None else 0.0)
            if lex[best] < 0.2 and (emb is None or emb[best] < 0.55):
                continue
            row = {"claim": cid, "function": candidates[best], "score": round(raw, 3),
                   "lexical": round(lex[best], 3)}
            if emb is not None:
                row["embedding"] = round(emb[best], 3)
            semantic.append(row)
        semantic.sort(key=lambda s: -s["score"])
        semantic = semantic[:120]
        if models is not None:
            for s in semantic:
                f = functions[s["function"]]
                ans = models.decide(
                    f"Rule: {claims[s['claim']]['quote']}\n\nPython function "
                    f"{s['function']}:\n{function_text(f)}",
                    "Does this function implement or enforce the rule?",
                    {"yes": "It implements or enforces the rule",
                     "no": "It is unrelated to the rule"})
                if ans is not None:
                    s["d3_yes"] = ans.get("probabilities", {}).get("yes")
    unclaimed: dict[str, list[str]] = defaultdict(list)
    for n, f in functions.items():
        if n not in named and not f["out_of_scope"]:
            unclaimed[f["module"]].append(n)
    exercised = []
    for n, f in functions.items():
        if f["mirrored_by"] or f["out_of_scope"] or not f["exercised_by"]:
            continue
        exercised.append({"function": n, "tests": f["exercised_by"]})
    return {"semantic": semantic, "method": method, "unclaimed": dict(unclaimed),
            "unclaimed_total": sum(len(v) for v in unclaimed.values()),
            "exercised_unmirrored": exercised}


def _related_claims(claims: dict[str, dict[str, Any]], models: Any
                    ) -> dict[str, list[dict[str, Any]]]:
    """For each claim, up to three claims of other DRs that read alike (a suggestion)."""
    ids = [cid for cid, c in claims.items() if c["quote"]]
    texts = [claims[c]["quote"] for c in ids]
    tf = Tfidf(texts)
    emb = models.embed(texts, "task: sentence similarity | query: ") if models else None
    use_emb = emb is not None and all(v is not None for v in emb)
    lex_rows = sparse_rows(tf.vectors, tf.vectors)
    emb_rows = dense_rows([v or [] for v in emb or []], [v or [] for v in emb or []]) \
        if use_emb else None
    out: dict[str, list[dict[str, Any]]] = {}
    for i, cid in enumerate(ids):
        dr = claims[cid]["dr"]
        others = [j for j in range(len(ids)) if j != i and claims[ids[j]]["dr"] != dr]
        if emb_rows is not None:
            # embeddings of short sentences all sit near 0.85: keep only neighbours that
            # stand out from this claim's own distribution
            z = dict(zip(others, zscores([emb_rows[i][j] for j in others]), strict=True))
            picks = [(emb_rows[i][j] + lex_rows[i][j], j) for j in others if z[j] >= 3.5]
        else:
            picks = [(lex_rows[i][j], j) for j in others if lex_rows[i][j] >= 0.45]
        picks.sort(reverse=True)
        if picks:
            out[cid] = [{"claim": ids[j], "score": round(sc, 2)} for sc, j in picks[:3]]
    return out


def claim_ids_in(text: str) -> list[str]:
    return sorted(set(CLAIM_ID.findall(text)))
