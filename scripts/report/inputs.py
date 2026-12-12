"""Read the inputs that already exist. Nothing here recomputes what those files hold.

Every reader tolerates a missing file: the report says what it could not read instead of
failing. The only inputs that must exist are the claim files under spec/claims.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import re
import subprocess
import sys
import time
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from types import ModuleType
from typing import Any

REPO_URL = "https://github.com/nitheesh-me/autose"
GH_REPO = "nitheesh-me/autose"
CLAIM_ID = re.compile(r"\b(DR-\d{3}\.c\d+|CODE\.[a-z0-9][a-z0-9-]*[a-z0-9])\b")
ISSUE_REF = re.compile(r"(?:nitheesh-me/autose)?#(\d{1,4})\b")


def load_correspondence(root: Path) -> ModuleType | None:
    """scripts/correspondence.py as a module, for its parsers. None when it is absent."""
    path = root / "scripts" / "correspondence.py"
    if not path.exists():
        return None
    if "correspondence" in sys.modules and getattr(
            sys.modules["correspondence"], "__file__", None) == str(path):
        return sys.modules["correspondence"]
    spec = importlib.util.spec_from_file_location("correspondence", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules["correspondence"] = module
    spec.loader.exec_module(module)
    return module


def read_json(path: Path) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def read_text(path: Path) -> str | None:
    try:
        return path.read_text(encoding="utf-8")
    except OSError:
        return None


# --------------------------------------------------------------------------------------------
# Claims and Decision Records


def load_claim_files(root: Path) -> dict[str, dict[str, Any]]:
    """spec/claims/*.toml, by DR id: title, file, status and the claims as written."""
    out: dict[str, dict[str, Any]] = {}
    for path in sorted((root / "spec" / "claims").glob("*.toml")):
        try:
            doc = tomllib.loads(path.read_text(encoding="utf-8"))
        except (OSError, tomllib.TOMLDecodeError):
            continue
        dr = str(doc.get("dr") or path.stem)
        out[dr] = {"dr": dr, "title": doc.get("title", ""), "file": doc.get("file", ""),
                   "status": doc.get("status", ""), "claims": list(doc.get("claim", [])),
                   "toml": str(path.relative_to(root))}
    return out


@dataclass
class DecisionRecord:
    dr: str
    path: str
    title: str
    status: str
    date: str
    issues: list[int]
    amendments: int


def load_decision_records(root: Path, files: dict[str, str]) -> dict[str, DecisionRecord]:
    """The Markdown file of each DR named by a claim file: its heading, status, the issue and
    PR numbers it mentions, and how many amendments it carries."""
    out: dict[str, DecisionRecord] = {}
    for dr, rel in files.items():
        text = read_text(root / rel) if rel else None
        if text is None:
            continue
        title = ""
        for line in text.splitlines():
            if line.startswith("# "):
                title = line[2:].split(":", 1)[-1].strip() if line[2:].startswith(dr) \
                    else line[2:].strip()
                break
        status = _field(text, "Status")
        date = _field(text, "Date")
        issues = sorted({int(n) for n in ISSUE_REF.findall(text)})
        amendments = len(re.findall(r"\*\*Amended", text))
        out[dr] = DecisionRecord(dr, rel, title, status, date, issues, amendments)
    return out


def _field(text: str, name: str) -> str:
    m = re.search(rf"\*\*{name}:\*\*\s*(.+)", text)
    return re.sub(r"\*\*|`", "", m.group(1)).strip() if m else ""


# --------------------------------------------------------------------------------------------
# Lean


LEAN_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|opaque|class|example)\s+"
    r"([^\s:({\[]+)")
NAMESPACE = re.compile(r"^\s*(namespace|end|section)\b\s*([\w.]*)")


@dataclass
class LeanDecl:
    name: str  # fully qualified, as far as `namespace` blocks say
    short: str
    kind: str
    file: str
    line: int


@dataclass
class LeanSources:
    """Every .lean file under spec/AutoSEModel (and spec/*.lean), as lines, with an index of
    declarations by full and short name."""

    files: dict[str, list[str]] = field(default_factory=dict)
    decls: dict[str, LeanDecl] = field(default_factory=dict)
    by_short: dict[str, list[LeanDecl]] = field(default_factory=dict)
    starts: dict[str, list[int]] = field(default_factory=dict)  # file -> decl lines

    @classmethod
    def load(cls, root: Path) -> LeanSources:
        out = cls()
        spec = root / "spec"
        paths = sorted((spec / "AutoSEModel").rglob("*.lean")) if spec.exists() else []
        for p in paths:
            rel = str(p.relative_to(root))
            lines = p.read_text(encoding="utf-8").splitlines()
            out.files[rel] = lines
            out._index(rel, lines)
        return out

    def _index(self, rel: str, lines: list[str]) -> None:
        stack: list[tuple[str, str]] = []  # (kind, name)
        starts: list[int] = []
        for i, line in enumerate(lines, 1):
            ns = NAMESPACE.match(line)
            if ns and not line.startswith(" "):
                kind, name = ns.group(1), ns.group(2)
                if kind in ("namespace", "section"):
                    stack.append((kind, name))
                elif stack:
                    stack.pop()
                continue
            m = LEAN_DECL.match(line)
            if not m:
                continue
            starts.append(i)
            kind, name = m.group(1), m.group(2)
            prefix = ".".join(n for k, n in stack if k == "namespace" and n)
            full = name if name.startswith("AutoSE") or not prefix else f"{prefix}.{name}"
            decl = LeanDecl(full, full.rsplit(".", 1)[-1], kind, rel, i)
            self.decls.setdefault(full, decl)
            self.by_short.setdefault(decl.short, []).append(decl)
        self.starts[rel] = starts

    def find(self, name: str, file: str | None = None) -> LeanDecl | None:
        """A declaration by full name, falling back to its last component (and file)."""
        if name in self.decls:
            return self.decls[name]
        short = name.rsplit(".", 1)[-1]
        cands = self.by_short.get(short, [])
        if file:
            cands = [d for d in cands if d.file == file] or cands
        tail = [d for d in cands if name.endswith(d.name) or d.name.endswith(name)]
        found = tail or cands
        return found[0] if found else None

    def block(self, file: str, line: int, limit: int = 80) -> tuple[int, list[str]]:
        """The declaration at *file*:*line*, its docstring included: (first line, lines)."""
        lines = self.files.get(file)
        if not lines or not 1 <= line <= len(lines):
            return line, []
        start = line
        j = line - 2
        while j >= 0 and lines[j].strip().startswith("@["):
            j -= 1
        if j >= 0 and lines[j].rstrip().endswith("-/"):
            k = j
            while k >= 0 and "/-" not in lines[k]:
                k -= 1
            if k >= 0 and lines[k].lstrip().startswith("/--"):
                start = k + 1
        nxt = next((s for s in self.starts.get(file, []) if s > line), len(lines) + 1)
        end = nxt - 1
        # stop before the next declaration's docstring or a section marker
        k = line
        while k < end:
            stripped = lines[k].strip()
            if lines[k] and not lines[k][0].isspace() and (
                    stripped.startswith(("/--", "/-!", "namespace", "end ", "section",
                                         "open ", "variable", "#")) or stripped == "end"):
                end = k
                break
            k += 1
        while end > line and not lines[end - 1].strip():
            end -= 1
        end = min(end, start + limit - 1)
        return start, lines[start - 1:end]

    def statement(self, file: str, line: int) -> str:
        """The statement of the theorem at *file*:*line*: from the keyword to the `:=` that
        starts its proof (a `let x := v` or `have h := p` inside the statement is skipped)."""
        lines = self.files.get(file)
        if not lines or not 1 <= line <= len(lines):
            return ""
        out: list[str] = []
        for raw in lines[line - 1:line + 40]:
            if out and raw and not raw[0].isspace():
                break
            cut = proof_start(raw)
            if cut is not None:
                head = raw[:cut].rstrip()
                if head.strip():
                    out.append(head)
                break
            out.append(raw.rstrip())
        return "\n".join(out).strip()

    def docstring(self, file: str, line: int) -> str:
        start, block = self.block(file, line, limit=200)
        if start >= line:
            return ""
        doc = "\n".join(block[:line - start])
        return re.sub(r"^/--\s*|\s*-/\s*$", "", doc.strip()).strip()


BINDING = re.compile(r"\b(?:let|have)\s+[^:=]*(?::[^=][^:=]*)?$")


def proof_start(line: str) -> int | None:
    """Column of the `:=` that begins a theorem's proof on *line*, if any: the first `:=`
    not closing a `let`/`have` binding written on the same line."""
    for m in re.finditer(r":=", line):
        if not BINDING.search(line[:m.start()]):
            return m.start()
    return None


# --------------------------------------------------------------------------------------------
# Python sources and tests


FunctionNode = ast.FunctionDef | ast.AsyncFunctionDef


def function_nodes(body: list[ast.stmt], prefix: str = "") -> list[tuple[str, FunctionNode]]:
    """Top-level functions and (nested) class methods with their qualified names; a function
    nested in a function belongs to the outer one, as correspondence.py counts them."""
    out: list[tuple[str, FunctionNode]] = []
    for node in body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            out.append((prefix + node.name, node))
        elif isinstance(node, ast.ClassDef):
            out.extend(function_nodes(node.body, prefix + node.name + "."))
    return out


@dataclass
class PySource:
    rel: str
    lines: list[str]
    docstrings: dict[str, str]  # qualname -> docstring
    names: set[str] = field(default_factory=set)  # module- and class-level assigned names


def load_python(root: Path, rel: str) -> PySource | None:
    text = read_text(root / rel)
    if text is None:
        return None
    docs: dict[str, str] = {}
    names: set[str] = set()
    try:
        tree = ast.parse(text)
    except SyntaxError:
        tree = None
    if tree is not None:
        def visit(body: list[ast.stmt], prefix: str) -> None:
            for node in body:
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    docs[prefix + node.name] = ast.get_docstring(node) or ""
                elif isinstance(node, ast.ClassDef):
                    docs[prefix + node.name] = ast.get_docstring(node) or ""
                    visit(node.body, prefix + node.name + ".")
                elif isinstance(node, (ast.Assign, ast.AnnAssign)):
                    targets = node.targets if isinstance(node, ast.Assign) else [node.target]
                    for t in targets:
                        for leaf in ast.walk(t):
                            if isinstance(leaf, ast.Name):
                                names.add(prefix + leaf.id)
        visit(tree.body, "")
    return PySource(rel, text.splitlines(), docs, names)


@dataclass
class TestFunction:
    id: str  # `tests/model/test_x.py::test_y`
    file: str
    name: str
    line: int
    claims: list[str]
    issues: list[int]
    mirrors: list[str]  # python names in @mirrors(...)
    xfail: bool
    differential: bool


def scan_tests(root: Path) -> list[TestFunction]:
    """Every test function under tests/: the claim ids and issue numbers its docstring,
    decorators and name mention, and its `@mirrors` targets."""
    out: list[TestFunction] = []
    tests = root / "tests"
    for path in sorted(tests.rglob("test_*.py")) if tests.exists() else []:
        text = read_text(path) or ""
        try:
            tree = ast.parse(text)
        except SyntaxError:
            continue
        rel = str(path.relative_to(root))
        lines = text.splitlines()
        for node in ast.walk(tree):
            if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            if not node.name.startswith("test"):
                continue
            first = min([d.lineno for d in node.decorator_list] + [node.lineno])
            body_end = node.body[0].end_lineno or node.body[0].lineno
            head = "\n".join(lines[first - 1:body_end])
            doc = ast.get_docstring(node) or ""
            mirrors = []
            xfail = False
            for dec in node.decorator_list:
                if (isinstance(dec, ast.Call) and getattr(dec.func, "id", "") == "mirrors"
                        and dec.args and isinstance(dec.args[0], ast.Constant)):
                    mirrors.append(str(dec.args[0].value))
                src = ast.unparse(dec)
                if "xfail" in src or src.startswith(("finding(", "seen_in_a_review(")):
                    xfail = True
            text_refs = head + "\n" + doc
            out.append(TestFunction(
                f"{rel}::{node.name}", rel, node.name, node.lineno,
                sorted(set(CLAIM_ID.findall(text_refs))),
                sorted({int(n) for n in ISSUE_REF.findall(doc)}),
                mirrors, xfail, path.name.startswith("test_differential")))
    return out


# --------------------------------------------------------------------------------------------
# git and GitHub


def git(root: Path, *args: str) -> str:
    try:
        return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,  # noqa: S603,S607
                              check=False, timeout=60).stdout
    except (OSError, subprocess.SubprocessError):
        return ""


def head_commit(root: Path) -> str:
    return git(root, "rev-parse", "HEAD").strip()


MERGE = re.compile(r"^Merge pull request #(\d+) from [\w.-]+/(\S+)")


def merged_prs_from_git(root: Path) -> dict[int, dict[str, Any]]:
    """PR number -> branch and merge commit, from the merge commits in `git log`."""
    out: dict[int, dict[str, Any]] = {}
    for line in git(root, "log", "--merges", "--format=%H%x09%cI%x09%s").splitlines():
        parts = line.split("\t", 2)
        if len(parts) != 3:
            continue
        m = MERGE.match(parts[2])
        if m:
            out[int(m.group(1))] = {"number": int(m.group(1)), "headRefName": m.group(2),
                                    "mergeCommit": parts[0], "mergedAt": parts[1]}
    return out


def issue_mentions_in_git(root: Path) -> dict[int, list[dict[str, str]]]:
    """Issue number -> the commits whose subject names it as `(#N)`."""
    out: dict[int, list[dict[str, str]]] = {}
    for line in git(root, "log", "--no-merges", "--format=%H%x09%s").splitlines():
        sha, _, subject = line.partition("\t")
        for n in re.findall(r"\(#(\d+)\)", subject):
            out.setdefault(int(n), []).append({"sha": sha, "subject": subject})
    return out


def load_github(cache: Path, refresh: bool, offline: bool,
                max_age: float = 12 * 3600) -> dict[str, Any]:
    """Issues and PRs of the public repository, from `gh`, cached in *cache*.

    The cache is used as is when it is younger than *max_age*, when *offline* is set, or
    when `gh` fails; *refresh* fetches regardless of age.
    """
    cached = read_json(cache) if cache.exists() else None
    fresh = cached is not None and time.time() - float(cached.get("fetched", 0)) < max_age
    if cached is not None and (offline or (fresh and not refresh)):
        return dict(cached)
    if offline:
        return {"fetched": 0, "issues": [], "prs": [], "source": "none"}
    try:
        issues = json.loads(subprocess.run(  # noqa: S603 - fixed arguments
            ["gh", "issue", "list", "-R", GH_REPO, "--state", "all", "--limit", "1000",  # noqa: S607
             "--json", "number,title,state,labels,url,createdAt,closedAt"],
            capture_output=True, text=True, check=True, timeout=60).stdout)
        prs = json.loads(subprocess.run(  # noqa: S603 - fixed arguments
            ["gh", "pr", "list", "-R", GH_REPO, "--state", "all", "--limit", "1000",  # noqa: S607
             "--json", "number,title,state,url,headRefName,closingIssuesReferences,"
                       "mergedAt,createdAt,isDraft"],
            capture_output=True, text=True, check=True, timeout=60).stdout)
    except (OSError, subprocess.SubprocessError, ValueError):
        if cached is not None:
            return dict(cached)
        return {"fetched": 0, "issues": [], "prs": [], "source": "none"}
    data = {"fetched": time.time(), "source": "gh",
            "issues": [{"number": i["number"], "title": i["title"], "state": i["state"],
                        "url": i["url"], "labels": [lb["name"] for lb in i.get("labels", [])],
                        "createdAt": i.get("createdAt"), "closedAt": i.get("closedAt")}
                       for i in issues],
            "prs": [{"number": p["number"], "title": p["title"], "state": p["state"],
                     "url": p["url"], "headRefName": p.get("headRefName", ""),
                     "closes": [c["number"] for c in p.get("closingIssuesReferences") or []],
                     "mergedAt": p.get("mergedAt"), "isDraft": p.get("isDraft", False)}
                    for p in prs]}
    cache.parent.mkdir(parents=True, exist_ok=True)
    cache.write_text(json.dumps(data, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return data


# --------------------------------------------------------------------------------------------
# Scope


def load_scope_md(text: str | None) -> list[dict[str, Any]]:
    """SCOPE.md's groups: [{name, outcome, claims}], from every Markdown table row that
    names claims in its second column. Empty when the file is absent."""
    if not text:
        return []
    groups: list[dict[str, Any]] = []
    in_groups = False
    for line in text.splitlines():
        if line.startswith("## "):
            in_groups = line.strip().lower().startswith("## groups")
            continue
        if not in_groups or not line.startswith("|") or set(line) <= set("|-: "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        ids = CLAIM_ID.findall(cells[1])
        if not ids:
            continue
        name = re.sub(r"\s*\(\d+\)\s*$", "", cells[0])
        groups.append({"name": name, "claims": ids,
                       "theory": cells[2] if len(cells) > 2 else "",
                       "effort": cells[4] if len(cells) > 4 else "",
                       "outcome": cells[-1] if len(cells) > 2 else ""})
    return groups


def load_scope_functions(path: Path) -> dict[str, dict[str, Any]]:
    """spec/scope/functions.toml: python name (module or function) -> {kind, reason,
    whole: "module" | "function"}. Unknown shapes are read as leniently as possible."""
    if not path.exists():
        return {}
    try:
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError):
        return {}
    out: dict[str, dict[str, Any]] = {}
    for table in ("module", "function"):
        for entry in doc.get(table, []) or []:
            if not isinstance(entry, dict):
                continue
            names = entry.get("names") or ([entry["name"]] if entry.get("name") else [])
            for name in names:
                out[str(name)] = {"kind": str(entry.get("kind", "")),
                                  "reason": " ".join(str(entry.get("reason", "")).split()),
                                  "whole": table}
    return out
