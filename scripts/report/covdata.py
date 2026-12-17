"""coverage.py data, per source file: statements, lines hit and missed, branch arcs hit and
missed, and the tests (dynamic contexts) that ran each line.

Read straight from the `.coverage` SQLite file, with the statements and possible arcs taken
from the source in this checkout, so a data file recorded in another worktree still maps
(`/elsewhere/src/x.py` reads as `src/x.py`). coverage.py's own HTML report is not used.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

VERSION = 2  # bump when the analysis changes: it keys the cache
NEVER = r"(?!x)x"  # a pattern that matches nothing
HYPOTHESIS = "hypothesis"  # a property test coverage.py cannot name
EXCLUDE = r"#\s*(pragma|PRAGMA)[:\s]?\s*(no|NO)\s*(cover|COVER)"


@dataclass
class FileCoverage:
    statements: set[int] = field(default_factory=set)
    excluded: set[int] = field(default_factory=set)
    executed: set[int] = field(default_factory=set)
    arcs_hit: set[tuple[int, int]] = field(default_factory=set)
    arcs_missed: set[tuple[int, int]] = field(default_factory=set)
    contexts: dict[int, set[str]] = field(default_factory=dict)

    @property
    def missing(self) -> set[int]:
        return self.statements - self.executed

    def to_json(self) -> dict[str, Any]:
        return {"statements": sorted(self.statements), "excluded": sorted(self.excluded),
                "executed": sorted(self.executed),
                "arcs_hit": sorted(self.arcs_hit), "arcs_missed": sorted(self.arcs_missed),
                "contexts": {str(k): sorted(v) for k, v in sorted(self.contexts.items())}}

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> FileCoverage:
        return cls(set(d["statements"]), set(d["excluded"]), set(d["executed"]),
                   {(a, b) for a, b in d["arcs_hit"]}, {(a, b) for a, b in d["arcs_missed"]},
                   {int(k): set(v) for k, v in d["contexts"].items()})


def relative_src(path: str) -> str | None:
    """`/any/checkout/src/logic/x.py` -> `src/logic/x.py`."""
    p = path.replace("\\", "/")
    if p.startswith("src/"):
        return p
    i = p.rfind("/src/")
    return p[i + 1:] if i >= 0 else None


def context_test(ctx: str) -> str | None:
    """`tests.model.test_differential_x.test_y` -> `tests/model/test_differential_x.py::test_y`.
    The empty (import-time) context gives None. Lines run inside a Hypothesis property test
    carry Hypothesis' own runner as their context, so which test ran them is lost: they give
    HYPOTHESIS."""
    if ctx.startswith("hypothesis."):
        return HYPOTHESIS
    if not ctx or not ctx.startswith("tests."):
        return None
    module, _, name = ctx.rpartition(".")
    if "." in name or not module:
        return None
    parts = module.split(".")
    # a test method: tests.x.test_mod.TestClass.test_y
    if parts and parts[-1][:1].isupper():
        name = f"{parts[-1]}::{name}"
        parts = parts[:-1]
    return "/".join(parts) + ".py::" + name


def analyse(source: str, executed_raw: set[int], arcs_raw: set[tuple[int, int]],
            filename: str = "<src>") -> FileCoverage:
    """Statements, exclusions and possible arcs of *source* (coverage.py's parser), joined
    with the recorded lines and arcs."""
    from coverage.parser import PythonParser

    # Nothing is excluded (`# pragma: no cover` is measured like any other line, as the
    # strict gate measures it); `excluded` only records which lines carry the pragma.
    parser = PythonParser(text=source, filename=filename, exclude=NEVER)
    parser.parse_source()
    statements = set(parser.statements)
    pragma = re.compile(EXCLUDE)
    excluded = {i for i, ln in enumerate(source.splitlines(), 1) if pragma.search(ln)}
    executed = set(parser.translate_lines(executed_raw)) & statements
    hit = set(parser.translate_arcs(arcs_raw))
    executed |= {a for a, _ in hit if a > 0} & statements
    possible = set(parser.arcs())
    exits = parser.exit_counts()
    branch_lines = {ln for ln, n in exits.items() if n > 1}
    missed = {arc for arc in possible - hit
              if arc[0] in branch_lines}
    hit_branch = {arc for arc in hit & possible if arc[0] in branch_lines}
    return FileCoverage(statements, excluded, executed, hit_branch, missed)


def load(data_file: Path, root: Path, cache_dir: Path | None = None
         ) -> dict[str, FileCoverage]:
    """Per `src/...` file. Cached in *cache_dir* by the data file's size and mtime and the
    sources' hashes, so a rerun on unchanged inputs does not parse anything."""
    import coverage

    stat = data_file.stat()
    data = coverage.CoverageData(basename=str(data_file))
    data.read()
    files = sorted(data.measured_files())
    rels = {f: relative_src(f) for f in files}
    sources: dict[str, str] = {}
    for f, rel in rels.items():
        if rel and (root / rel).exists():
            sources[f] = (root / rel).read_text(encoding="utf-8")
    key = hashlib.sha256(json.dumps(
        [VERSION, str(data_file.resolve()), stat.st_size, stat.st_mtime_ns,
         sorted((rels[f], hashlib.sha256(s.encode()).hexdigest()) for f, s in sources.items())]
    ).encode()).hexdigest()[:20]
    cache = cache_dir / f"coverage-{key}.json" if cache_dir else None
    if cache and cache.exists():
        raw = json.loads(cache.read_text(encoding="utf-8"))
        return {k: FileCoverage.from_json(v) for k, v in raw.items()}
    out: dict[str, FileCoverage] = {}
    for f in files:
        rel = rels[f]
        if rel is None or f not in sources:
            continue
        arcs = {(a, b) for a, b in (data.arcs(f) or [])}
        lines = set(data.lines(f) or [])
        fc = analyse(sources[f], lines, arcs, rel)
        try:
            by_line = data.contexts_by_lineno(f)
        except Exception:  # noqa: BLE001 - an old data file without contexts
            by_line = {}
        for ln, ctxs in by_line.items():
            tests = {t for t in (context_test(c) for c in ctxs) if t}
            if tests:
                fc.contexts[ln] = tests
        out[rel] = fc
    if cache:
        cache.parent.mkdir(parents=True, exist_ok=True)
        for old in cache.parent.glob("coverage-*.json"):
            old.unlink()
        cache.write_text(json.dumps({k: v.to_json() for k, v in out.items()}),
                         encoding="utf-8")
    return out
