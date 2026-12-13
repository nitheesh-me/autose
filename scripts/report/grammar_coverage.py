"""Coverage of Python's own grammar by the extraction, for the report.

The grammar is CPython's PEG grammar, `Grammar/python.gram` (the source of the "Full Grammar
specification" page of the Python docs), vendored as `third_party/python-3.11.gram`. A parser is
generated from it with pegen (CPython's parser generator, vendored too), with every alternative of
every rule instrumented to record that it matched and where. `src/` is parsed with it, and each
match is charged to the innermost definition in `spec/PyExtracted/manifest.json` whose lines hold
it: translated or refused. Rules with names starting `invalid_` only run to word error messages,
so they are left out.

Each rule used in `src/` is drawn as a railroad diagram (third_party/railroad.py), one track per
alternative, the track shaded by the share of its matches that lie in translated definitions.
"""

from __future__ import annotations

import hashlib
import io
import json
import sys
import tokenize
import types
from collections import defaultdict
from pathlib import Path
from typing import Any

THIRD = Path(__file__).resolve().parent / "third_party"
GRAMMAR = THIRD / "python-3.11.gram"
#: Bump when the instrumentation or the cached result's shape changes.
VERSION = "2"


def _vendored() -> None:
    if str(THIRD) not in sys.path:
        sys.path.insert(0, str(THIRD))


def load_grammar() -> Any:
    _vendored()
    from pegen.grammar_parser import GeneratedParser as GrammarParser
    from pegen.tokenizer import Tokenizer

    text = GRAMMAR.read_text(encoding="utf-8") + "\nstart: file\n"
    return GrammarParser(Tokenizer(tokenize.generate_tokens(io.StringIO(text).readline))).start()


def _clear(node: Any) -> None:
    """Drop the C actions of nested groups: they return their matched items."""
    from pegen.grammar import Rhs

    if isinstance(node, Rhs):
        for alt in node.alts:
            alt.action = None
            for it in alt.items:
                _clear(it)
        return
    for attr in ("item", "node", "rhs", "separator"):
        sub = getattr(node, attr, None)
        if sub is not None and not isinstance(sub, str):
            _clear(sub)


def parser_source() -> str:
    """The instrumented parser: alternative `i` of rule `r` returns `ALT(r, i, items, mark, self)`."""
    _vendored()
    from pegen.grammar import Lookahead, NamedItem
    from pegen.python_generator import PythonParserGenerator

    g = load_grammar()
    for name, rule in g.rules.items():
        rule.type = None
        for i, alt in enumerate(rule.rhs.alts):
            for it in alt.items:
                _clear(it)
            names = []
            for j, it in enumerate(alt.items):
                if isinstance(it, NamedItem) and not isinstance(it.item, Lookahead):
                    it.name = f"v{j}"
                    names.append(it.name)
            alt.action = f"ALT({name!r}, {i}, [{', '.join(names)}], mark, self)"
    g.metas.clear()
    out = io.StringIO()
    PythonParserGenerator(g, out).generate(GRAMMAR.name)
    return out.getvalue()


class Hit:
    __slots__ = ("rule", "alt", "items", "line")

    def __init__(self, rule: str, alt: int, items: list, line: int) -> None:
        self.rule, self.alt, self.items, self.line = rule, alt, items, line


def _alt(rule: str, alt: int, items: list, mark: int, parser: Any) -> Hit:
    toks = parser._tokenizer._tokens  # noqa: SLF001 - pegen exposes no public token-by-mark lookup
    return Hit(rule, alt, items, toks[mark].start[0] if mark < len(toks) else 0)


def parser_module(cache: Path) -> types.ModuleType:
    """The generated parser, built once per grammar and instrumentation version."""
    _vendored()
    key = hashlib.sha256(GRAMMAR.read_bytes() + VERSION.encode()).hexdigest()[:16]
    path = cache / f"grammar_parser_{key}.py"
    if not path.exists():
        cache.mkdir(parents=True, exist_ok=True)
        path.write_text(parser_source(), encoding="utf-8")
    mod = types.ModuleType("autose_grammar_parser")
    mod.__dict__["ALT"] = _alt
    exec(compile(path.read_text(encoding="utf-8"), str(path), "exec"), mod.__dict__)  # noqa: S102
    return mod


def hits(mod: types.ModuleType, path: Path) -> list[tuple[str, int, int]]:
    """(rule, alternative, line) for every alternative in the parse of one file."""
    _vendored()
    from pegen.tokenizer import Tokenizer

    with path.open(encoding="utf-8") as fh:
        tree = mod.GeneratedParser(Tokenizer(tokenize.generate_tokens(fh.readline))).start()
    if tree is None:
        raise SyntaxError(f"the grammar does not parse {path}")
    out, seen, stack = [], set(), [tree]
    while stack:
        x = stack.pop()
        if isinstance(x, Hit):
            if id(x) in seen:
                continue
            seen.add(id(x))
            out.append((x.rule, x.alt, x.line))
            stack.extend(x.items)
        elif isinstance(x, (list, tuple)):
            stack.extend(x)
    return out


def _owner(spans: list[tuple[int, int, str]], line: int) -> str | None:
    best = None
    for lo, hi, name in spans:
        if lo <= line <= hi and (best is None or hi - lo < best[1] - best[0]):
            best = (lo, hi, name)
    return best[2] if best else None


# ------------------------------------------------------------------------------- railroads

def _rr(node: Any, rules: set[str]) -> Any:
    _vendored()
    import railroad as R
    from pegen import grammar as G

    if isinstance(node, G.NamedItem):
        return _rr(node.item, rules)
    if isinstance(node, G.NameLeaf):
        return (R.NonTerminal(node.value, href=f"#rule-{node.value}") if node.value in rules
                else R.Terminal(node.value))
    if isinstance(node, G.StringLeaf):
        return R.Terminal(node.value.strip("'\""))
    if isinstance(node, G.Rhs):
        alts = [_rr(a, rules) for a in node.alts]
        return alts[0] if len(alts) == 1 else R.Choice(0, *alts)
    if isinstance(node, G.Alt):
        items = [_rr(i, rules) for i in node.items
                 if not isinstance(getattr(i, "item", i), (G.Lookahead, G.Cut))]
        return R.Sequence(*items) if items else R.Skip()
    if isinstance(node, G.Opt):
        return R.Optional(_rr(node.node, rules))
    if isinstance(node, G.Repeat0):
        return R.ZeroOrMore(_rr(node.node, rules))
    if isinstance(node, G.Repeat1):
        return R.OneOrMore(_rr(node.node, rules))
    if isinstance(node, G.Gather):
        return R.OneOrMore(_rr(node.node, rules), _rr(node.separator, rules))
    if isinstance(node, G.Group):
        return _rr(node.rhs, rules)
    if isinstance(node, G.Forced):
        return _rr(node.node, rules)
    return R.Skip()


def _error_only(alt: Any) -> bool:
    """An alternative that only calls an `invalid_` rule: it exists to word an error message."""
    from pegen import grammar as G

    items = [getattr(i, "item", i) for i in alt.items]
    return bool(items) and all(isinstance(i, G.NameLeaf) and i.value.startswith("invalid_") for i in items)


def _bin(t: int, n: int) -> str:
    if not n:
        return "alt-none"
    return f"alt-q{min(4, int(5 * t / n)) if t < n else 4}"


def railroad_svg(rule: Any, counts: dict[int, list[int]], rules: set[str]) -> str:
    """One rule: a track per alternative, classed by its translated share, its counts beside it."""
    _vendored()
    import railroad as R

    tracks = []
    for i, alt in enumerate(rule.rhs.alts):
        if _error_only(alt):
            continue
        t, r = counts.get(i, [0, 0])
        n = t + r
        label = f"{round(100 * t / n)}% · {t:,}/{n:,}" if n else "unused in src/"
        seq = R.Sequence(_rr(alt, rules), R.Comment(label))
        seq.attrs["class"] = f"alt {_bin(t, n)}"
        tracks.append(seq)
    body = tracks[0] if len(tracks) == 1 else R.Choice(0, *tracks)
    out = io.StringIO()
    R.Diagram(body, type="simple").writeSvg(out.write)
    return out.getvalue()


# ------------------------------------------------------------------------------- compute

def src_files(root: Path) -> dict[str, Path]:
    """Every `src/...` file by its repository-relative path."""
    return {str(p.relative_to(root)): p for p in sorted((root / "src").rglob("*.py"))}


def alt_hits(root: Path, cache: Path) -> dict[str, list[tuple[str, int, int]]]:
    """(rule, alternative, line) for every alternative matched in each `src/` file, cached by the
    grammar and the sources."""
    files = src_files(root)
    h = hashlib.sha256(GRAMMAR.read_bytes() + VERSION.encode())
    for rel, p in files.items():
        h.update(rel.encode() + p.read_bytes())
    cached = cache / f"grammar_hits_{h.hexdigest()[:16]}.json"
    if cached.exists():
        raw = json.loads(cached.read_text(encoding="utf-8"))
        return {k: [tuple(x) for x in v] for k, v in raw.items()}
    mod = parser_module(cache)
    out = {rel: hits(mod, p) for rel, p in files.items()}
    cache.mkdir(parents=True, exist_ok=True)
    cached.write_text(json.dumps(out), encoding="utf-8")
    return out


def rules_view(hit_map: dict[str, list[tuple[str, int, int]]],
               classify: Any) -> dict[str, Any]:
    """Every rule with its alternatives' counts and a railroad diagram for the used ones.
    `classify(rel, line)` says whether a match is good (0), not (1), or not counted (None)."""
    counts: dict[str, dict[int, list[int]]] = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    for rel, hs in hit_map.items():
        for rule, alt, line in hs:
            c = classify(rel, line)
            if c is not None:
                counts[rule][alt][c] += 1
    g = load_grammar()
    names = [n for n in g.rules if n != "start" and not n.startswith("invalid_")]
    used = {n for n in names if counts.get(n)}
    rules_out = []
    for n in names:
        rule = g.rules[n]
        c = counts.get(n, {})
        alts = [{"text": str(a).replace("  ", " "), "translated": c.get(i, [0, 0])[0],
                 "total": sum(c.get(i, [0, 0]))} for i, a in enumerate(rule.rhs.alts) if not _error_only(a)]
        rules_out.append({
            "name": n, "text": f"{n}: " + " | ".join(a["text"] for a in alts),
            "alts": alts, "translated": sum(a["translated"] for a in alts),
            "total": sum(a["total"] for a in alts),
            "svg": railroad_svg(rule, c, set(names)) if n in used else "",
        })
    return {
        "grammar": "CPython 3.11 Grammar/python.gram",
        "rules": rules_out,
        "rules_total": len(rules_out), "rules_used": len(used),
        "rules_supported": sum(1 for r in rules_out if r["translated"]),
        "alts_total": sum(len(r["alts"]) for r in rules_out),
        "alts_used": sum(1 for r in rules_out for a in r["alts"] if a["total"]),
        "alts_supported": sum(1 for r in rules_out for a in r["alts"] if a["translated"]),
    }


def compute(root: Path, man: dict[str, Any], cache: Path) -> dict[str, Any]:
    """The extraction view: a match is good when the definition holding it translated."""
    fns: dict[str, dict[str, Any]] = man["functions"]
    hit_map = alt_hits(root, cache)
    h = hashlib.sha256(json.dumps(sorted(hit_map)).encode() + VERSION.encode())
    h.update(json.dumps({k: [v.get("line"), v.get("end_line"), v["ok"]] for k, v in sorted(fns.items())}).encode())
    h.update(json.dumps({k: len(v) for k, v in sorted(hit_map.items())}).encode())
    cached = cache / f"grammar_coverage_{h.hexdigest()[:16]}.json"
    if cached.exists():
        return json.loads(cached.read_text(encoding="utf-8"))
    spans: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    for name, f in fns.items():
        if f.get("line"):
            rel = f["module"].replace(".", "/")
            path = f"src/{rel}.py" if f"src/{rel}.py" in hit_map else f"src/{rel}/__init__.py"
            spans[path].append((f["line"], f.get("end_line") or f["line"], name))

    def classify(rel: str, line: int) -> int | None:
        owner = _owner(spans.get(rel, []), line)
        return None if owner is None else (0 if fns[owner]["ok"] else 1)

    out = rules_view(hit_map, classify)
    cache.mkdir(parents=True, exist_ok=True)
    cached.write_text(json.dumps(out), encoding="utf-8")
    return out
