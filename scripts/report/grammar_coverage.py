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
VERSION = "5"


#: The grammar is 3.11's, and so must the tokenizer be: Python 3.12 splits f-strings into tokens
#: of their own, and 3.13 no longer emits ASYNC/AWAIT, so a parser generated from 3.11's grammar
#: cannot read a newer interpreter's token stream.
PYTHON = (3, 11)


def _vendored() -> None:
    if sys.version_info[:2] != PYTHON:
        raise RuntimeError(f"grammar coverage needs Python {PYTHON[0]}.{PYTHON[1]} (the vendored grammar's), "
                           f"not {sys.version_info[0]}.{sys.version_info[1]}")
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
                    names.append(f"{j}: v{j}")
            alt.action = f"ALT({name!r}, {i}, {{{', '.join(names)}}}, mark, self)"
    g.metas.clear()
    out = io.StringIO()
    PythonParserGenerator(g, out).generate(GRAMMAR.name)
    return out.getvalue()


class Hit:
    __slots__ = ("rule", "alt", "items", "slots", "line")

    def __init__(self, rule: str, alt: int, slots: dict, line: int) -> None:
        self.rule, self.alt, self.slots, self.line = rule, alt, slots, line
        self.items = list(slots.values())


def _alt(rule: str, alt: int, items: dict, mark: int, parser: Any) -> Hit:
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


def _count(v: Any) -> int:
    """How often a part matched: 0 for an absent optional, the length of a repetition, else 1."""
    if v is None:
        return 0
    if isinstance(v, list):
        return len(v)
    return 1


def hits(mod: types.ModuleType, path: Path) -> list[tuple[str, int, int, dict[int, int]]]:
    """(rule, alternative, line, {item: times matched}) for every alternative in the parse of one
    file."""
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
            out.append((x.rule, x.alt, x.line, {j: _count(v) for j, v in x.slots.items()}))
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
    """`alt-none` (never occurs), `alt-zero` (occurs, none of it good: shown in red), else the
    five shares."""
    if not n:
        return "alt-none"
    if not t:
        return "alt-zero"
    if t == n:
        return "alt-full"  # all of it: shown in the status green
    return f"alt-q{min(4, int(5 * t / n))}"


VIEWS = ("m", "c")  # modelled (in translated definitions), covered (executed by the tests)


def _part_rr(item: Any, rules: set[str], cls: str) -> Any:
    """One top-level item of an alternative, its optional or repeated part classed by `cls`."""
    _vendored()
    import railroad as R
    from pegen import grammar as G

    node = item.item if isinstance(item, G.NamedItem) else item
    if isinstance(node, G.Opt):
        inner = _rr(node.node, rules)
        inner.attrs["class"] = cls
        return R.Optional(inner)
    if isinstance(node, (G.Repeat0, G.Repeat1, G.Gather)):
        el = _rr(node, rules)
        el.attrs["class"] = cls
        return el
    return _rr(node, rules)


def railroad_svg(rule: Any, views: dict[str, tuple[dict, dict]], rules: set[str]) -> str:
    """One rule, every alternative a track. Each track, and each optional or repeated part in it,
    carries a class per view: `m-q0`…`m-q4` by the share of its matches that are good in that
    view, `m-none` when it never matches (`c-…` likewise); a part that never occurs is `…-none`,
    a repetition that never repeats `…-once`."""
    _vendored()
    import railroad as R
    from pegen import grammar as G

    tracks = []
    for i, alt in enumerate(rule.rhs.alts):
        if _error_only(alt):
            continue
        items = []
        for j, it in enumerate(alt.items):
            if isinstance(getattr(it, "item", it), (G.Lookahead, G.Cut)):
                continue
            node = it.item if isinstance(it, G.NamedItem) else it
            if isinstance(node, (G.Opt, G.Repeat0, G.Repeat1, G.Gather)):
                cls = ["part"]
                for v, (_, parts) in views.items():
                    p = parts.get(i, {}).get(j)
                    if not p or not sum(p["present"]):
                        cls.append(f"{v}-none")
                    else:
                        cls.append(f"{v}-{_bin(*p['present'])[4:]}")
                        if isinstance(node, (G.Repeat0, G.Repeat1, G.Gather)) and not sum(p["many"]):
                            cls.append(f"{v}-once")
                items.append(_part_rr(it, rules, " ".join(cls)))
            else:
                items.append(_rr(it, rules))
        labels = []
        cls = ["alt"]
        for v, (alts, _) in views.items():
            t, r = alts.get(i, [0, 0])
            cls.append(f"{v}-{_bin(t, t + r)[4:]}")
            labels.append(("✓ 100%" if not r else f"{round(100 * t / (t + r))}%" if t else "✗ none") if t + r else "–")
        n = sum(views[VIEWS[0]][0].get(i, [0, 0])) if VIEWS[0] in views else 0
        label = f"modelled {labels[0]} · run {labels[1]} · {n:,}" if n else "unused in src/"
        seq = R.Sequence(*(items or [R.Skip()]), R.Comment(label))
        seq.attrs["class"] = " ".join(cls)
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


def rules_view(hit_map: dict[str, list[tuple]], classifiers: dict[str, Any]) -> dict[str, Any]:
    """Every rule of the grammar, with each alternative's and each optional or repeated part's
    counts in every view, and its railroad diagram. `classifiers[view](rel, line)` says whether a
    match is good (0), not (1), or not counted (None) in that view."""
    alts: dict[str, dict[str, dict[int, list[int]]]] = {
        v: defaultdict(lambda: defaultdict(lambda: [0, 0])) for v in classifiers}
    parts: dict[str, dict[str, dict[int, dict[int, dict[str, list[int]]]]]] = {
        v: defaultdict(lambda: defaultdict(lambda: defaultdict(lambda: {"present": [0, 0], "many": [0, 0]})))
        for v in classifiers}
    for rel, hs in hit_map.items():
        for rule, alt, line, *rest in hs:
            counts = rest[0] if rest else {}
            for v, classify in classifiers.items():
                c = classify(rel, line)
                if c is None:
                    continue
                alts[v][rule][alt][c] += 1
                for j, n in counts.items():
                    p = parts[v][rule][alt][int(j)]
                    if n:
                        p["present"][c] += 1
                    if n >= 2:
                        p["many"][c] += 1
    g = load_grammar()
    names = [n for n in g.rules if n != "start" and not n.startswith("invalid_")]
    out_rules = []
    for n in names:
        rule = g.rules[n]
        views = {v: (alts[v].get(n, {}), parts[v].get(n, {})) for v in classifiers}
        alt_rows = []
        for i, a in enumerate(rule.rhs.alts):
            if _error_only(a):
                continue
            row = {"text": str(a).replace("  ", " ")}
            for v in classifiers:
                t, r = views[v][0].get(i, [0, 0])
                row[v] = [t, t + r]
            alt_rows.append(row)
        entry = {"name": n, "text": f"{n}: " + " | ".join(a["text"] for a in alt_rows), "alts": alt_rows,
                 "svg": railroad_svg(rule, views, set(names))}
        for v in classifiers:
            entry[v] = [sum(a[v][0] for a in alt_rows), sum(a[v][1] for a in alt_rows)]
        out_rules.append(entry)
    totals = {}
    for v in classifiers:
        totals[v] = {
            "rules_used": sum(1 for r in out_rules if r[v][1]),
            "rules_good": sum(1 for r in out_rules if r[v][0]),
            "alts_used": sum(1 for r in out_rules for a in r["alts"] if a[v][1]),
            "alts_good": sum(1 for r in out_rules for a in r["alts"] if a[v][0]),
        }
    return {"grammar": "CPython 3.11 Grammar/python.gram", "rules": out_rules, "totals": totals,
            "rules_total": len(out_rules), "alts_total": sum(len(r["alts"]) for r in out_rules)}


def compute(root: Path, man: dict[str, Any] | None, filecov: dict[str, Any] | None,
            cache: Path) -> dict[str, Any]:
    """Both views of the grammar: m (a match is good when the definition holding it translated)
    and c (when the tests execute the statement holding it)."""
    from . import astcov

    fns: dict[str, dict[str, Any]] = (man or {}).get("functions", {})
    hit_map = alt_hits(root, cache)
    spans: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    for name, f in fns.items():
        if f.get("line"):
            rel = f["module"].replace(".", "/")
            path = f"src/{rel}.py" if f"src/{rel}.py" in hit_map else f"src/{rel}/__init__.py"
            spans[path].append((f["line"], f.get("end_line") or f["line"], name))
    states: dict[str, Any] = {}
    if filecov:
        import ast as _ast

        for rel, p in src_files(root).items():
            states[rel] = astcov.FileState(_ast.parse(p.read_text(encoding="utf-8")), filecov.get(rel))

    def modelled(rel: str, line: int) -> int | None:
        owner = _owner(spans.get(rel, []), line)
        return None if owner is None else (0 if fns[owner]["ok"] else 1)

    def covered(rel: str, line: int) -> int | None:
        fs = states.get(rel)
        st = fs.state(line) if fs else None
        return None if st is None else (0 if st != astcov.MISSED else 1)

    key = hashlib.sha256(json.dumps([VERSION, sorted((k, len(v)) for k, v in hit_map.items()),
                                     sorted((k, v.get("line"), v["ok"]) for k, v in fns.items()),
                                     bool(filecov)]).encode())
    if filecov:
        for rel, fc in sorted(filecov.items()):
            key.update(rel.encode() + str(sorted(fc.executed)).encode())
    cached = cache / f"grammar_views_{key.hexdigest()[:16]}.json"
    if cached.exists():
        return json.loads(cached.read_text(encoding="utf-8"))
    out = rules_view(hit_map, {"m": modelled, "c": covered if filecov else (lambda rel, line: None)})
    out["has_coverage"] = bool(filecov)
    cache.mkdir(parents=True, exist_ok=True)
    cached.write_text(json.dumps(out), encoding="utf-8")
    return out
