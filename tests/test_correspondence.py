"""The parsing behind `scripts/trace.py --correspondence` (scripts/correspondence.py)."""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "support" / "correspondence"
_spec = importlib.util.spec_from_file_location(
    "correspondence", ROOT / "scripts" / "correspondence.py")
assert _spec and _spec.loader
corr = importlib.util.module_from_spec(_spec)
sys.modules.setdefault("correspondence", corr)
_spec.loader.exec_module(corr)

MODULE = "tests.support.correspondence.sample"


def _python():
    return corr.parse_python((FIXTURES / "sample.py").read_text(encoding="utf-8"))


def _lean():
    return corr.parse_lean((FIXTURES / "Sample.lean").read_text(encoding="utf-8"))


def test_functions_and_methods_by_qualified_name():
    functions, _ = _python()
    names = [f.qualname for f in functions]
    # The nested `inner` belongs to `clamp`; it is not reported on its own.
    assert names == ["Budget.spend", "Counter.__init__", "Counter.bump", "Counter.zero",
                     "clamp"]
    clamp = functions[-1]
    assert clamp.cls is None
    # The docstring is not part of the body that coverage is measured over.
    source = (FIXTURES / "sample.py").read_text(encoding="utf-8").splitlines()
    assert source[clamp.body_start - 1].strip().startswith("def inner")


def test_exception_paths_and_state_reads():
    functions = {f.qualname: f for f in _python()[0]}
    spend, bump = functions["Budget.spend"], functions["Counter.bump"]
    assert len(spend.raises) == 1 and spend.excepts == []
    assert bump.raises == [] and [t for _, t in bump.excepts] == ["OverflowError"]
    assert spend.self_reads == {"used", "limit"}
    assert bump.self_reads >= {"_count", "history"}
    assert functions["Counter.zero"].self_reads == set()


def test_class_state_from_fields_and_self_assignments():
    classes = {c.qualname: c for c in _python()[1]}
    budget, counter = classes["Budget"], classes["Counter"]
    assert budget.dataclass and set(budget.fields) == {"limit", "used"}  # ClassVar excluded
    assert not counter.dataclass and set(counter.fields) == {"_count", "history"}
    assert counter.methods == {"__init__", "bump", "zero"}


def test_lean_structures_defs_and_docstrings():
    decls = {d.name: d for d in _lean()}
    budget = decls["BudgetSt"]
    assert budget.kind == "structure" and budget.fields == ["limit", "spent", "a", "b"]
    assert budget.py_state == [(f"{MODULE}.Budget", {"used": "spent"})]
    assert decls["Counter"].fields == ["count"] and decls["Counter"].py_state == []
    # Parameters of a def, across lines and binder kinds.
    assert decls["clamp"].kind == "def" and decls["clamp"].fields == ["x", "lo", "hi", "extra"]
    text = (FIXTURES / "Sample.lean").read_text(encoding="utf-8").splitlines()
    assert text[decls["clamp_low"].line - 1].startswith("theorem clamp_low")


def test_before_witnesses():
    text = (FIXTURES / "Sample.lean").read_text(encoding="utf-8")
    assert [n for n, _ in corr.before_witnesses(text)] == ["clamp_was_wrong_before"]


def test_state_correspondence_declared_and_inferred():
    index = corr.LeanIndex({"spec/Fixture/Sample.lean": _lean()})
    classes = {c.qualname: c for c in _python()[1]}

    budget = corr.match_structures(classes["Budget"], MODULE, set(), index)
    assert [(s["lean"], s["how"]) for s in budget] == [("BudgetSt", "declared")]
    state = corr.class_state(classes["Budget"], budget, {})
    assert {m["python"]: m["lean"] for m in state["modelled"]} == {
        "limit": "BudgetSt.limit", "used": "BudgetSt.spent"}
    assert state["abstracted"] == [] and state["lean_only"] == ["BudgetSt.a", "BudgetSt.b"]

    counter = corr.match_structures(classes["Counter"], MODULE, set(), index)
    assert [(s["lean"], s["how"]) for s in counter] == [("Counter", "inferred")]
    state = corr.class_state(classes["Counter"], counter, {})
    assert state["modelled"] == [{"python": "_count", "lean": "Counter.count"}]
    assert state["abstracted"] == [{"python": "history", "declared": False}]

    # A mirror's parameter also counts as the attribute being modelled.
    state = corr.class_state(classes["Counter"], [], {"history": "Fixture.f(history)"})
    assert state["modelled"] == [{"python": "history", "lean": "Fixture.f(history)"}]


def test_declared_abstraction():
    index = corr.LeanIndex({"x.lean": corr.parse_lean(
        f"/-- py_state {MODULE}.Counter: history=- -/\nstructure C where\n  count : Nat\n")})
    counter = {c.qualname: c for c in _python()[1]}["Counter"]
    state = corr.class_state(counter, corr.match_structures(counter, MODULE, set(), index), {})
    assert state["abstracted"] == [{"python": "history", "declared": True}]


def test_locate_declaration_by_module():
    index = corr.LeanIndex({"spec/Fixture/Sample.lean": _lean()})
    path, line = index.locate("Fixture.clamp_low", "Fixture.Sample")
    assert path == "spec/Fixture/Sample.lean" and line is not None
    assert index.locate("Fixture.missing", "Fixture.Sample") == (path, None)


def test_function_coverage_lines_branches_and_exception_paths():
    spend = {f.qualname: f for f in _python()[0]}["Budget.spend"]
    raise_line = spend.raises[0]
    cov = corr.FileCoverage(
        executed={raise_line - 1, raise_line + 1, raise_line + 2},
        missing={raise_line},
        branches_hit={(raise_line - 1, raise_line + 1)},
        branches_missed={(raise_line - 1, raise_line)},
        contexts={raise_line + 1: {"test_a"}, raise_line + 2: {"test_a", "test_b"}},
    )
    out = corr.function_coverage(spend, cov, [])
    assert out["lines"] == {"hit": 3, "total": 4}
    assert out["branches"]["hit"] == 1 and out["branches"]["total"] == 2
    assert out["branches"]["missed"] == [f"L{raise_line - 1}->L{raise_line}"]
    assert out["raises"] == [{"line": raise_line, "taken": False}]
    assert out["exercised_by"] == 2
    assert corr.function_coverage(spend, None, []) == {"measured": False}


def test_mirror_tests_reads_the_decorator(tmp_path):
    (tmp_path / "test_differential_x.py").write_text(
        'from .conftest import mirrors\n\n'
        '@mirrors("logic.a.f")\ndef test_one(model):\n    pass\n\n'
        '@mirrors("logic.a.f")\ndef test_two(model):\n    pass\n', encoding="utf-8")
    (tmp_path / "test_other.py").write_text(
        '@mirrors("logic.a.g")\ndef test_three():\n    pass\n', encoding="utf-8")
    assert dict(corr.mirror_tests(tmp_path)) == {
        "logic.a.f": ["test_differential_x.py::test_one", "test_differential_x.py::test_two"]}


def test_json_is_compact_and_round_trips():
    value = {"a": [{"b": 1, "c": [1, 2]}], "d": "x" * 700, "e": [[{"f": "y" * 700}]]}
    text = corr.dump_json(value)
    assert json.loads(text) == value
    assert '{"b": 1, "c": [1, 2]}' in text


def test_links_are_defined_once():
    links = corr.Links("abc")
    first = links("`x`", "spec/A.lean", 3)
    assert links("`y`", "spec/A.lean", 3) == "[`y`][1]" and first == "[`x`][1]"
    assert links.definitions() == [f"[1]: {corr.REPO_URL}/blob/abc/spec/A.lean#L3"]


# -- the strict gate (`trace.py --correspondence --strict`) -----------------------------------

SAMPLE = {MODULE: FIXTURES / "sample.py"}


def _functions_by_module():
    return {MODULE: {f.qualname for f in _python()[0]}}


def _scope(tmp_path, text):
    path = tmp_path / "functions.toml"
    path.write_text(text, encoding="utf-8")
    return corr.load_scope(path, _functions_by_module())


def test_py_state_reasons_and_model_only_fields():
    decls = {d.name: d for d in corr.parse_lean(
        f"/-- py_state {MODULE}.Counter: _count=count, history=-(a log, not state)\n"
        f"py_state {MODULE}.Counter: extra=-\n"
        "py_model_only fuel steps: the model's own termination measure -/\n"
        "structure C where\n  count : Nat\n  fuel : Nat\n  steps : Nat\n")}
    c = decls["C"]
    assert c.py_state == [(f"{MODULE}.Counter",
                           {"_count": "count", "history": "-", "extra": "-"})]
    assert c.abstracted == {f"{MODULE}.Counter": {"history": "a log, not state", "extra": ""}}
    assert c.model_only == {"fuel": "the model's own termination measure",
                            "steps": "the model's own termination measure"}
    counter = {k.qualname: k for k in _python()[1]}["Counter"]
    index = corr.LeanIndex({"x.lean": [c]})
    state = corr.class_state(counter, corr.match_structures(counter, MODULE, set(), index), {})
    assert state["abstracted"] == [
        {"python": "history", "declared": True, "reason": "a log, not state"}]
    assert state["lean_only"] == []  # fuel and steps are declared model-only


def test_scope_file_accepts_whole_functions_and_modules(tmp_path):
    scope = _scope(tmp_path, f'''
[[module]]
name = "{MODULE}"
kind = "ui-layout"
reason = "Rich layout only: arranges text the logic layer already decided"

[[function]]
names = ["{MODULE}.Counter.zero"]
kind = "io-glue"
reason = "returns a constant read from nowhere; nothing to decide"
''')
    assert scope.problems == [f"{scope_rel(tmp_path)}: [[function]] #1: {MODULE}.Counter.zero "
                              f"is already out of scope with its module {MODULE}"]
    assert scope.entry(MODULE, "clamp") == scope.modules[MODULE]
    assert scope.covers_name(f"{MODULE}.clamp", [MODULE]) is not None


def scope_rel(tmp_path):
    return tmp_path / "functions.toml"


def test_scope_file_refuses_parts_of_functions_and_bad_entries(tmp_path):
    scope = _scope(tmp_path, f'''
[[function]]
names = ["{MODULE}.clamp"]
lines = "10-12"
kind = "io-glue"
reason = "a branch range is never allowed in the scope file"

[[function]]
names = ["{MODULE}.Counter", "{MODULE}.nothing"]
kind = "logic"
reason = "short"

[[branch]]
name = "x"
''')
    text = "\n".join(scope.problems)
    assert "keys ['lines'] not allowed; a scope entry is a whole function or module" in text
    assert "unknown table [[branch]]" in text
    assert "kind 'logic' is not one of" in text and "needs a reason stated plainly" in text
    assert f"{MODULE}.Counter is not a function or method in src/ (a class is listed by its " \
        "methods)" in text
    assert f"{MODULE}.nothing is not a function or method" in text


def test_static_dead_code_candidates():
    source = '''
def f(x: str, y: int | None, z: dict[str, int], w) -> int:
    if False:
        return 0
    if isinstance(x, str):
        pass
    if isinstance(z, (dict, list)):
        pass
    if isinstance(y, int):  # may be None: not a candidate
        pass
    if x is None:
        pass
    if w is None:  # unannotated: not a candidate
        pass
    while True:
        break
    return 1
    print("never")


def g(x: str) -> str:
    x = x.strip()
    return "" if isinstance(x, str) else x  # reassigned: not a candidate


def h() -> int:
    return 2  # pragma: no cover
'''
    found = [(d["line"], d["why"].split(":")[0]) for d in corr.static_dead_code(source)]
    assert found == [
        (3, "constant condition `False`"),
        (5, "`isinstance(x, str)` cannot fail"),
        (7, "`isinstance(z, (dict, list))` cannot fail"),
        (11, "`x is None` is decided"),
        (18, "follows a `return` in the same block"),
        (27, "excluded from coverage by a pragma"),
    ]


def _sample_coverage(full: bool):
    """Coverage of sample.py: every line and arc of `clamp`, and `Budget.spend` without its
    `raise` unless *full*."""
    functions = {f.qualname: f for f in _python()[0]}
    spend, clamp = functions["Budget.spend"], functions["clamp"]
    raise_line = spend.raises[0]
    executed = set(range(clamp.body_start, clamp.end + 1)) | {
        raise_line - 1, raise_line + 1, raise_line + 2}
    hit = {(raise_line - 1, raise_line + 1)}
    missed = set() if full else {(raise_line - 1, raise_line)}
    if full:
        executed.add(raise_line)
        hit.add((raise_line - 1, raise_line))
    rel = str((FIXTURES / "sample.py").relative_to(ROOT))
    return {rel: corr.FileCoverage(executed, set() if full else {raise_line}, hit, missed,
                                   {})}


def _sample_tags(*pythons):
    return [{"tag": {"kind": "mirror", "python": p}, "decl": f"Fixture.m{i}",
             "module": "Fixture.Sample", "theorem": False, "axioms": []}
            for i, p in enumerate(pythons)]


def _gate(tmp_path, scope_text, tags, tests, full=False, lean=""):
    scope = _scope(tmp_path, scope_text)
    index = corr.LeanIndex({"spec/Fixture/Sample.lean": corr.parse_lean(lean)})
    return corr.strict_gaps(tags, index, tests, _sample_coverage(full), scope,
                            modules=SAMPLE)


def test_strict_gate_lists_each_gap_by_module_and_function(tmp_path):
    tags = _sample_tags(f"{MODULE}.clamp", f"{MODULE}.Budget.spend", f"{MODULE}.Counter.bump",
                        f"{MODULE}.gone", f"{MODULE}.Counter.zero")
    tests = {f"{MODULE}.clamp": ["t::a"], f"{MODULE}.Budget.spend": ["t::b"],
             f"{MODULE}.Counter.__init__": ["t::c"]}
    result = _gate(tmp_path, f'''
[[function]]
names = ["{MODULE}.Counter.zero"]
kind = "io-glue"
reason = "returns a constant; listed here to exercise the conflict check"
''', tags, tests)
    assert not result["ok"]
    assert result["functions"] == {"complete": 1, "paths": 1, "untested": 1,
                                   "unmirrored": 1, "out-of-scope": 1}
    gaps = result["gaps"][MODULE]
    spend = next(v for k, v in gaps.items() if k.startswith("Budget.spend"))
    raise_line = {f.qualname: f for f in _python()[0]}["Budget.spend"].raises[0]
    assert spend == [{"direction": "python->lean", "kind": "paths",
                      "branches": [f"L{raise_line - 1}->L{raise_line}"],
                      "raises": [raise_line], "lines": [raise_line]}]
    kinds = sorted((g["direction"], g["kind"]) for ws in result["gaps"].values()
                   for gs in ws.values() for g in gs)
    assert kinds == [
        ("lean->python", "mirror-of-out-of-scope"),
        ("lean->python", "orphan-mirror"),
        ("lean->python", "orphan-test-marker"),
        ("python->lean", "out-of-scope-but-mirrored"),
        ("python->lean", "paths"),
        ("python->lean", "unmirrored"),
        ("python->lean", "untested"),
        # Budget (via spend) and Counter (via bump): two attributes each, none mapped.
        *[("state", "unmapped-field")] * 4,
    ]
    assert result["totals"]["python->lean"]["total"] == 4
    assert result["out_of_scope"] == {"total": 1, "by_kind": {"io-glue": 1}, "modules": []}
    text = corr.render_gaps(result)
    assert text.startswith("strict: FAIL")
    assert f"  Budget.spend L{_python()[0][0].lineno}: paths; branches: " in text
    assert "Counter.__init__ L" in text and "unmirrored" in text


def test_strict_gate_passes_when_everything_corresponds(tmp_path):
    lean = (f"/-- py_state {MODULE}.Budget: used=spent\n"
            "py_model_only fuel: recursion fuel for decide -/\n"
            "structure BudgetSt where\n  limit : Nat\n  spent : Nat\n  fuel : Nat\n")
    tags = _sample_tags(f"{MODULE}.clamp", f"{MODULE}.Budget.spend")
    tests = {f"{MODULE}.clamp": ["t::a"], f"{MODULE}.Budget.spend": ["t::b"]}
    result = _gate(tmp_path, f'''
[[function]]
names = ["{MODULE}.Counter.__init__", "{MODULE}.Counter.bump", "{MODULE}.Counter.zero"]
kind = "io-glue"
reason = "a fixture: these stand for functions with nothing to decide"
''', tags, tests, full=True, lean=lean)
    assert result["ok"], corr.render_gaps(result)
    assert result["functions"] == {"complete": 2, "out-of-scope": 3}
    assert corr.render_gaps(result).startswith("strict: OK")


def test_strict_gate_module_filter(tmp_path):
    result = _gate(tmp_path, "", [], {})
    assert result["functions"]["unmirrored"] == 5
    scope = _scope(tmp_path, "")
    index = corr.LeanIndex({})
    other = corr.strict_gaps([], index, {}, _sample_coverage(False), scope,
                             only=["logic.elsewhere"], modules=SAMPLE)
    assert other["ok"] and other["functions"] == {}


def test_extracted_functions_counts_only_translated_code(tmp_path):
    """Extracted functions count as complete; constants and import-time inputs are not functions,
    and refused ones are not extracted."""
    import json as _json

    from scripts import correspondence as c

    manifest = tmp_path / "manifest.json"
    manifest.write_text(_json.dumps({"functions": {
        "m.f": {"ok": True, "kind": "function"},
        "m.C.g": {"ok": True, "kind": "method"},
        "m.X": {"ok": True, "kind": "const"},
        "m.Y": {"ok": True, "kind": "global"},
        "m.h": {"ok": False, "reason_key": "with"},
    }}))
    assert c.extracted_functions(manifest) == {"m.f", "m.C.g"}
    assert c.extracted_functions(tmp_path / "missing.json") == set()
