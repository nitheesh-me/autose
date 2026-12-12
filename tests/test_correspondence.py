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
