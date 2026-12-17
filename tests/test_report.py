"""The data-assembly layer of the verified-SE report (scripts/report/): link resolution,
branch marks, history, and the model built from a small hand-made set of inputs."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "scripts" / "report"


def _load(name: str):
    """A module of scripts/report/, imported under the package name `autose_report`
    (the folder is not on sys.path: `scripts/trace.py` would shadow the stdlib's trace)."""
    if "autose_report" not in sys.modules:
        spec = importlib.util.spec_from_file_location(
            "autose_report", PACKAGE / "__init__.py", submodule_search_locations=[str(PACKAGE)])
        assert spec and spec.loader
        pkg = importlib.util.module_from_spec(spec)
        sys.modules["autose_report"] = pkg
        spec.loader.exec_module(pkg)
    return importlib.import_module(f"autose_report.{name}")


assemble = _load("assemble")
covdata = _load("covdata")
inputs = _load("inputs")
cli = _load("cli")


# -- link resolution --------------------------------------------------------------------------


def _index():
    return assemble.NameIndex(
        functions={"logic.memory.Store.put", "logic.memory.clamp"},
        classes={"logic.memory.Store"},
        modules={"logic.memory"},
        all_modules={"logic.memory", "logic.other", "tui.app"},
        members={"logic.memory.LIMIT"})


@pytest.mark.parametrize("name,kind,href", [
    ("logic.memory.Store.put", "function", "fn/logic.memory.Store.put.html"),
    ("logic.memory.Store", "class", "mod/logic.memory.html#logic.memory.Store"),
    ("logic.memory", "module", "mod/logic.memory.html"),
    ("logic.memory.LIMIT", "member", "mod/logic.memory.html"),
    ("logic.memory.Gone", "unresolved", None),
    ("logic.other.f", "unresolved", None),
    ("nowhere.at_all", "unresolved", None),
])
def test_a_claims_python_name_resolves_to_the_narrowest_page(name, kind, href):
    got = assemble.resolve_python(name, _index())
    assert (got["kind"], got["href"]) == (kind, href)


def test_the_module_of_a_name_is_the_longest_matching_module():
    index = assemble.NameIndex(all_modules={"logic", "logic.common", "logic.common.tools"})
    assert index.module_of("logic.common.tools.shell_run") == "logic.common.tools"
    assert index.module_of("logic.commonplace") == "logic"


def test_issue_references_keep_only_known_numbers():
    text = "fixed by nitheesh-me/autose#29, see #102 and #9999 (not an issue)"
    assert assemble.issue_refs(text, {29, 102}) == [29, 102]
    assert assemble.issue_refs(text, None) == [29, 102, 9999]


def test_a_pr_addresses_its_closing_references_branch_numbers_and_title_numbers():
    pr = {"number": 203, "headRefName": "fix/8-21-161-loop-bounds", "closes": [5],
          "title": "Bound the loops (#8)"}
    assert assemble.pr_issue_numbers(pr) == [5, 8, 21, 161]
    assert assemble.pr_issue_numbers({"number": 7, "headRefName": "docs/rules-round3",
                                      "title": "Rules"}) == []


# -- branch marks -------------------------------------------------------------------------------


def _fc(**kw):
    return covdata.FileCoverage(**kw)


def test_branch_marks_tell_hit_partial_missed_and_neutral_lines_apart():
    # 10 def f(x):
    # 11     """doc"""
    # 12     if x:
    # 13         return 1
    # 14     return 2
    fc = _fc(statements={12, 13, 14}, executed={12, 13},
             arcs_hit={(12, 13)}, arcs_missed={(12, 14)})
    marks = assemble.branch_marks(10, 14, 12, fc)
    assert [m["mark"] for m in marks] == ["", "", "partial", "hit", "missed"]
    assert marks[2]["missed"] == ["L14"]


def test_an_exit_arc_never_taken_reads_as_exit():
    fc = _fc(statements={3}, executed={3}, arcs_hit={(3, 4)}, arcs_missed={(3, -1)})
    assert assemble.branch_marks(3, 3, 3, fc)[0]["missed"] == ["exit"]


def test_nested_functions_and_out_of_scope_functions_are_marked_whole():
    fc = _fc(statements={2, 3, 4}, executed={2})
    marks = assemble.branch_marks(1, 4, 2, fc, inner=[(3, 4)])
    assert [m["mark"] for m in marks] == ["", "hit", "inner", "inner"]
    oos = assemble.branch_marks(1, 4, 2, fc, out_of_scope=True)
    assert [m["mark"] for m in oos] == ["", "oos", "oos", "oos"]


def test_a_pragma_line_is_measured_like_any_other_and_flagged():
    fc = _fc(statements={2}, executed=set(), excluded={2})
    (mark,) = assemble.branch_marks(2, 2, 2, fc)
    assert mark["mark"] == "missed" and mark["pragma"] is True


def test_with_no_coverage_data_lines_carry_no_mark():
    assert {m["mark"] for m in assemble.branch_marks(1, 5, 2, None)} == {""}


def test_coverage_analysis_joins_recorded_arcs_with_the_possible_ones():
    pytest.importorskip("coverage")
    source = "def f(x):\n    if x:\n        return 1\n    return 2  # pragma: no cover\n"
    # f(True) ran: line 1 (def), 2, 3
    fc = covdata.analyse(source, {1, 2, 3}, {(-1, 1), (1, -1), (-2, 2), (2, 3), (3, -2)})
    assert fc.statements == {1, 2, 3, 4}
    assert fc.missing == {4}
    assert (2, 3) in fc.arcs_hit and (2, 4) in fc.arcs_missed
    assert fc.excluded == {4}


@pytest.mark.parametrize("ctx,test", [
    ("tests.model.test_differential_x.test_y", "tests/model/test_differential_x.py::test_y"),
    ("tests.test_a.TestB.test_c", "tests/test_a.py::TestB::test_c"),
    ("hypothesis.internal.conjecture.engine.ConjectureRunner.test_function", "hypothesis"),
    ("", None),
])
def test_coverage_contexts_name_the_test(ctx, test):
    assert covdata.context_test(ctx) == test


def test_a_data_file_from_another_checkout_maps_to_src():
    assert covdata.relative_src("/tmp/wt/src/logic/x.py") == "src/logic/x.py"
    assert covdata.relative_src("src/gui/y.py") == "src/gui/y.py"
    assert covdata.relative_src("/usr/lib/python3/site.py") is None


# -- history ------------------------------------------------------------------------------------


def _entry(commit, proved, branch=None):
    stats = {"proved": proved}
    if branch is not None:
        stats["branch_pct"] = branch
    return assemble.history_entry(commit, "2026-12-12 10:00", stats)


def test_the_first_run_has_no_trend():
    history, previous = assemble.update_history([], _entry("a", 10))
    assert len(history) == 1 and previous is None
    assert assemble.trends(history[-1], previous) == {"proved": None}


def test_the_trend_compares_with_the_last_run_at_another_commit():
    history, _ = assemble.update_history([], _entry("a", 10, 50.0))
    history, previous = assemble.update_history(history, _entry("b", 12, 49.5))
    assert previous["commit"] == "a"
    assert assemble.trends(history[-1], previous) == {"proved": 2, "branch_pct": -0.5}


def test_a_rerun_at_the_same_commit_replaces_its_entry_and_keeps_the_baseline():
    history, _ = assemble.update_history([], _entry("a", 10))
    history, _ = assemble.update_history(history, _entry("b", 11))
    history, previous = assemble.update_history(history, _entry("b", 13))
    assert [h["commit"] for h in history] == ["a", "b"]
    assert previous["commit"] == "a"
    assert assemble.trends(history[-1], previous)["proved"] == 3


def test_a_statistic_missing_on_either_side_has_no_trend():
    _, previous = assemble.update_history([_entry("a", 10)], _entry("b", 11, 40.0))
    assert assemble.trends(_entry("b", 11, 40.0), previous)["branch_pct"] is None


def test_history_is_capped():
    history: list = []
    for i in range(70):
        history, _ = assemble.update_history(history, _entry(str(i), i), limit=60)
    assert len(history) == 60 and history[0]["commit"] == "10"


# -- inputs ---------------------------------------------------------------------------------------


LEAN = """namespace AutoSE.Memory

/-- The store keeps at most `cap` items. -/
theorem put_bounded (s : Store) (x : Nat) :
    let t := put s x
    t.items.length ≤ s.cap := by
  simp [put]

def put (s : Store) (x : Nat) : Store :=
  { s with items := (x :: s.items).take s.cap }

end AutoSE.Memory
"""


def _lean(tmp_path):
    path = tmp_path / "spec" / "AutoSEModel" / "Memory.lean"
    path.parent.mkdir(parents=True)
    path.write_text(LEAN, encoding="utf-8")
    return inputs.LeanSources.load(tmp_path)


def test_lean_declarations_are_found_by_full_and_short_name(tmp_path):
    lean = _lean(tmp_path)
    d = lean.find("AutoSE.Memory.put_bounded")
    assert d is not None and d.line == 4 and d.kind == "theorem"
    assert lean.find("put").name == "AutoSE.Memory.put"


def test_a_theorem_statement_stops_at_its_proof_not_at_a_let(tmp_path):
    lean = _lean(tmp_path)
    stmt = lean.statement("spec/AutoSEModel/Memory.lean", 4)
    assert stmt.splitlines()[-1].strip() == "t.items.length ≤ s.cap"
    assert "let t := put s x" in stmt
    assert lean.docstring("spec/AutoSEModel/Memory.lean", 4) == \
        "The store keeps at most `cap` items."


def test_a_lean_block_runs_from_its_docstring_to_the_next_declaration(tmp_path):
    lean = _lean(tmp_path)
    start, lines = lean.block("spec/AutoSEModel/Memory.lean", 4)
    assert start == 3 and lines[0].startswith("/--") and lines[-1].strip() == "simp [put]"


def test_scope_md_groups_are_read_from_the_groups_table():
    text = """# Scope

## Groups

| Group | Claims | Theory needed | Tie | Effort | Outcome |
|---|---|---|---|---|---|
| Static code facts (2) | DR-002.c1, CODE.failure-message | new | ast | S | in |
| Stays out: Pro edition (1) | DR-004.c6 | - | - | - | stays out |

## Claims

| Claim | Group |
|---|---|
| DR-002.c1 | B |
"""
    groups = inputs.load_scope_md(text)
    assert [g["name"] for g in groups] == ["Static code facts", "Stays out: Pro edition"]
    assert groups[0]["claims"] == ["DR-002.c1", "CODE.failure-message"]
    assert groups[1]["outcome"] == "stays out"
    assert inputs.load_scope_md(None) == []


def test_the_scope_file_lists_modules_and_functions(tmp_path):
    path = tmp_path / "functions.toml"
    path.write_text('[[module]]\nname = "tui.render"\nkind = "ui-layout"\nreason = "draws"\n\n'
                    '[[function]]\nnames = ["tui.keys.a", "tui.keys.b"]\nkind = "io-glue"\n'
                    'reason = "reads keys"\n', encoding="utf-8")
    scope = inputs.load_scope_functions(path)
    assert scope["tui.render"]["whole"] == "module"
    assert scope["tui.keys.b"] == {"kind": "io-glue", "reason": "reads keys", "whole": "function"}
    assert inputs.load_scope_functions(tmp_path / "absent.toml") == {}


# -- the model from a small set of inputs -------------------------------------------------------


SRC = '''def clamp(x, cap):
    """Keep x at most cap."""
    if x > cap:
        return cap
    return x


def helper(x):
    return x + 1
'''


def _inputs(tmp_path) -> assemble.Inputs:
    lean = _lean(tmp_path)
    corr = {
        "commit": "abc",
        "part1": {"drs": [{"dr": "DR-001", "title": "Bounded", "claims": [
            {"id": "DR-001.c1", "status": "proved", "kind": "bound", "quote": "A store is capped.",
             "theorems": [{"decl": "AutoSE.Memory.put_bounded",
                           "file": "spec/AutoSEModel/Memory.lean", "line": 4, "axioms": []}],
             "python": ["logic.memory.clamp"],
             "differential_tests": ["test_differential_memory.py::test_clamp"]},
            {"id": "DR-001.c2", "status": "unmodelled", "kind": "safety",
             "quote": "The helper increments its argument by one.", "theorems": [],
             "python": ["logic.memory.Gone"], "differential_tests": []}]}],
            "flags": {"no_theorem": ["DR-001.c2"]}, "totals": {}},
        "part2": {"modules": [{"module": "logic.memory", "file": "src/logic/memory.py",
                               "loc": 9, "classes": [], "totals": {}, "functions": [
            {"python": "logic.memory.clamp", "line": 1, "class": None,
             "mirrored_by": [{"decl": "AutoSE.Memory.put",
                              "file": "spec/AutoSEModel/Memory.lean", "line": 9}],
             "differential_tests": ["test_differential_memory.py::test_clamp"],
             "coverage": {"measured": True, "branches": {"hit": 1, "total": 2}}},
            {"python": "logic.memory.helper", "line": 8, "class": None, "mirrored_by": [],
             "differential_tests": [], "coverage": {"measured": True}}]}],
            "totals": {"functions": 2, "functions_mirrored": 1, "mirrors_diff_tested": 1,
                       "branches": {"hit": 1, "total": 2}}},
    }
    claim_files = {"DR-001": {"dr": "DR-001", "title": "Bounded", "file": "", "status": "",
                              "toml": "spec/claims/DR-001.toml", "claims": [
        {"id": "DR-001.c1", "quote": "A store is capped.", "kind": "bound", "scope": "model",
         "python": ["logic.memory.clamp"]},
        {"id": "DR-001.c2", "quote": "The helper increments its argument by one.",
         "kind": "safety", "scope": "model", "python": ["logic.memory.Gone"]}]}}
    src = inputs.PySource("src/logic/memory.py", SRC.splitlines(),
                          {"clamp": "Keep x at most cap.", "helper": ""})
    fc = covdata.FileCoverage(statements={3, 4, 5, 9}, executed={3, 5, 9},
                              arcs_hit={(3, 5)}, arcs_missed={(3, 4)},
                              contexts={3: {"tests/model/test_differential_memory.py::test_clamp"},
                                        9: {"tests/model/test_differential_memory.py::test_clamp"}})
    tests = [inputs.TestFunction(
        "tests/model/test_differential_memory.py::test_clamp",
        "tests/model/test_differential_memory.py", "test_clamp", 5, ["DR-001.c1"], [12],
        ["logic.memory.clamp"], False, True)]
    github = {"issues": [{"number": 12, "title": "Clamp", "state": "CLOSED", "url": "u12"}],
              "prs": [{"number": 30, "title": "Clamp (#12)", "state": "MERGED", "url": "u30",
                       "headRefName": "fix/12-clamp", "closes": []}]}
    return assemble.Inputs(
        commit="abc", generated="now", coverage_json=None, correspondence=corr,
        claim_files=claim_files, decision_records={}, lean=lean,
        python={"src/logic/memory.py": src},
        all_modules={"logic.memory": "src/logic/memory.py"}, tests=tests, github=github,
        git_prs={}, git_issue_commits={}, scope_groups=[], scope_functions={},
        filecov={"src/logic/memory.py": fc}, history=[])


def test_the_model_links_claims_functions_theorems_tests_and_issues(tmp_path):
    model = assemble.build(_inputs(tmp_path))
    c1 = model["claims"]["DR-001.c1"]
    assert c1["theorems"][0]["statement"].startswith("theorem put_bounded")
    assert c1["theorems"][0]["url"].endswith("/blob/abc/spec/AutoSEModel/Memory.lean#L4")
    assert c1["python"][0]["kind"] == "function"
    assert c1["tests"] == ["tests/model/test_differential_memory.py::test_clamp"]
    assert c1["issues"] == [12]  # from the test's docstring
    assert model["prs"]["30"]["issues"] == [12] and model["prs"]["30"]["claims"] == ["DR-001.c1"]
    clamp = model["functions"]["logic.memory.clamp"]
    assert clamp["claims"] == ["DR-001.c1"]
    assert clamp["differential_tests"] == ["tests/model/test_differential_memory.py::test_clamp"]
    assert [m["mark"] for m in clamp["marks"]] == ["", "", "partial", "missed", "hit"]
    assert model["lean_blocks"]["AutoSE.Memory.put"]["lines"][0].startswith("def put")


def test_the_model_flags_names_it_cannot_resolve(tmp_path):
    model = assemble.build(_inputs(tmp_path))
    dr = model["drs"][0]
    assert dr["counts"] == {"proved": 1, "refuted": 0, "unmodelled": 1, "out-of-scope": 0}
    assert dr["settled_pct"] == 50.0
    flags = {f["flag"] for f in dr["flags"]}
    assert "in scope, no theorem" in flags
    assert any("logic.memory.Gone" in f for f in flags)


def test_missing_links_find_unnamed_functions_and_unmirrored_ones_a_test_runs(tmp_path):
    model = assemble.build(_inputs(tmp_path))
    missing = model["missing"]
    assert missing["unclaimed"] == {"logic.memory": ["logic.memory.helper"]}
    assert missing["exercised_unmirrored"] == [
        {"function": "logic.memory.helper",
         "tests": ["tests/model/test_differential_memory.py::test_clamp"]}]
    # the unmodelled claim's quote reads like the helper's name
    assert [(s["claim"], s["function"]) for s in missing["semantic"]] == \
        [("DR-001.c2", "logic.memory.helper")]


def test_the_graph_and_matrix_carry_every_link(tmp_path):
    model = assemble.build(_inputs(tmp_path))
    edges = {(a, b) for a, b, _ in model["graph"]["edges"]}
    assert ("dr:DR-001", "claim:DR-001.c1") in edges
    assert ("claim:DR-001.c1", "lean:AutoSE.Memory.put_bounded") in edges
    assert ("py:logic.memory.clamp", "lean:AutoSE.Memory.put") in edges
    assert ("issue:12", "claim:DR-001.c1") in edges and ("pr:30", "issue:12") in edges
    cell = model["matrix"]["cells"]["DR-001"]["logic.memory"]
    assert cell["claims"] == ["DR-001.c1"] and (cell["b_hit"], cell["b_total"]) == (1, 2)


def test_the_pages_render_with_no_broken_links(tmp_path):
    render = _load("render")
    model = assemble.build(_inputs(tmp_path))
    out = tmp_path / "out"
    cli.copy_assets(ROOT, out)
    site = render.Site(model, out)
    site.all()
    assert (out / "index.html").exists() and (out / "fn" / "logic.memory.clamp.html").exists()
    assert cli.check_links(out) == []


def test_the_link_checker_finds_a_missing_page_and_anchor(tmp_path):
    (tmp_path / "a.html").write_text('<a href="b.html#x">b</a><a href="#y">y</a><p id="z">',
                                     encoding="utf-8")
    (tmp_path / "b.html").write_text('<p id="w">', encoding="utf-8")
    problems = cli.check_links(tmp_path)
    assert len(problems) == 2


def test_grammar_coverage_charges_nodes_to_the_innermost_definition(tmp_path):
    """A node counts as translated when the innermost manifest definition holding it translated;
    classes count by their own translation, and a direct refusal is charged to its production."""
    from scripts.report import ast_coverage

    (tmp_path / "src").mkdir()
    (tmp_path / "src" / "m.py").write_text(
        "class C:\n"                      # 1
        "    pass\n"                      # 2
        "def ok(x):\n"                    # 3
        "    return x + 1\n"              # 4
        "def bad(xs):\n"                  # 5
        "    return sorted(xs, key=lambda v: -v)\n")  # 6
    man = {"functions": {
        "m.ok": {"module": "m", "line": 3, "end_line": 4, "ok": True},
        "m.bad": {"module": "m", "line": 5, "end_line": 6, "ok": False, "reason_key": "lambda",
                  "reason": "lambda (line 6)"},
    }, "types": {"m.C": {"module": "m", "ok": True}}}
    cov = ast_coverage.compute(tmp_path, man)
    rows = {r["production"]: r for g in cov["groups"] for r in g["rows"]}
    assert (rows["BinOp"]["translated"], rows["BinOp"]["total"]) == (1, 1)
    assert (rows["Lambda"]["translated"], rows["Lambda"]["total"], rows["Lambda"]["refused_directly"]) == (0, 1, 1)
    assert (rows["Return"]["translated"], rows["Return"]["total"]) == (1, 2)
    assert (rows["ClassDef"]["translated"], rows["ClassDef"]["total"]) == (1, 1)
    assert rows["Lambda"]["total"] and not rows["Lambda"]["translated"]
    assert cov["productions_supported"] >= 3


def test_squarify_fills_the_rectangle_in_proportion():
    """Each tile's area is its share of the whole, and the tiles stay inside the rectangle."""
    from scripts.report.treemap import squarify

    weights = [6, 6, 4, 3, 2, 2, 1]
    tiles = squarify(weights, (0, 0, 600, 400))
    total = 600 * 400
    for w, (x, y, tw, th) in zip(weights, tiles, strict=True):
        assert abs(tw * th - total * w / sum(weights)) < 1e-6
        assert x >= -1e-9 and y >= -1e-9 and x + tw <= 600 + 1e-9 and y + th <= 400 + 1e-9
    assert abs(sum(tw * th for _, _, tw, th in tiles) - total) < 1e-6


@pytest.mark.skipif(sys.version_info[:2] != (3, 11),
                    reason="the vendored grammar is Python 3.11's; newer tokenizers differ (f-strings, ASYNC)")
def test_grammar_coverage_counts_alternatives_by_definition(tmp_path):
    """The grammar parser charges each matched alternative to the definition holding it (the
    modelled view): a `with` in a refused function is an unmodelled match of with_stmt, a `return`
    in a translated one a modelled match of return_stmt. Every rule is drawn, used or not, and an
    optional part that never occurs is marked."""
    from scripts.report import grammar_coverage

    (tmp_path / "src").mkdir()
    (tmp_path / "src" / "m.py").write_text(
        "def ok(x):\n"
        "    return x + 1\n"
        "def bad(p):\n"
        "    with p:\n"
        "        pass\n")
    man = {"functions": {
        "m.ok": {"module": "m", "line": 1, "end_line": 2, "ok": True},
        "m.bad": {"module": "m", "line": 3, "end_line": 5, "ok": False},
    }, "types": {}}
    cov = grammar_coverage.compute(tmp_path, man, None, tmp_path / "cache")
    rules = {r["name"]: r for r in cov["rules"]}
    assert rules["return_stmt"]["m"] == [1, 1]
    assert rules["with_stmt"]["m"] == [0, 1]
    assert "railroad-diagram" in rules["with_stmt"]["svg"] and "railroad-diagram" in rules["lambdef"]["svg"]
    assert rules["lambdef"]["m"] == [0, 0]
    # `with p:` has no `TYPE_COMMENT`: that optional part never occurs.
    assert "part m-none" in rules["with_stmt"]["svg"]
    assert not any(r["name"].startswith("invalid_") for r in cov["rules"])
