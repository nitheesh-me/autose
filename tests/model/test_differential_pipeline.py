"""The Pipeline mirrors (`spec/AutoSEModel/Pipeline/`) agree with the Python they model.

Pure functions are compared on generated inputs. Structural facts the theorems rest on are
recomputed from `src/` and compared with the fact table the model holds (`pipeline_facts`).

Not differentially tested, and why: `Runner.runStageFrom`, `Runner.reviewPlan` and
`Runner.runR` model `StagedWorkflow._run_stage`, `_review_plan` and `stream`, whose inputs are a
model's replies and a reviewer's answers. Driving them needs a scripted model per case; the #37
case they carry is run end to end in `test_findings_pipeline.py`, the #130 cases (the same
failure five times, a changing one, a configured cap) in `tests/test_limits.py`, and the other
paths are the `tests/test_staged_workflow.py` DR-045 tests.
"""

from __future__ import annotations

import ast
import dataclasses
import inspect
import re
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.classifier import TaskClassifier  # noqa: E402
from logic.common.changes import ABSENT, ChangeJournal, fingerprint  # noqa: E402
from logic.common.memory import RequestMemory  # noqa: E402
from logic.common.workspace import Workspace, WorkspaceEscapeError  # noqa: E402
from logic.limits import count_limit, duration_limit, is_unlimited  # noqa: E402
from logic.persistence import TurnRecord  # noqa: E402
from logic.prompt_overrides import resolve_prompt  # noqa: E402
from logic.requirements import (  # noqa: E402
    EXECUTE_STATUSES,
    PLAN_STATUSES,
    VALIDATE_STATUSES,
    Requirement,
    RequirementsFormatError,
    as_payload,
    format_requirements,
    keep_planned_text,
    parse_requirements,
    require_same_ids,
    strip_requirements_section,
    summarise,
    unverified_ids,
)
from logic.workflows.named_files import (  # noqa: E402
    _PATH_LIKE,
    named_files,
    named_files_section,
    path_tokens,
)
from logic.workflows.run_changes import _as_on_disk, run_changes  # noqa: E402
from logic.workflows.staged import (  # noqa: E402
    _FINISHED,
    _failure_reason,
    _retry_pause,
    _text_kept_feedback,
)

from .conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=300, deadline=None)
SRC = Path(__file__).resolve().parents[2] / "src"

# -- the ledger parser ----------------------------------------------------------

HEADINGS = ["## REQUIREMENTS STATUS", "## REQUIREMENTS STATUS", "### requirements status:", "## **Requirements Status**",
            "# REQUIREMENTS STATUS", "####### REQUIREMENTS STATUS", "## REQUIREMENTS  STATUS"]
OTHER = ["The plan.", "", "## Notes", "### Approach", "VERDICT: PASS", "Thanks.",
         "- not an item", "- R1 Implemented — x", "* R2 [Verified]", "  ", "\t"]
IDS = st.sampled_from(["R1", "R2", "R3", "R1.a", "R-3", "r1", "X1", "R1", "R"])
RAW_STATUS = st.sampled_from(["Not Started", "not started", "IMPLEMENTED", "Implemented",
                              "In progress", "Blocked", "Verified", "verified", " Failed ",
                              "Unverified", "Done", "", "Verified]"])
SEPS = st.sampled_from(["—", "–", "-", ":", "--"])
BODIES = st.sampled_from(["a", "add retry", "x — Evidence: src/a.py", "y - evidence: ran it",
                          "z – EVIDENCE:  t", "w Evidence: no sep", "v — Evidence:", "u -Evidence: q",
                          "t  —  Evidence: two spaces", "s — Evidence: a — Evidence: b"])


@st.composite
def item_line(draw):
    lead = draw(st.sampled_from(["", " ", "\t"]))
    bullet = draw(st.sampled_from(["-", "*", "+"]))
    gap = draw(st.sampled_from([" ", "  ", "\t", ""]))
    star = draw(st.sampled_from(["", "**"]))
    ident = draw(IDS)
    space = draw(st.sampled_from([" ", "", "  "]))
    status = draw(RAW_STATUS)
    sep = draw(SEPS)
    body = draw(BODIES)
    trail = draw(st.sampled_from(["", " "]))
    return f"{lead}{bullet}{gap}{star}{ident}{star}{space}[{status}] {sep} {body}{trail}"


@st.composite
def good_item(draw, vocab):
    status = draw(st.sampled_from(sorted(vocab)))
    status = draw(st.sampled_from([status, status.lower(), status.upper(), f" {status} "]))
    bullet = draw(st.sampled_from(["-", "*"]))
    star = draw(st.sampled_from(["", "**"]))
    ident = draw(st.sampled_from(["R1", "R2", "R3", "R1.a", "R-3"]))
    sep = draw(st.sampled_from(["—", "–", "-"]))
    body = draw(BODIES)
    return f"{bullet} {star}{ident}{star} [{status}] {sep} {body}"


@st.composite
def ledger_text(draw, vocab=frozenset({"Implemented"})):
    lines = draw(st.lists(st.sampled_from(OTHER), max_size=2))
    for _ in range(draw(st.integers(0, 2))):
        lines.append(draw(st.sampled_from(HEADINGS)))
        lines.extend(draw(st.lists(st.one_of(good_item(vocab), good_item(vocab), item_line(),
                                             st.sampled_from(OTHER)), max_size=5)))
    return "\n".join(lines) + draw(st.sampled_from(["", "\n"]))


VOCABS = {"plan": PLAN_STATUSES, "execute": EXECUTE_STATUSES, "validate": VALIDATE_STATUSES}


def _py_parse(text, allowed):
    try:
        return {"ok": [{"id": r.id, "description": r.description, "status": r.status,
                        "evidence": r.evidence} for r in parse_requirements(text, allowed_statuses=allowed)]}
    except RequirementsFormatError as exc:
        message = str(exc)
        for needle, kind in (("Missing the", "missing_heading"), ("Malformed", "malformed"),
                             ("Duplicate", "duplicate"), ("has status", "bad_status"),
                             ("empty", "empty")):
            if needle in message:
                return kind
        raise


@mirrors("logic.requirements.parse_requirements")
@SETTINGS
@given(data=st.data(), stage=st.sampled_from(sorted(VOCABS)))
def test_parse_requirements(model, data, stage):
    allowed = sorted(VOCABS[stage])
    text = data.draw(ledger_text(VOCABS[stage]))
    lean = model("pipeline_parse", text=text, allowed=allowed)
    py = _py_parse(text, allowed)
    if isinstance(py, str):
        assert lean.get("error") == py
    else:
        assert lean == py


REQS = st.lists(st.builds(lambda i, d, s, e: Requirement(i, d, s, e),
                          st.sampled_from(["R1", "R2", "R1.a"]), st.sampled_from(["add retry", "x", ""]),
                          st.sampled_from(["Verified", "Failed", "Implemented", "Not Started", "Blocked"]),
                          st.sampled_from(["", "ran it", "src/a.py"])), max_size=5)


def _lean_reqs(reqs):
    return [{"id": r.id, "description": r.description, "status": r.status, "evidence": r.evidence}
            for r in reqs]


@mirrors("logic.requirements.Requirement.is_verified")
@mirrors("logic.requirements.Requirement.render")
@mirrors("logic.requirements.format_requirements")
@mirrors("logic.requirements.as_payload")
@mirrors("logic.requirements.summarise")
@mirrors("logic.requirements.unverified_ids")
@SETTINGS
@given(reqs=REQS)
def test_ledger_rendering(model, reqs):
    lean = model("pipeline_ledger_render", reqs=_lean_reqs(reqs))
    assert lean == {
        "verified": [r.is_verified for r in reqs],
        "format": format_requirements(reqs),
        "payload": [list(p.values()) for p in as_payload(reqs)],
        "summary": summarise(reqs),
        "unverified": unverified_ids(reqs),
    }
    assert all(list(p) == ["id", "status", "description", "evidence"] for p in as_payload(reqs))


@mirrors("logic.requirements.strip_requirements_section")
@SETTINGS
@given(data=st.data())
def test_strip_requirements_section(model, data):
    text = data.draw(ledger_text(VOCABS["execute"]))
    assert model("pipeline_strip_section", text=text) == strip_requirements_section(text)


@mirrors("logic.workflows.review.PlanDecision.approve")
@mirrors("logic.workflows.review.PlanDecision.revise")
@mirrors("logic.workflows.review.PlanDecision.edit")
@mirrors("logic.workflows.review.PlanDecision.stop")
@SETTINGS
@given(action=st.sampled_from(["approve", "revise", "edit", "stop", "stop_default"]),
       text=st.text(alphabet="ab \n", max_size=5))
def test_plan_decision(model, action, text):
    from logic.workflows.review import PlanDecision

    made = {"approve": PlanDecision.approve, "revise": lambda: PlanDecision.revise(text),
            "edit": lambda: PlanDecision.edit(text), "stop": lambda: PlanDecision.stop(text),
            "stop_default": PlanDecision.stop}[action]()
    assert model("pipeline_plan_decision", action=action, text=text) == {
        "action": made.action, "feedback": made.feedback, "plan": made.plan}


@mirrors("logic.requirements.require_same_ids")
@SETTINGS
@given(expected=st.lists(IDS, max_size=4, unique=True), actual=st.lists(IDS, max_size=4, unique=True))
def test_require_same_ids(model, expected, actual):
    lean = model("pipeline_same_ids", expected=expected, actual=actual)
    try:
        require_same_ids([Requirement(i, "d", "x") for i in expected],
                         [Requirement(i, "d", "x") for i in actual])
        assert lean is None
    except RequirementsFormatError as exc:
        assert lean is not None
        message = str(exc)
        assert ("dropped" in message) == bool(lean["missing"])
        assert ("invented" in message) == bool(lean["added"])
        assert set(lean["missing"]) == set(expected) - set(actual)
        assert set(lean["added"]) == set(actual) - set(expected)


_TEXT = st.text(alphabet="ab \t\n\r\x0b\x0c\x1c\x1d\x1e\x1f", max_size=6)


@mirrors("logic.requirements.keep_planned_text")
@mirrors("logic.workflows.staged._text_kept_feedback")
@SETTINGS
@given(planned=st.lists(st.tuples(st.sampled_from(["R1", "R2", "R3"]), _TEXT), max_size=3,
                        unique_by=lambda item: item[0]),
       actual=st.lists(st.tuples(st.sampled_from(["R1", "R2", "R3", "R4"]), _TEXT,
                                 st.sampled_from(["Implemented", "Verified"]),
                                 st.sampled_from(["", "a.py"])), max_size=4))
def test_keep_planned_text(model, planned, actual):
    """#6: the plan's text is kept, the stage's status and evidence taken, differences noted."""
    plan_reqs = [Requirement(i, d, "Not Started") for i, d in planned]
    stage_reqs = [Requirement(i, d, s, e) for i, d, s, e in actual]
    kept, changed = keep_planned_text(plan_reqs, stage_reqs)
    lean = model("pipeline_keep_text",
                 planned=[{"id": r.id, "description": r.description, "status": r.status,
                           "evidence": r.evidence} for r in plan_reqs],
                 actual=[{"id": r.id, "description": r.description, "status": r.status,
                          "evidence": r.evidence} for r in stage_reqs])
    assert lean["kept"] == [{"id": r.id, "description": r.description, "status": r.status,
                             "evidence": r.evidence} for r in kept]
    assert lean["changed"] == changed
    assert lean["feedback"] == _text_kept_feedback(changed)


# -- the classifier ----------------------------------------------------------------

VOCAB = st.sampled_from(["forge", "Craft", "SPARK", "architecture", "architects", "redesign",
                         "refactor", "restructure", "implement", "feature", "bug", "trivial",
                         "simple", "question", "one", "line", "one-line", "this", "is", "a",
                         "change", "crafted", "sparkle", "bugfix",
                         # Unicode: `\w` and `str.lower` are Python's, not ASCII.
                         "forgeé", "spark日", "architecté", "SPAR\u212a", "ARCH\u0130TECT"])


@mirrors("logic.workflows.spark.SparkWorkflow._outcome")
@SETTINGS
@given(reason=st.sampled_from(["answered", "cancelled", "stalled", "round_cap",
                               "context_thrashing"]),
       cancel=st.booleans())
def test_spark_stop_reason(model, reason, cancel):
    """`Staged.sparkStopReason`: a stopped spark run is never `completed` (DR-030.c16, #5)."""
    from logic.common.agent import AgentResult
    from logic.workflows.base import WorkflowRequest
    from logic.workflows.spark import SparkWorkflow

    request = WorkflowRequest(prompt="p", workspace=Workspace.at(Path.cwd()), model=None,
                              events=None, approval_gate=None)
    if cancel:
        request.cancel.request("stop")
    outcome = SparkWorkflow._outcome(AgentResult(content="a", stop_reason=reason), request)
    assert model("pipeline_spark_stop_reason", reason=reason, cancel=cancel) == outcome.stop_reason


@mirrors("logic.classifier.TaskClassifier._scan")
@SETTINGS
@given(words=st.lists(VOCAB, max_size=6))
def test_scan(model, words):
    assert model("pipeline_scan", words=words) == TaskClassifier._scan(" ".join(words))


@mirrors("logic.classifier.TaskClassifier._read")
@SETTINGS
@given(json_tier=st.one_of(st.none(), st.sampled_from(["spark", "craft", "forge", "huge", "Forge "])),
       content=st.lists(VOCAB, max_size=4), reasoning=st.lists(VOCAB, max_size=4))
def test_read(model, json_tier, content, reasoning):
    classifier = TaskClassifier.__new__(TaskClassifier)
    if json_tier is not None:
        text = f'{{"tier": "{json_tier}"}}'
        lean_json = json_tier.strip().lower() if json_tier.strip().lower() in {"spark", "craft", "forge"} else None
        # The scan of a JSON reply sees only its value: `tier` and the braces are no hint.
        lean_content = [json_tier.strip()] if json_tier.strip() else []
    else:
        text = " ".join(content)
        lean_json = None
        lean_content = content
    py = classifier._read(text, reasoning=" ".join(reasoning))
    lean = model("pipeline_read", json=lean_json, content=lean_content, reasoning=reasoning)
    assert (lean["tier"], lean["source"]) == (py.tier, py.source)


# -- DR-069: named files ------------------------------------------------------------

PATH_WORDS = ["calc.py", "src/app/main.ts", "scripts/deploy", ".gitignore", "a.py.bak", "e.g.", "x",
              "edit", "and", "(see", "util.py)", "../up.py", "v1.2.3", "-f", "/abs/p.py", "R1",
              "Makefile", "Makefile.", "MyMakefile", "Makefile-old", "Makefile/", "Makefile.am",
              "GNUmakefile", ".env.local", "x-.cfg", ".a-b-", "...", "./bin/run", "scripts/",
              "and/or", "src/calc.py-old", "config.d/run", "//h.com/a", "a/b.", "-.x", ".",
              ".env", "config/.env", "./.env", "a/b/.env.local", ".github/workflows/ci", "a/-x"]
#: Words, or two of them run together with no space, so matches meet mid-run.
PATH_TEXT = st.lists(st.one_of(st.sampled_from(PATH_WORDS),
                               st.tuples(st.sampled_from(PATH_WORDS), st.sampled_from(PATH_WORDS))
                               .map("".join)),
                     max_size=6).map(" ".join)


@mirrors("logic.workflows.named_files.path_tokens")
@SETTINGS
@given(text=PATH_TEXT)
def test_path_tokens(model, text):
    # path_tokens scans each run once; it gives what findall over the whole text gives.
    assert path_tokens(text) == _PATH_LIKE.findall(text)
    assert model("pipeline_path_tokens", text=text) == path_tokens(text)


# -- what counts as the same failure, and the pause before a retry (#130) ----------

COMPLAINTS = st.one_of(
    st.sampled_from([
        "Missing the '## REQUIREMENTS STATUS' section. End the response with exactly one such "
        "section, one line per requirement.",
        "  missing  THE '##  Requirements Status'\tSECTION.\n", "Missing the '' section.",
        "Missing the '## X' sections", "Missing the '## X' section_2", "Missing the '## X' section",
        "missing the 'a' section-", "Missing the 'a'b' section.", "Malformed ledger line: '- R1 a'.",
        "Duplicate requirement ID: R1", "The requirements ledger is empty. List at least one.",
        "", " \x0b\x0c\x1c\x1f ", "the 'r1' artifact is 41233 characters",
        # #161: the model's quoted text, in a malformed line and in a refused status.
        "Malformed ledger line: '- R1 step 9 has no status'. Expected '- R1 [Status] — description'.",
        "MALFORMED  LEDGER LINE:", "Malformed ledger line", "Requirement R1 has status 'Done'; "
        "this stage may only use: Not Started.", "requirement  R2 has status ''; this stage may "
        "only use: Implemented, Not Started.", "Requirement R1 has status 'x; this stage may only "
        "use: Done'; this stage may only use: Not Started.", "Requirement R1 has status 'Done'",
        "Requirement  has status 'a'; this stage may only use: b", "Requirement R1 has status ;"
        " this stage may only use: ",
        "Duplicate requirement ID: R9", "duplicate requirement id:", "The requirement IDs changed: "
        "dropped R1; invented R8. Echo back exactly the IDs you were given.",
        "the 'plan' artifact is 61234 characters, over the 60000 limit for one stage output.",
        "the 'plan' artifact is  characters, over the 1 limit", "the '' artifact is 1 characters, "
        "over the 2 limit", "the 'a'b' artifact is 12 characters, over the",
        "the 'plan' artifact is 12x characters, over the 1 limit",
    ]),
    st.builds(
        lambda req, status, allowed: (f"Requirement {req} has status '{status}'; this stage may "
                                      f"only use: {allowed}."),
        st.sampled_from(["R1", "R2", "r1", "R1x"]),
        st.text(alphabet=st.sampled_from(list("Done'; :ab")), max_size=12),
        st.sampled_from(["Not Started", "Implemented, Not Started", "Done; this stage may only"
                         " use: X"]),
    ),
    st.builds(lambda line: f"Malformed ledger line: {line!r}. Expected '- R1 [Status] — description'.",
              st.text(alphabet=st.sampled_from(list("- R1ab'\"")), max_size=12)),
    st.builds(lambda name, n: f"the '{name}' artifact is {n} characters, over the 60000 limit.",
              st.sampled_from(["plan", "execution_summary", "a'b", ""]), st.integers(0, 10**6)),
    st.builds(lambda ids: f"The requirement IDs changed: {ids}. Echo back exactly the IDs.",
              st.text(alphabet=st.sampled_from(list("dropedinvt R1,;")), max_size=20)),
    st.text(alphabet=st.sampled_from(list("Missing the'#RQUIEMNTS sectoa_-.:1\t\n\r\x0b\x1d")),
            max_size=40),
)


@mirrors("logic.workflows.staged._failure_reason")
@SETTINGS
@given(complaint=COMPLAINTS)
def test_failure_reason(model, complaint):
    assert model("pipeline_failure_reason", complaint=complaint) == _failure_reason(complaint)


@mirrors("logic.workflows.staged._retry_pause")
@SETTINGS
@given(attempt=st.integers(min_value=1, max_value=50))
def test_retry_pause(model, attempt):
    assert model("pipeline_retry_pause", attempt=attempt) == _retry_pause(attempt)


FILES = {"calc.py": 10, "src/app/main.ts": 5000, "a.py.bak": 7000, "util.py": 3000, "v1.2.3": 11000,
         "scripts/deploy": 100, "Makefile": 50, ".gitignore": 20, "bin/run": 30, "and": 5,
         ".env": 5, "config/.env": 5}


#: A name that escapes the workspace (`WorkspaceEscapeError`), and one too long for the file
#: system (`is_file` raises `OSError`): `named_files` skips both.
ESCAPING = "../calc.py"
TOO_LONG = "a" * 300 + ".py"


@mirrors("logic.workflows.named_files.named_files")
@mirrors("logic.workflows.named_files.named_files_section")
@settings(max_examples=60, deadline=None)
@given(text=PATH_TEXT, present=st.sets(st.sampled_from(sorted(FILES))))
@example(text="calc.py util.py bin/run scripts/deploy a.py.bak",
         present={"calc.py", "util.py", "bin/run", "scripts/deploy", "a.py.bak"})  # a fifth file
@example(text="v1.2.3 util.py a.py.bak src/app/main.ts calc.py",
         present={"v1.2.3", "util.py", "a.py.bak", "src/app/main.ts", "calc.py"})  # over budget
@example(text=f"{ESCAPING} {TOO_LONG} calc.py", present={"calc.py"})
def test_named_files_section(model, tmp_path_factory, text, present):
    root = tmp_path_factory.mktemp("named")
    ws = Workspace.at(root)
    for name in present:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        # Lines of 50 characters: `read_file` cuts a line past 3000, so one long line would
        # never reach the 12,000-character budget.
        path.write_text(("x" * 49 + "\n") * (FILES[name] // 50 + 1))
    tokens = path_tokens(text)
    files = []
    for token in tokens:
        try:
            target = ws.resolve(token)
            if not target.is_file():
                continue
        except (WorkspaceEscapeError, OSError):  # the oracle is named_files' own clause
            continue
        files.append([token, ws.display(target)])
    from logic.common.tools.filesystem import read_file
    views = [{"path": shown, "length": len(read_file(shown, workspace=ws))} for _, shown in files]
    lean = model("pipeline_named_section", text=text, files=files, views=views)
    assert lean["named"] == named_files(text, ws)
    section = named_files_section(text, ws)
    if not lean["included"]:
        assert section == ""
    else:
        for shown in lean["included"]:
            assert read_file(shown, workspace=ws) in section
        for shown in set(lean["named"]) - set(lean["included"]):
            assert read_file(shown, workspace=ws) not in section


# -- DR-071: the run's diff ------------------------------------------------------------

SIZES = st.sampled_from([0, 1, 3, 4000, 6000, 9000])


@mirrors("logic.workflows.run_changes.run_changes")
@mirrors("logic.workflows.run_changes._differs")
@mirrors("logic.common.changes.file_fingerprint")
@settings(max_examples=60, deadline=None)
# #39: a file past the snapshot cap that a command put back.
@example(changes=[(4000, 6000, "restored", False)])
@given(changes=st.lists(st.tuples(SIZES, SIZES, st.sampled_from(["same", "changed", "deleted",
                                                                  "restored"]), st.booleans()),
                        max_size=4))
def test_run_changes(model, tmp_path_factory, changes):
    # Contents with no backticks: the model has none, so its fence is always three backticks
    # (GHSA-7gg8-mr46-3jw5); a longer fence's cost is checked in tests/test_run_changes.py.
    root = tmp_path_factory.mktemp("diff")
    ws = Workspace.at(root)
    journal = ChangeJournal(ws)
    contents = {}
    for i, (before, after, then, held) in enumerate(changes):
        name = f"f{i}.txt"
        b = b"b" * before + b"\n" if before else None
        a = b"a" * after + b"\n"
        if held:
            journal.record(name, before=b, after=a)
        else:
            # Past the snapshot cap: no content held, the fingerprints kept.
            journal.record(name, before=None, after=None, restorable=False,
                           before_print=fingerprint(b), after_print=fingerprint(a))
        disk = {"same": a, "changed": b"c\n", "deleted": None, "restored": b}[then]
        if disk is None:
            (root / name).unlink(missing_ok=True)
        else:
            (root / name).write_bytes(disk)
        contents[name] = (b, a, disk)
    held = journal.changes
    ids = {}

    def num(content):
        return None if content is None else ids.setdefault(content, len(ids))

    def print_num(value: str):
        if value == "":
            return None
        if value == ABSENT:
            return "absent"
        return next(num(c) for c in (b, a, disk) if c is not None and fingerprint(c) == value)

    payload = []
    for change in held:
        b, a, disk = contents[change.path]
        payload.append({
            "path": change.path, "before": num(change.before), "after": num(change.after),
            "restorable": change.restorable,
            "before_print": print_num(change.before_print),
            "after_print": print_num(change.after_print),
            "diff_len": len(_as_on_disk(change, ws).diff()),
            "disk": {"kind": "missing"} if disk is None else {"kind": "file", "content": num(disk)},
        })
    lean = model("pipeline_run_changes", journal=payload)
    section = run_changes(journal, ws).section
    if lean is None:
        assert section == ""
        return
    assert section
    if lean["shown"]:
        body = section.split("```diff\n", 1)[1].rsplit("\n```", 1)[0]
        assert len(body) == lean["fenced_len"]
    for path in lean["left_out"]:
        assert path in section.rsplit("Also changed", 1)[-1]


def test_run_changes_without_journal(model):
    assert model("pipeline_run_changes", journal=None) is None
    assert run_changes(None, Workspace.at(SRC)).section == ""


# -- DR-072: kept commands ----------------------------------------------------------------

TEXTS = st.lists(st.sampled_from(["Exit code: 0", "Exit code: -9", "Exit code: 12", "Exit code:",
                                  "exit code: 0", "ok", "\n", "Error: x", "Exit code: 3a", "-",
                                  " Exit code: 1", "STDERR:"]), max_size=4)


@mirrors("logic.workflows.staged._FINISHED")
@SETTINGS
@given(parts=TEXTS, sep=st.sampled_from(["\n", "", " "]), tail=st.sampled_from(["", "\n", "\n\n"]))
def test_finished(model, parts, sep, tail):
    text = sep.join(parts) + tail
    assert model("pipeline_finished", text=text) == bool(_FINISHED.search(text))


@mirrors("logic.common.tools.shell.run_command")
@settings(max_examples=25, deadline=None)
@given(out=st.sampled_from(["", "ok", "  ", "\n\n", "Exit code: 1"]),
       err=st.sampled_from(["", "boom", "\n"]), code=st.sampled_from([0, 1, 2, 127]))
def test_run_command_finished_is_kept(tmp_path_factory, out, err, code):
    """The model's `render (.ran …)` claim: a command that ran always ends in its exit code."""
    from logic.common.tools.shell import run_command
    root = tmp_path_factory.mktemp("cmd")
    script = root / "s.py"
    script.write_text(f"import sys\nsys.stdout.write({out!r})\nsys.stderr.write({err!r})\nsys.exit({code})\n")
    result = run_command("python3 s.py", workspace=Workspace.at(root))
    assert _FINISHED.search(result)


OPS = st.lists(st.one_of(
    st.tuples(st.just("cmd"), st.sampled_from(["pytest", "ls"]),
              st.sampled_from(["ok", "x" * 2500, "y" * 2000, "z" * 2001])),
    st.tuples(st.just("write"), st.sampled_from(["a.py", ""]), st.sampled_from(["Wrote a.py", "Error: no"]))),
    max_size=8)


@mirrors("logic.common.memory.RequestMemory.note_command")
@SETTINGS
@given(ops=OPS)
def test_note_commands(model, ops):
    memory = RequestMemory("p")
    for kind, a, b in ops:
        if kind == "cmd":
            memory.note_command(a, b)
        elif a and not b.startswith("Error:"):
            # `track_changes`' notifying wrapper.
            memory.note_file_changed(a)
    lean = model("pipeline_note_commands", ops=[list(op) for op in ops])
    assert [tuple(x) for x in lean] == list(memory.commands_since_change)


# -- limits, from_dict, resolve_prompt ---------------------------------------------------

@mirrors("logic.limits.count_limit")
@SETTINGS
@given(value=st.one_of(st.none(), st.integers(-3, 5)))
def test_limits(model, value):
    lean = model("pipeline_limits", value=value)
    assert lean["is_unlimited"] == is_unlimited(value)
    assert lean["count_limit"] == count_limit(value)
    assert lean["count_limit0"] == count_limit(value, minimum=0)
    assert lean["duration_limit"] == (None if duration_limit(value) is None else int(duration_limit(value)))


REQ = st.one_of(st.dictionaries(st.sampled_from(["id", "status", "description", "evidence", "x"]),
                                st.sampled_from(["R1", "Verified", "d", ""]), max_size=4),
                st.sampled_from(["R1", 3]))


@mirrors("logic.persistence.TurnRecord.from_dict")
@SETTINGS
@given(stored=st.one_of(st.none(), st.lists(REQ, max_size=3)))
def test_from_dict_requirements(model, stored):
    document = {"prompt": "p"}
    if stored is not None:
        document["requirements"] = stored
    record = TurnRecord.from_dict(document)
    lean = model("pipeline_from_dict", **({} if stored is None else {"requirements": stored}))
    assert lean == [[item[k] for k in ("id", "status", "description", "evidence")]
                    for item in record.requirements]


@mirrors("logic.prompt_overrides.resolve_prompt")
@SETTINGS
@given(override=st.one_of(st.none(), st.sampled_from(["", "  ", "custom", " x "])))
def test_resolve_prompt(model, override):
    py = resolve_prompt("validate", "DEFAULT", None if override is None else {"validate": override})
    args = {"default": "DEFAULT"} | ({} if override is None else {"override": override})
    assert model("pipeline_resolve_prompt", **args) == py


#: Template text with the characters `str.format` reads: braces, a field name, attribute and
#: index access, a conversion and a format spec.
TEMPLATES = st.text(st.sampled_from(list("{}xnz0.[]!r:>5 a")), max_size=12)
#: The placeholders given: a string, and an int (so `{n[0]}` is a `TypeError`).
PLACEHOLDERS = st.sampled_from([{}, {"x": "v"}, {"x": "v", "n": 7}])


def _formatted(template: str, values: dict) -> dict:
    """What `str.format` does with *template*, in the form the model's oracle takes."""
    try:
        return {"outcome": "ok", "text": template.format(**values)}
    except KeyError as exc:
        return {"outcome": "key", "text": str(exc.args[0])}
    except (ValueError, IndexError, AttributeError, TypeError) as exc:
        return {"outcome": "other", "text": str(exc)}


@mirrors("logic.prompt_overrides.format_prompt")
@mirrors("logic.prompt_overrides._known")
@SETTINGS
@given(template=TEMPLATES, values=PLACEHOLDERS)
@example(template="{x}!", values={"x": "v"})
@example(template="{zz}", values={})  # KeyError
@example(template="{", values={"x": "v"})  # ValueError
@example(template="{0}", values={"x": "v"})  # IndexError
@example(template="{x.y}", values={"x": "v"})  # AttributeError
@example(template="{n[0]}", values={"x": "v", "n": 7})  # TypeError
def test_format_prompt(model, template, values):
    from logic.errors import ConfigurationError
    from logic.prompt_overrides import format_prompt

    lean = model("pipeline_format_prompt", names=sorted(values), **_formatted(template, values))
    try:
        assert lean == {"ok": format_prompt(template, **values)}
    except ConfigurationError as exc:
        assert lean == {"error": str(exc)}


# -- the fact table -------------------------------------------------------------------------

TIER_NAMES = {"spark", "craft", "forge"}


def _tree(rel: str) -> ast.Module:
    return ast.parse((SRC / rel).read_text(encoding="utf-8"))


def _functions() -> dict[str, ast.AST]:
    out: dict[str, ast.AST] = {}
    for path in sorted(SRC.rglob("*.py")):
        module = path.relative_to(SRC).as_posix()[:-3].replace("/", ".")

        def visit(node, prefix):
            for child in ast.iter_child_nodes(node):
                if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    out[f"{prefix}.{child.name}"] = child
                    visit(child, f"{prefix}.{child.name}")
                elif isinstance(child, ast.ClassDef):
                    visit(child, f"{prefix}.{child.name}")

        visit(ast.parse(path.read_text(encoding="utf-8")), module)
    return out


def _calls(fn, name) -> bool:
    return any(isinstance(n, ast.Call) and (
        (isinstance(n.func, ast.Attribute) and n.func.attr == name)
        or (isinstance(n.func, ast.Name) and n.func.id == name)) for n in ast.walk(fn))


def _tier_name_sites() -> list[str]:
    sites = set()
    for path in sorted(SRC.rglob("*.py")):
        rel = path.relative_to(SRC).as_posix()
        if rel == "logic/tiers.py":
            continue
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if ((isinstance(node, ast.Constant) and node.value in TIER_NAMES)
                    or (isinstance(node, ast.Attribute) and node.attr in TIER_NAMES)
                    or (isinstance(node, ast.Name) and node.id in TIER_NAMES)
                    or (isinstance(node, ast.keyword) and node.arg in TIER_NAMES)):
                sites.add(rel)
    return sorted(sites)


def _in_loop(fn, name) -> bool:
    return any(isinstance(loop, ast.For) and any(_calls(stmt, name) for stmt in loop.body)
               for loop in ast.walk(fn))


def _under_validate(fn, name) -> bool:
    """Every call to *name* in *fn* sits in an `if stage.name == VALIDATE:` body."""
    guarded = [n for n in ast.walk(fn) if isinstance(n, ast.If)
               and ast.unparse(n.test) == "stage.name == VALIDATE"]
    inside = sum(1 for g in guarded for stmt in g.body for n in ast.walk(stmt)
                 if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == name)
    total = sum(1 for n in ast.walk(fn)
                if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == name)
    return total > 0 and inside == total


def _spark_edit_cap() -> int | None:
    """`SPARK_MAX_FILES` when spark's `edit_file` override is `OneFileEdits`, else None."""
    from logic.workflows import spark as spark_module

    source = inspect.getsource(spark_module.SparkWorkflow._build)
    return spark_module.SPARK_MAX_FILES if '"edit_file": OneFileEdits(' in source else None


def compute_facts() -> dict:
    from gui.bridge import SessionBridge
    from logic import requirements as requirements_module
    from logic.session import Turn
    from logic.tiers import TIER_SPECS
    from logic.tuning import Tuning
    from logic.workflows import run_changes as rc
    from logic.workflows.craft import CRAFT_STAGES
    from logic.workflows.forge import FORGE_STAGES
    from logic.workflows.spark import SPARK_TOOL_NAMES, SparkWorkflow
    from logic.workflows.staged import StagedWorkflow, WorkflowBounds
    from logic.workflows.stages import STAGES

    fns = _functions()
    stream = fns["logic.workflows.staged.StagedWorkflow.stream"]
    returns = []
    for node in ast.walk(stream):
        if isinstance(node, ast.Return) and isinstance(node.value, ast.Call) \
                and getattr(node.value.func, "id", "") == "WorkflowOutcome":
            kws = {k.arg: k.value for k in node.value.keywords}
            reason = kws["stop_reason"]
            reason = reason.value if isinstance(reason, ast.Constant) else reason.func.id
            returns.append([reason,
                            ast.unparse(kws.get("requirements", ast.Constant(None))) == "as_payload(memory.requirements)",
                            ast.unparse(kws.get("artifacts", ast.Constant(None))) == "memory.artifacts",
                            ast.unparse(kws.get("files_changed", ast.Constant(None))) == "memory.files_changed"])
    build_agent = fns["logic.workflows.staged.StagedWorkflow._build_agent"]
    tracked_together = any(isinstance(n, ast.If) and any(_calls(s, "_track_changes") for s in n.body)
                           and any(_calls(s, "_track_commands") for s in n.body)
                           for n in ast.walk(build_agent))
    stage_prompt = fns["logic.workflows.staged.StagedWorkflow._stage_prompt"]
    session_init = fns["logic.session.Session.__init__"]
    norm = " ".join(requirements_module.VALIDATE_LEDGER_INSTRUCTION.split())
    prompts = _tree("logic/workflows/prompts.py")
    validate_prompts = sorted(t.id for n in prompts.body if isinstance(n, ast.Assign)
                              for t in n.targets if isinstance(t, ast.Name)
                              and "VALIDATE" in t.id and t.id.endswith("PROMPT"))
    req_imports = [n.module or "" for n in ast.walk(_tree("logic/requirements.py"))
                   if isinstance(n, ast.ImportFrom)] + [a.name for n in ast.walk(_tree("logic/requirements.py"))
                                                        if isinstance(n, ast.Import) for a in n.names]
    spark_imports = [n.module or "" for n in ast.walk(_tree("logic/workflows/spark.py"))
                     if isinstance(n, ast.ImportFrom)]
    turn_payload = fns["gui.payloads.turn_payload"]
    record = TurnRecord(prompt="p", answer="a", tier="craft",
                        requirements=({"id": "R1", "status": "Verified", "description": "d", "evidence": ""},))

    def bounds(b):
        return {f.name: int(getattr(b, f.name)) for f in dataclasses.fields(b)
                if f.name in ("max_validation_iterations", "time_budget_seconds",
                              "max_format_retries", "max_tool_rounds")}

    return {
        "tier_name_sites": _tier_name_sites(),
        "tier_spec_stages": {name: list(spec.stages) for name, spec in TIER_SPECS.items()},
        "craft_stages": list(CRAFT_STAGES),
        "forge_stages": list(FORGE_STAGES),
        "stage_statuses": {name: sorted(spec.allowed_statuses) for name, spec in STAGES.items()},
        "spark": {
            "staged": issubclass(SparkWorkflow, StagedWorkflow),
            "imports_requirements": any("requirements" in m for m in spark_imports),
            "has_write_file": "write_file" in SPARK_TOOL_NAMES,
            "has_edit_file": "edit_file" in SPARK_TOOL_NAMES,
            "default_max_tool_rounds": Tuning().bounds("spark").max_tool_rounds,
            "edit_files_cap": _spark_edit_cap(),
        },
        "outcome_returns": returns,
        "ledger_payload_sites": sorted(
            name for name, fn in fns.items()
            if any(isinstance(d, ast.Dict)
                   and any(isinstance(k, ast.Constant) and k.value == "evidence" for k in d.keys)
                   and any(isinstance(v, ast.Attribute) and v.attr == "evidence" for v in d.values)
                   for d in ast.walk(fn))),
        "request_tier_callers": sorted(
            [name, _calls(fn, "classify")] for name, fn in fns.items()
            if not name.endswith(".request_tier") and any(
                isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                and n.func.attr == "request_tier" and "_bridge" not in ast.unparse(n.func.value)
                for n in ast.walk(fn))),
        "review_gate_setters": sorted(n for n, fn in fns.items() if _calls(fn, "review_plans_with")),
        "stop_callers": sorted({".".join(n.split(".")[:2]) for n, fn in fns.items()
                                if any(isinstance(x, ast.Attribute) and x.attr == "request_stop"
                                       for x in ast.walk(fn))}),
        "validate_prompt_constants": validate_prompts,
        "workflow_bounds_defaults": bounds(WorkflowBounds()),
        "tier_bounds_defaults": {t: bounds(Tuning().bounds(t)) for t in ("spark", "craft", "forge")},
        "flags": {
            "stage_finished_uses_as_payload": _calls(fns["logic.workflows.staged._Emitter.stage_finished"], "as_payload"),
            "turn_has_requirements": "requirements" in {f.name for f in dataclasses.fields(Turn)},
            "record_writes_requirements": record.to_dict()["requirements"] == [dict(record.requirements[0])],
            "record_reads_requirements_optional": TurnRecord.from_dict({"prompt": "p"}).requirements == (),
            "payload_sends_requirements": any(isinstance(d, ast.Dict) and any(
                isinstance(k, ast.Constant) and k.value == "requirements" for k in d.keys)
                for d in ast.walk(turn_payload)),
            "session_plan_review_default_none": any(
                isinstance(n, ast.AnnAssign) and ast.unparse(n.target) == "self._plan_review"
                and ast.unparse(n.value) == "None" for n in ast.walk(session_init)),
            "set_plan_review_takes_session_id": "session_id" in inspect.signature(SessionBridge.set_plan_review).parameters,
            "build_agent_in_attempt_loop": _in_loop(fns["logic.workflows.staged.StagedWorkflow._run_stage"], "_build_agent"),
            "stage_prompt_in_attempt_loop": _in_loop(fns["logic.workflows.staged.StagedWorkflow._run_stage"], "_stage_prompt"),
            "session_context_first_stage_only": "stage.name == self._stages[0]" in ast.unparse(
                fns["logic.workflows.staged.StagedWorkflow._call_stage"]),
            "validate_prompt_resolved": any(isinstance(n, ast.Call) and getattr(n.func, "id", "") == "resolve_prompt"
                                            and ast.unparse(n.args[0]) == "stage.name" for n in ast.walk(build_agent)),
            "track_commands_with_changes": tracked_together,
            "diff_section_validate_only": _under_validate(stage_prompt, "run_changes"),
            "diff_note_says_computed": "Computed by AutoSE" in rc._NOTE and rc._HEADING == "# What changed in this run",
            "diff_note_says_not_execute_account": "not the implementation stage's account" in rc._NOTE,
            "diff_note_says_shell_not_shown": "Files changed only by a shell command are not shown" in rc._NOTE,
            "commands_section_validate_only": _under_validate(stage_prompt, "commands_section"),
            "commands_heading_right": rc._COMMANDS_HEADING == "# Commands run after the last edit",
            "ledger_rule_allows_input_evidence": "from the diff or command output AutoSE put in your input" in norm,
            "requirement_frozen": Requirement.__dataclass_params__.frozen,
            "requirements_imports_inference": any("inference" in m for m in req_imports),
        },
    }


def test_facts_match_source(model):
    assert model("pipeline_facts") == compute_facts()


@mirrors("logic.workflows.craft.CraftWorkflow.__init__")
def test_craft_workflow(model):
    from logic.workflows.craft import CraftWorkflow
    workflow = CraftWorkflow()
    assert model("pipeline_craft_workflow") == [workflow.tier, list(workflow.stages)]


@mirrors("logic.workflows.forge.ForgeWorkflow.__init__")
def test_forge_workflow(model):
    from logic.workflows.forge import ForgeWorkflow
    workflow = ForgeWorkflow()
    assert model("pipeline_forge_workflow") == [workflow.tier, list(workflow.stages)]


def test_validate_prompt_is_the_one_stage_uses():
    """`StageSpec.system_prompt` for Validate is `VALIDATE_PROMPT` (DR-072.c1's table)."""
    from logic.workflows.prompts import VALIDATE_PROMPT
    from logic.workflows.stages import STAGES
    assert STAGES["validate"].system_prompt is VALIDATE_PROMPT
    assert re.search("VALIDATE", "VALIDATE_PROMPT")


@mirrors("logic.workflows.spark.OneFileEdits.__call__")
@settings(max_examples=60, deadline=None)
@given(edits=st.lists(st.tuples(st.sampled_from(["a.py", "./a.py", "b.py", "sub/../b.py", "c.py"]),
                                st.booleans()), max_size=6))
def test_spark_edits(model, tmp_path_factory, edits):
    """`AutoSE.Pipeline.Facts.sparkEdit` (DR-003.c4, c9): which edits run, and the files changed."""
    from logic.workflows.spark import OneFileEdits, _file_key

    root = tmp_path_factory.mktemp("ws")
    workspace = Workspace.at(root)
    ran: list[bool] = []
    outcome = iter([ok for _, ok in edits])

    def fake_edit(path, edits_=None, *, workspace):
        ran[-1] = True
        return "Edited 1 block(s)" if next(outcome) else "Error: old_str not found"

    capped = OneFileEdits(fake_edit)
    pending = [ok for _, ok in edits]
    for index, (path, _ok) in enumerate(edits):
        ran.append(False)
        capped(path, None, workspace=workspace)
        if not ran[-1]:
            # Refused before it ran: the scripted outcome for it is not used.
            outcome = iter(pending[index + 1:])
    keys = [[_file_key(path, workspace), ok] for path, ok in edits]
    # The model takes the keys as given; that aliases share one is checked here.
    assert {_file_key(p, workspace) for p in ("a.py", "./a.py")} == {"a.py"}
    assert {_file_key(p, workspace) for p in ("b.py", "sub/../b.py")} == {"b.py"}
    got = model("pipeline_spark_edits", edits=keys)
    assert got == {"ran": ran, "changed": capped.changed}


def test_autose_counts_nothing(model):
    """`AutoSE.DR.DR_065.counterMentions` (DR-065.c1): nothing under `src/` mentions the
    install counter, so AutoSE itself counts nothing."""
    mentions = sorted(str(p.relative_to(SRC)) for p in SRC.rglob("*")
                      if p.is_file() and p.suffix in (".py", ".js", ".html", ".css")
                      and re.search(r"install-counter|AUTOSE_NO_COUNT",
                                    p.read_text(encoding="utf-8", errors="replace")))
    assert mentions == model("dr_facts")["counter_mentions"]


#: A vendor's SDK, by top-level package (DR-006).
_VENDOR_PACKAGES = {"openai", "anthropic", "google", "ollama", "mistralai", "cohere", "litellm",
                    "tiktoken", "transformers"}


def _imported(path: Path) -> list[str]:
    """Every module *path* imports, relative imports resolved to dotted names under `src/`."""
    module = ".".join(path.relative_to(SRC).with_suffix("").parts)
    package = module.split(".") if path.name == "__init__.py" else module.split(".")[:-1]
    found = []
    for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(node, ast.Import):
            found += [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            base = package[: len(package) - node.level + 1] if node.level else []
            stem = ".".join(base + ([node.module] if node.module else []))
            found += [stem] + [f"{stem}.{alias.name}" for alias in node.names]
    return found


def test_dr006_facts(model):
    """`AutoSE.DR.DR_006`'s tables are what the source holds: no vendor SDK imported, the chat
    model each registered provider uses, and no provider-specific module imported outside
    `logic.inference` (DR-006.c3, c4)."""
    from logic.inference.registry import available_providers

    vendor, leaks = [], []
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        for name in _imported(path):
            if name.split(".")[0] in _VENDOR_PACKAGES:
                vendor.append(f"{module}: {name}")
            if not module.startswith("logic.inference") and re.search(
                    r"ollama_chat|openai_compatible|logic\.inference\.ollama", name):
                leaks.append(f"{module}: {name}")
    facts = model("dr006_facts")
    assert facts["vendor_imports"] == sorted(set(vendor))
    assert facts["quirk_leaks"] == sorted(set(leaks))
    assert sorted(map(tuple, facts["provider_models"])) == sorted(
        (name, provider.chat_model.__name__) for name, provider in available_providers().items())
    name, address, needs_key = facts["any_endpoint"]
    provider = available_providers()[name]
    assert (provider.default_base_url, provider.requires_api_key) == (address, needs_key)


@mirrors("logic.workflows.staged._keep_checks")
@settings(max_examples=60, deadline=None)
@given(names=st.lists(st.sampled_from(["a.py", "b.sh", "earlier_c.py", "big.py", "ln.py",
                                       "dir", "z.py"]), unique=True, max_size=6),
       kept=st.lists(st.sampled_from(["a.py", "old.py"]), unique=True, max_size=2),
       scratch=st.sampled_from(["dir", "link", "absent"]))
def test_keep_checks(model, tmp_path_factory, names, kept, scratch):
    """`AutoSE.DR.DR_051.keepChecks` (DR-051.c912): which check scripts `_keep_checks` keeps; a
    link (here to a file outside the workspace) never."""
    from logic.workflows.staged import _keep_checks

    base = tmp_path_factory.mktemp("checks")
    outside = base / "outside.txt"
    outside.write_text("secret\n")
    root = base / "ws"
    root.mkdir()
    scratch_dir = root / ".autose-scratch"
    if scratch == "link":
        (base / "elsewhere").mkdir()
        scratch_dir.symlink_to(base / "elsewhere")
    elif scratch == "dir":
        scratch_dir.mkdir()
    entries = []
    for name in sorted(names):
        if scratch != "dir":
            break
        path = scratch_dir / name
        if name == "ln.py":
            path.symlink_to(outside)
        elif name == "dir":
            path.mkdir()
        else:
            path.write_text("x" * (70_000 if name == "big.py" else 10))
        entries.append({"name": name, "link": path.is_symlink(),
                        "file": path.is_file() and not path.is_symlink(),
                        "size": 0 if path.is_symlink() or path.is_dir() else path.stat().st_size})
    have = dict.fromkeys(kept, "t")
    _keep_checks(Workspace.at(root), have)
    lean = model("dr051_keep_checks", scratch_link=scratch == "link", is_dir=scratch != "absent",
                 entries=entries, kept=kept)
    assert lean == list(have)


def test_dr013_facts(model):
    """`AutoSE.DR.DR_013.editionFlags` and `guiInPublicTree` (DR-013.c3): no identifier under
    `src/` names an edition, and this tree ships `src/gui/`."""
    word = re.compile(r"(?i)(^|_)(edition|pro)(_|$)")
    flags = []
    for path in sorted(SRC.rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        docs = {id(n.value) for n in ast.walk(tree)
                if isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant)}
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                if id(node) not in docs and re.search(r"AUTOSE_EDITION", node.value):
                    flags.append(f"{path.name}: {node.value[:40]}")
                continue
            name = getattr(node, "id", None) or getattr(node, "attr", None) or (
                node.name if isinstance(node, (ast.FunctionDef, ast.ClassDef)) else None)
            if isinstance(name, str) and word.search(name):
                flags.append(f"{path.name}: {name}")
    facts = model("dr_facts")
    assert flags == facts["edition_flags"]
    assert (SRC / "gui" / "__init__.py").is_file() == facts["gui_in_public_tree"]


def test_dr049_facts(model):
    """`AutoSE.DR.DR_049.chooseTierCallers` (DR-049.c2): the functions that call
    `Session.choose_tier`."""
    from tests.model.test_differential_tools import _functions

    callers = []
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        for qualname, fn in _functions(ast.parse(path.read_text(encoding="utf-8")), module):
            if any(isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                   and n.func.attr == "choose_tier" for n in ast.walk(fn)):
                callers.append(qualname)
    assert sorted(callers) == model("dr_facts")["choose_tier_callers"]


# -- run_changes' helpers (batch 5) --------------------------------------------------------

#: The states `_as_on_disk` meets a journalled file in. A directory where the file was reads as
#: no file for a restorable change and as an unknown fingerprint for one that is not; a path
#: outside the workspace and an unreadable file leave a restorable change as it was.
DISK_STATES = ["file", "big", "missing", "unreadable", "directory", "escape"]


@mirrors("logic.workflows.run_changes._as_on_disk")
@pytest.mark.parametrize("state", DISK_STATES)
@pytest.mark.parametrize("restorable", [True, False])
def test_as_on_disk(model, tmp_path, state, restorable):
    import os

    from logic.common.changes import DEFAULT_MAX_SNAPSHOT_BYTES, FileChange

    if state == "unreadable" and os.geteuid() == 0:
        pytest.skip("root reads a file whatever its mode")
    ws = Workspace.at(tmp_path)
    name = "../outside.txt" if state == "escape" else "f.txt"
    before, after = b"before\n", b"after\n"
    target = tmp_path / "f.txt"
    now = b"now\n"
    if state in ("file", "unreadable"):
        target.write_bytes(now)
        if state == "unreadable":
            target.chmod(0)
    elif state == "big":
        now = b"x" * (DEFAULT_MAX_SNAPSHOT_BYTES + 1)
        target.write_bytes(now)
    elif state == "directory":
        target.mkdir()
    change = (FileChange(name, before=before, after=after) if restorable else
              FileChange(name, before=None, after=None, restorable=False,
                         before_print=fingerprint(before), after_print=fingerprint(after)))
    got = _as_on_disk(change, ws)
    ids = {before: 0, after: 1, now: 2}
    prints = {fingerprint(c): n for c, n in ids.items()}
    disk = {"file": {"kind": "file", "content": 2},
            "big": {"kind": "file", "content": 2, "big": True},
            "missing": {"kind": "missing"},
            "unreadable": {"kind": "unreadable"},
            "directory": {"kind": "missing"} if restorable else {"kind": "unreadable"},
            "escape": {"kind": "unreadable"}}[state]
    args = {"path": name, "restorable": restorable, "disk": disk}
    if restorable:
        args |= {"before": 0, "after": 1}
    else:
        args |= {"before_print": 0, "after_print": 1}
    lean = model("pipeline_as_on_disk", **args)
    if state == "unreadable":
        target.chmod(0o600)
    after_print = (None if got.after_print == "" else
                   "absent" if got.after_print == ABSENT else prints.get(got.after_print))
    assert lean == {"after": None if got.after is None else ids[got.after],
                    "after_print": after_print}


@mirrors("logic.workflows.run_changes._longest_backtick_run")
@settings(max_examples=200, deadline=None)
@given(text=st.text(st.sampled_from(["`", "a", "\n"]), max_size=30))
def test_longest_backtick_run(model, text):
    from logic.workflows.run_changes import _longest_backtick_run

    assert model("run_longest_backticks", text=text) == _longest_backtick_run(text)


@mirrors("logic.workflows.run_changes._one_line")
@settings(max_examples=300, deadline=None)
@given(path=st.text(st.sampled_from(["a", "/", ".", "\n", "\t", "\r", "\x00", "\x7f", "\x85",
                                     "\u2028", "\U000e0001", "é", "\\", "'", '"']),
                    max_size=12))
def test_one_line(model, path):
    """`_one_line`, with `str.isprintable` as the oracle the model takes."""
    from logic.workflows.run_changes import _one_line

    unprintable = "".join(sorted({c for c in path if not c.isprintable()}))
    assert model("run_one_line", path=path, unprintable=unprintable) == _one_line(path)


def test_dr011_facts(model):
    """`AutoSE.DR.DR_011.boundedForEveryTool`, `returnsBeforeBounding`, `longestToolName`
    (DR-011.c7, c9): `ToolExecutor.execute` bounds every call's text in an assignment of its
    own body, under no condition; the only `return`s before it are AutoSE's three refusals; no
    built-in tool's schema names the tool-output store; and the longest tool name."""
    from logic.common.tools import BUILTIN_TOOLS

    tree = ast.parse((SRC / "logic/common/execution.py").read_text(encoding="utf-8"))
    execute = next(f for c in ast.walk(tree) if isinstance(c, ast.ClassDef)
                   and c.name == "ToolExecutor" for f in c.body
                   if isinstance(f, ast.FunctionDef) and f.name == "execute")
    applies = [s for s in execute.body if isinstance(s, ast.Assign)
               and isinstance(s.value, ast.Call)
               and ast.unparse(s.value.func) == "self._output.apply"]
    facts = model("dr_facts")
    returns = [n for n in ast.walk(execute) if isinstance(n, ast.Return)
               and applies and n.lineno < applies[0].lineno]
    assert all("executed=False" in ast.unparse(r) for r in returns)
    assert len(returns) == facts["returns_before_bounding"]
    schemas = str([tool.to_openai_schema() for tool in BUILTIN_TOOLS.values()])
    assert (len(applies) == 1 and "tool-output" not in schemas
            and "tool_output" not in schemas) == facts["bounded_for_every_tool"]
    assert max(len(name) for name in BUILTIN_TOOLS) == facts["longest_tool_name"]


def test_dr003_facts(model):
    """`AutoSE.DR.DR_003.sparkCountingTools` (DR-003.c13): the spark tools wrapped in `OneFileEdits`."""
    import ast

    tree = ast.parse((SRC / "logic" / "workflows" / "spark.py").read_text())
    counting = sorted(
        key.value
        for node in ast.walk(tree) if isinstance(node, ast.Dict)
        for key, value in zip(node.keys, node.values, strict=True)
        if isinstance(key, ast.Constant) and isinstance(value, ast.Call)
        and isinstance(value.func, ast.Name) and value.func.id == "OneFileEdits"
    )
    assert counting == model("dr_facts")["spark_counting_tools"]


def test_dr024_facts(model):
    """`AutoSE.DR.DR_024.trackChangesCallers` (DR-024.c18): the modules that call `track_changes`."""
    import ast

    callers = set()
    for path in sorted(SRC.rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        if any(isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
               and node.func.id == "track_changes" for node in ast.walk(tree)):
            callers.add(".".join(path.relative_to(SRC).with_suffix("").parts))
    assert sorted(callers) == model("dr_facts")["track_changes_callers"]


def test_dr007_facts(model):
    """`AutoSE.DR.DR_007.batchEditTools`, `writeFileSteersToEdit` (DR-007.c8, c9)."""
    from logic.common.tools import BUILTIN_TOOLS

    facts = model("dr_facts")
    batch = sorted(name for name, tool in BUILTIN_TOOLS.items() if "edits" in tool.parameters)
    assert batch == facts["batch_edit_tools"]
    write = BUILTIN_TOOLS.get("write_file")
    steers = write is not None and "only for new files and intentional full rewrites" in \
        write.description and "use edit_file instead" in write.description
    assert steers == facts["write_file_steers_to_edit"]


@mirrors("logic.workflows.named_files._HEADING")
def test_dr069_heading(model):
    """`AutoSE.DR.DR_069.heading` (DR-069.c5)."""
    from logic.workflows import named_files

    assert model("dr_facts")["named_files_heading"] == named_files._HEADING


def test_dr002_facts(model):
    """`AutoSE.DR.DR_002.packageEdges`, `privateReaches` (DR-002.c1 to c3)."""
    edges, private = set(), []
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        top = module.split(".")[0]
        for name in _imported(path):
            target = name.split(".")[0]
            if target in ("logic", "tui", "gui") and target != top:
                edges.add((top, target))
            if top in ("tui", "gui") and target == "logic" and any(
                    part.startswith("_") and not part.startswith("__")
                    for part in name.split(".")):
                private.append(f"{module}: {name}")
        if top in ("tui", "gui"):
            # A private attribute reached on an object that is not the frontend's own
            # (`session._turn_to_undo(...)`), a way past `logic`'s public interface.
            for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
                if isinstance(node, ast.Attribute) and node.attr.startswith("_") \
                        and not node.attr.startswith("__"):
                    receiver = ast.unparse(node.value)
                    if receiver.split(".")[0] not in ("self", "cls"):
                        private.append(f"{module}: {receiver}.{node.attr}")
    facts = model("dr_facts")
    assert sorted(map(list, edges)) == facts["package_edges"]
    assert private == facts["private_reaches"]
