"""Strict-xfail repros of the Pipeline divergences the Lean model found.

Each test asserts what the Decision Record says. They fail today; a fix turns one into an
unexpected pass, which fails the suite until its marker is removed. The Lean witness is named
in each docstring (`spec/AutoSEModel/Pipeline/`), and `spec/findings/Pipeline.md` has the detail.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

from logic.common.changes import ChangeJournal
from logic.common.events import RecordingEventSink
from logic.common.workspace import Workspace
from logic.inference.types import CompletionResult, ToolCall, Usage
from logic.tiers import CRAFT
from logic.tuning import Tuning
from logic.workflows import WorkflowRequest
from logic.workflows.craft import CraftWorkflow
from logic.workflows.named_files import named_files
from logic.workflows.review import PlanDecision
from logic.workflows.run_changes import MAX_CHARS, run_changes
from logic.workflows.spark import SparkWorkflow
from logic.workflows.staged import StagedWorkflow, _bounds_from_tuning
from logic.workflows.stages import EXECUTE, PLAN, VALIDATE
from tests.support.fakes import RecordingApprovalGate, ScriptedChatModel

SRC = Path(__file__).resolve().parents[2] / "src"


#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#35', 2: 'nitheesh-me/autose#36', 3: 'nitheesh-me/autose#60', 4: 'nitheesh-me/autose#37', 5: 'nitheesh-me/autose#38', 6: 'nitheesh-me/autose#39', 7: 'nitheesh-me/autose#40', 8: 'nitheesh-me/autose#75', 9: 'nitheesh-me/autose#76', 10: 'nitheesh-me/autose#77', 11: 'nitheesh-me/autose#130', 12: 'nitheesh-me/autose#159', 13: 'nitheesh-me/autose#160', 14: 'nitheesh-me/autose#200', 15: 'nitheesh-me/autose#207', 16: 'nitheesh-me/autose#NNN'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Pipeline-{n} ({REPORTS.get(n, 'not filed')})")


def seen_in_a_run(n: int):
    """A finding from running the app, with no claim the Lean model refutes."""
    return pytest.mark.xfail(strict=True, reason=f"run finding, Pipeline-{n} ({REPORTS.get(n, 'not filed')})")


def _answer(text: str) -> CompletionResult:
    return CompletionResult(content=text, finish_reason="stop",
                            usage=Usage(prompt_tokens=1, completion_tokens=1))


def _tool(name: str, call_id: str, **arguments) -> CompletionResult:
    return CompletionResult(content="", finish_reason="tool_calls", usage=Usage(),
                            tool_calls=(ToolCall(id=call_id, name=name, arguments=arguments),))


def test_tier_names_live_only_in_tiers_py():
    """DR-003.c1, fixed by nitheesh-me/autose#35 — `AutoSE.Pipeline.Facts.tiers_single_source`."""
    sites = set()
    for path in SRC.rglob("*.py"):
        rel = path.relative_to(SRC).as_posix()
        if rel == "logic/tiers.py":
            continue
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if ((isinstance(node, ast.Constant) and node.value in {"spark", "craft", "forge"})
                    or (isinstance(node, ast.Attribute) and node.attr in {"spark", "craft", "forge"})):
                sites.add(rel)
    assert sites == set()


def test_spark_makes_at_most_one_small_edit(tmp_path):
    """DR-003.c4, fixed by nitheesh-me/autose#36 — `AutoSE.Pipeline.Facts.spark_changes_at_most_one_file`."""
    for name, text in (("a.py", "x = 1\n"), ("b.py", "y = 1\n"), ("c.py", "z = 1\n")):
        (tmp_path / name).write_text(text)
    ws = Workspace.at(tmp_path)
    script = [_tool("edit_file", f"e{i}", path=p, edits=[{"old_str": o, "new_str": o.replace("1", "2")}])
              for i, (p, o) in enumerate([("a.py", "x = 1"), ("b.py", "y = 1"), ("c.py", "z = 1")])]
    request = WorkflowRequest(prompt="bump", workspace=ws, model=ScriptedChatModel(script + [_answer("Done.")]),
                              events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True), journal=ChangeJournal(ws))
    outcome = SparkWorkflow().run(request)
    assert len(outcome.files_changed) <= 1


def test_a_second_file_is_refused_with_the_tier_that_can_do_it(tmp_path):
    """DR-003.c9 (#36, decision #142): the same file may be edited again, a failed edit
    counts for nothing, and an edit to a second file is refused before it runs."""
    from logic.common.tool import NothingStarted
    from logic.common.tools.editing import edit_file
    from logic.workflows.spark import OneFileEdits

    for name in ("a.py", "b.py"):
        (tmp_path / name).write_text("x = 1\ny = 1\n")
    ws = Workspace.at(tmp_path)
    capped = OneFileEdits(edit_file)
    assert capped("b.py", [{"old_str": "nope", "new_str": "no"}], workspace=ws).startswith("Error")
    assert capped.changed == []
    assert capped("a.py", [{"old_str": "x = 1", "new_str": "x = 2"}], workspace=ws).startswith("Edited")
    assert capped("./a.py", [{"old_str": "y = 1", "new_str": "y = 2"}], workspace=ws).startswith("Edited")
    refused = capped("b.py", [{"old_str": "x = 1", "new_str": "x = 2"}], workspace=ws)
    assert isinstance(refused, NothingStarted)
    assert "this needs more than one file; switch to craft" in refused and "a.py" in refused
    assert (tmp_path / "b.py").read_text() == "x = 1\ny = 1\n"
    assert capped.changed == ["a.py"]


def test_loopbacks_are_bounded_only_when_set():
    """DR-003.c7, fixed by nitheesh-me/autose#60 (DR amended) —
    `AutoSE.Pipeline.Runner.loopbacks_bounded_when_set`."""
    bounds = _bounds_from_tuning("craft", Tuning())
    assert bounds.validation_iterations is None and bounds.time_budget is None


class _Reviewer:
    def __init__(self, *decisions):
        self.decisions = list(decisions)

    def review(self, review):
        return self.decisions.pop(0)


def test_stop_at_re_plan_review_names_the_files_changed(tmp_path):
    """DR-045.c4, fixed by nitheesh-me/autose#37 — `AutoSE.Pipeline.Runner.stop_at_review_tells_what_changed`.

    A re-plan Validate asked for is reviewed after Execute wrote, so "nothing changed" cannot
    hold there; as amended, the stop ends as a stop does (DR-030) and names the files. Validate
    is put back in front of the runner, since no tier runs it after DR-083.
    """
    plan = "The plan.\n\n## REQUIREMENTS STATUS\n- R1 [Not Started] — add retry"
    execute = "Did it.\n\n## REQUIREMENTS STATUS\n- R1 [Implemented] — add retry — Evidence: retry.py"
    validate = ("Checked.\n\n## REQUIREMENTS STATUS\n- R1 [Failed] — add retry — Evidence: wrong\n\n"
                "VERDICT: FAIL plan — the approach is wrong")
    model = ScriptedChatModel([_answer(plan),
                               _tool("write_file", "w", path="retry.py", content="def retry(): pass\n"),
                               _answer(execute), _answer(validate), _answer(plan)])
    request = WorkflowRequest(prompt="add retry", workspace=Workspace.at(tmp_path), model=model,
                              events=RecordingEventSink(), approval_gate=RecordingApprovalGate(default=True),
                              plan_review=_Reviewer(PlanDecision.approve(), PlanDecision.stop("not this")))
    outcome = StagedWorkflow(CRAFT, (PLAN, EXECUTE, VALIDATE)).run(request)
    assert outcome.stop_reason == "cancelled"
    assert outcome.files_changed == ("retry.py",)
    assert "before anything was changed" not in outcome.answer
    assert "retry.py" in outcome.answer


def test_every_path_like_token_is_found(tmp_path):
    """DR-069.c1, fixed by nitheesh-me/autose#38 — `AutoSE.Pipeline.Inputs.every_path_like_token_found`."""
    (tmp_path / "scripts").mkdir()
    (tmp_path / "scripts" / "deploy").write_text("echo hi\n")
    (tmp_path / "calc.py").write_text("x = 1\n")
    assert "scripts/deploy" in named_files("Edit scripts/deploy and calc.py", Workspace.at(tmp_path))


def test_a_file_put_back_is_not_shown(tmp_path):
    """DR-071.c2, fixed by nitheesh-me/autose#39 — `AutoSE.Pipeline.Inputs.put_back_large_file_not_shown`."""
    (tmp_path / "big.txt").write_bytes(b"A" * 50)
    ws = Workspace.at(tmp_path)
    journal = ChangeJournal(ws, max_snapshot_bytes=10)
    journal.record("big.txt", before=b"A" * 50, after=b"B" * 50, restorable=False)
    # The file on disk is byte for byte what it was before the run.
    assert run_changes(journal, ws).section == ""


def test_at_most_max_chars_of_diff(tmp_path):
    """DR-071.c3, fixed by nitheesh-me/autose#40 — `AutoSE.Pipeline.Inputs.diff_within_budget`."""
    ws = Workspace.at(tmp_path)
    journal = ChangeJournal(ws)
    for name in ("a.txt", "b.txt"):
        content = b"x" * 5959 + b"\n"   # a 6,000-character diff block each
        (tmp_path / name).write_bytes(content)
        journal.record(name, before=None, after=content)
    section = run_changes(journal, ws).section
    body = section.split("```diff\n", 1)[1].rsplit("\n```", 1)[0]
    assert len(body) <= MAX_CHARS


def test_a_narrower_request_keeps_the_nudge():
    """DR-085.c18, fixed by nitheesh-me/autose#75 — `AutoSE.Tools.Slips.narrower_request_keeps_nudge`."""
    from logic.workflows.staged import asks_for_no_changes

    assert not asks_for_no_changes("Fix the off-by-one in pager.py. Don't change the code style.")
    assert not asks_for_no_changes("Fix the crash when saving a document with no changes.")


def test_a_request_for_no_changes_is_not_nudged():
    """DR-085.c19, fixed by nitheesh-me/autose#76 — `AutoSE.Tools.Slips.no_changes_request_not_nudged`."""
    from logic.workflows.staged import asks_for_no_changes

    assert asks_for_no_changes("Explain how the parser works. Do not make any changes.")


def test_an_execute_that_changed_nothing_runs_again(tmp_path):
    """DR-085.c10, fixed by nitheesh-me/autose#77 — `AutoSE.Tools.Slips.ledger_kept_only_after_a_change`.

    Execute writes `agent.py` back with the content it already had, then reports twice
    without a ledger. It changed nothing, so it is run again (a `stage_retry`)."""
    (tmp_path / "agent.py").write_text("old\n", encoding="utf-8")
    same = CompletionResult(tool_calls=(ToolCall(
        id="c1", name="write_file", arguments={"path": "agent.py", "content": "old\n"},
        raw_arguments="{}"),))

    def reply(text: str) -> CompletionResult:
        return CompletionResult(content=text, usage=Usage(prompt_tokens=5, completion_tokens=5))

    ledger = "## REQUIREMENTS STATUS\n- R1 [{}] — add a retry helper\n"
    events = RecordingEventSink()
    request = WorkflowRequest(
        prompt="add a retry helper", workspace=Workspace.at(tmp_path),
        model=ScriptedChatModel([reply("Plan.\n\n" + ledger.format("Not Started")), same,
                                 reply("I changed agent.py."), reply("Still no ledger."),
                                 reply("Done.\n\n" + ledger.format("Implemented"))]),
        events=events, approval_gate=RecordingApprovalGate(default=True))
    CraftWorkflow().run(request)
    assert (tmp_path / "agent.py").read_text(encoding="utf-8") == "old\n"
    assert events.of_type("stage_retry")


@pytest.mark.parametrize("content", ["x = 1\n", "x = 2\n"])
def test_an_unchanged_write_still_clears_the_commands_kept(tmp_path, content):
    """DR-072.c3 — `AutoSE.Pipeline.Inputs.accepted_write_clears`, kept by the fix for #77.

    A write of the bytes `a.py` already holds is no change (`files_changed` stays empty), but
    it is an accepted write, so the command output kept before it is dropped, as before."""
    from logic.common.memory import RequestMemory
    from logic.common.tools import catalog_subset
    from logic.workflows.staged import _track_changes
    from tests.model.test_findings_tools import _Stage
    from tests.support.fakes import answer, calls, tool_call

    (tmp_path / "a.py").write_text("x = 1\n")
    memory = RequestMemory("p")
    model = ScriptedChatModel([calls(tool_call("write_file", path="a.py", content=content)),
                               answer("done")])
    agent = _Stage(model=model, tools=catalog_subset("write_file"),
                   workspace=Workspace.at(tmp_path))
    _track_changes(agent, memory, None)
    memory.note_command("pytest", "1 passed\nExit code: 0")
    agent.run("go")
    out = next(m["content"] for m in model.requests[1]["messages"] if m.get("role") == "tool")
    assert out.startswith("Wrote")
    assert memory.commands_since_change == ()
    assert memory.files_changed == (() if content == "x = 1\n" else ("a.py",))


def test_a_stuck_plan_is_not_retried_at_full_speed(tmp_path):
    """DR-030.c23 and c24, fixed by nitheesh-me/autose#130 — `AutoSE.Pipeline.Runner.pause_after_first_retry`
    (untagged; c23 and c24 are out of scope for the model and tested, here and in tests/test_limits.py).

    A Plan whose ledger never parses used to be retried at once until someone stopped it
    (`malformed_ledger_loops_until_stopped_before`): about 4,000 requests in the first second.
    Retries after the first now wait a second, so the stop at one second lands in the wait."""
    import threading

    class Instant(ScriptedChatModel):
        def _next(self, messages, tools, max_output_tokens, reasoning_effort=None):
            self.requests.append({})
            return _answer("1. Add a docstring to client.py.")

    (tmp_path / "client.py").write_text("def call():\n    return 1\n", encoding="utf-8")
    model = Instant([])
    request = WorkflowRequest(prompt="Add a docstring to call() in client.py",
                              workspace=Workspace.at(tmp_path), model=model,
                              events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True))
    stop = threading.Timer(1.0, request.cancel.request, args=("user",))
    stop.start()
    try:
        CraftWorkflow().run(request)
    finally:
        stop.cancel()
    assert len(model.requests) < 50


def _two_unchecked_validate_passes(tmp_path):
    """Plan, Execute, then two Validate passes that each leave R2 `Unverified`, the first with a
    named defect and a check script, then Execute and a passing Validate. Validate is put back
    in front of the runner, since no tier runs it after DR-083. Returns the stage prompts that
    Validate and Execute were given, in order."""
    plan = "The plan.\n\n## REQUIREMENTS STATUS\n- R1 [Not Started] — parse\n- R2 [Not Started] — empty"
    done = ("Did it.\n\n## REQUIREMENTS STATUS\n- R1 [Implemented] — parse — Evidence: a.py\n"
            "- R2 [Implemented] — empty — Evidence: a.py")
    unchecked = ("Checked.\n\n## REQUIREMENTS STATUS\n- R1 [Verified] — parse — Evidence: ran it\n"
                 "- R2 [Unverified] — empty — Evidence: no check ran\n\nVERDICT: FAIL execute — {}")
    passed = ("Checked.\n\n## REQUIREMENTS STATUS\n- R1 [Verified] — parse — Evidence: ran it\n"
              "- R2 [Verified] — empty — Evidence: ran it\n\nVERDICT: PASS")
    model = ScriptedChatModel([
        _answer(plan),
        _tool("write_file", "e1", path="a.py", content="def parse(s):\n    return s or None\n"),
        _answer(done),
        _tool("write_file", "v1", path=".autose-scratch/check_r1.py", content="print('ok')\n"),
        _answer(unchecked.format("returns None on empty input")),
        _answer(unchecked.format("ran out of time before checking R2")),
        _tool("write_file", "e2", path="a.py", content="def parse(s):\n    return s\n"),
        _answer(done),
        _answer(passed),
    ])
    request = WorkflowRequest(prompt="parse it", workspace=Workspace.at(tmp_path), model=model,
                              events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True))
    StagedWorkflow(CRAFT, (PLAN, EXECUTE, VALIDATE)).run(request)
    firsts = [r["messages"][1]["content"] for r in model.requests if len(r["messages"]) == 2]
    return ([p for p in firsts if p.startswith("You are the VALIDATE stage")],
            [p for p in firsts if p.startswith("You are the EXECUTE stage")])


def test_a_second_unchecked_pass_keeps_the_first_pass_s_defect(tmp_path):
    """DR-068.c6 (#7) one step on, fixed by nitheesh-me/autose#159 — no Lean theorem (the runner
    model carries no feedback text).

    The re-check also checked nothing, so Execute runs again. The defect the first pass named,
    which nothing confirmed or ruled out, reaches it as the reason it was sent back, marked as
    unconfirmed."""
    _, executes = _two_unchecked_validate_passes(tmp_path)
    why = executes[1].split("# Why this was sent back", 1)[1]
    assert "returns None on empty input" in why
    assert "Neither pass checked whether that is so." in why


def test_the_re_check_is_not_told_not_to_run_a_check(tmp_path):
    """`staged.py`'s comment, fixed by nitheesh-me/autose#160 — no Lean theorem (the runner model
    carries no prompt text).

    Nothing recorded as an attempt may read, under "Do not repeat these approaches", as an
    instruction. The re-check is recorded as a fact: the pass did not check R2."""
    validates, _ = _two_unchecked_validate_passes(tmp_path)
    earlier = validates[1].split("# Earlier attempts", 1)[-1].split("# Why this was sent back", 1)[0]
    assert "Run a check for each of them first" not in earlier


def test_the_re_check_is_not_told_the_work_changed(tmp_path):
    """EARLIER_CHECKS_NOTICE, fixed by nitheesh-me/autose#160 — no Lean theorem (the runner model
    carries no prompt text).

    Before a re-check nothing has run since the pass that wrote the earlier checks, so it is told
    that no stage has changed the work. The pass after Execute is still told the work changed."""
    validates, _ = _two_unchecked_validate_passes(tmp_path)
    assert "has changed since they ran" not in validates[1]
    assert "No stage has changed the work since the previous validation pass." in validates[1]
    assert "Run every one of them again" in validates[1]
    assert "has changed since they ran" in validates[2]


def test_spark_refuses_a_second_file_before_asking_to_approve_it(tmp_path):
    """DR-003.c10, fixed by nitheesh-me/autose#200 — `AutoSE.Pipeline.SparkGate.second_file_refused_before_the_gate`.

    With `approval.require_edit_approval: true`, the gate ran before the tool: the person was
    asked to approve the edit to b.py, and only then was it refused. `OneFileEdits.precheck` now
    runs before the gate, so only a.py's edit is asked about.
    """
    from logic.common.approval import ApprovalPolicy

    for name in ("a.py", "b.py"):
        (tmp_path / name).write_text("x = 1\n")
    ws = Workspace.at(tmp_path)
    script = [_tool("edit_file", f"e{i}", path=p, edits=[{"old_str": "x = 1", "new_str": "x = 2"}])
              for i, p in enumerate(("a.py", "b.py"))]
    gate = RecordingApprovalGate(default=True)
    SparkWorkflow().run(WorkflowRequest(
        prompt="set x to 2 in a.py and b.py", workspace=ws,
        model=ScriptedChatModel(script + [_answer("Done.")]), events=RecordingEventSink(),
        approval_gate=gate, approval_policy=ApprovalPolicy.including_edits(),
        journal=ChangeJournal(ws)))
    assert [request.arguments["path"] for request in gate.requests] == ["a.py"]
    assert (tmp_path / "b.py").read_text() == "x = 1\n"


@finding(15)
def test_a_stop_after_a_file_was_written_back_says_how_to_review_what_it_names(tmp_path):
    """DR-045.c15 — `AutoSE.Pipeline.Messages.edited_back_file_named_without_review`.

    Execute writes a.py and then writes back what it held. The journal drops the change (#50),
    but the run's memory still lists a.py, so a stop on the dashboard says "1 file(s) were
    already changed: a.py." and, with no change recorded, gives no way to review or revert it.
    """
    from gui.bridge import dashboard_review_changes
    from logic.common.cancel import CancelToken

    (tmp_path / "a.py").write_text("x = 1\n")
    cancel = CancelToken()

    class _StopAfterTwoWrites(RecordingEventSink):
        def emit(self, event):
            super().emit(event)
            if event.type == "tool_completed" and len(self.of_type("tool_completed")) == 2:
                cancel.request("")

    script = [_answer("The plan.\n\n## REQUIREMENTS STATUS\n- R1 [Not Started] — Requirement R1"),
              _tool("write_file", "c1", path="a.py", content="x = 2\n"),
              _tool("write_file", "c2", path="a.py", content="x = 1\n"),
              _answer("never reached")]
    ws = Workspace.at(tmp_path)
    journal = ChangeJournal(ws)
    outcome = CraftWorkflow().run(WorkflowRequest(
        prompt="change a", workspace=ws, model=ScriptedChatModel(script),
        events=_StopAfterTwoWrites(), approval_gate=RecordingApprovalGate(default=True),
        cancel=cancel, journal=journal, review_changes=dashboard_review_changes))
    assert outcome.stop_reason == "cancelled" and journal.changes == ()
    named = "already changed: a.py" in outcome.answer
    assert not named or "Review them" in outcome.answer


@seen_in_a_run(16)
@pytest.mark.skipif(sys.version_info >= (3, 13),
                    reason="from 3.13, resolve(strict=False) follows a symlink loop without raising")
def test_a_plan_naming_a_symlink_loop_does_not_crash_execute(tmp_path):
    """DR-069.c1: the files a plan names are those that are files inside the workspace. On 3.11
    and 3.12, a name that is a symlink to itself makes `Path.resolve` raise `RuntimeError`, which
    `named_files` does not catch: the Execute stage's prompt cannot be built."""
    (tmp_path / "loop.py").symlink_to("loop.py")
    assert named_files("Change loop.py", Workspace.at(tmp_path)) == []
