"""The Lean model of what an early-ended run says (`spec/AutoSEModel/Pipeline/Messages.lean`)
agrees with the Python.

A stop's message, the time budget's, a stage stuck on one failure, the review words of each
Adapter, and the answer of a turn that raised (DR-009, DR-030, DR-045, `failure_message`). The
model renders each message to the same string the Python builds, so the claims it proves about
a message's parts are claims about the text compared here.
"""

from __future__ import annotations

import ast
import inspect
import textwrap
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import pytest

pytest.importorskip("hypothesis")
from hypothesis import given, settings
from hypothesis import strategies as st

from gui import bridge as bridge_module
from gui.bridge import dashboard_review_changes
from logic import session as session_module
from logic.common.cancel import CancelToken
from logic.common.changes import FileChange
from logic.common.events import RecordingEventSink
from logic.common.memory import RequestMemory
from logic.common.tools import catalog_subset
from logic.common.workspace import Workspace
from logic.errors import (
    ConfigurationError,
    InferenceError,
    MalformedToolCallError,
    TimeBudgetExhausted,
)
from logic.limits import describe_limit
from logic.requirements import RequirementsFormatError
from logic.session import failure_message
from logic.tiers import CRAFT as CRAFT_TIER
from logic.workflows import staged as staged_module
from logic.workflows.base import TERMINAL_REVIEW_CHANGES, WorkflowRequest
from logic.workflows.craft import CraftWorkflow
from logic.workflows.staged import (
    TIME_BUDGET_REASON,
    StagedWorkflow,
    WorkflowBounds,
    _bound_reason,
    _cancellation_message,
    _StageStop,
)
from tests.model.conftest import mirrors
from tests.support.fakes import ScriptedChatModel, answer
from tests.test_limits import _craft_request, _Pauses, _Stage
from tests.test_staged_workflow import _answer

SETTINGS = settings(max_examples=150, deadline=None)

# Text without the characters whose `str.strip()` and Lean's `String.trim` disagree on
# (Unicode spaces): letters, digits, punctuation, the ASCII spaces.
TEXT = st.text(alphabet=st.sampled_from("ab Z9./()'-;:\t\n!?é"), max_size=24)
NAMES = st.lists(st.text(alphabet="abcxyz_.", min_size=1, max_size=6), max_size=4, unique=True)


def _memory(artifacts: list[str], files: list[str]) -> RequestMemory:
    memory = RequestMemory("the request")
    for name in artifacts:
        memory.put(name, "x")
    for path in files:
        memory.note_file_changed(path)
    return memory


@mirrors("logic.workflows.staged._cancellation_message")
@mirrors("logic.workflows.staged._what_was_kept")
@SETTINGS
@given(stage=st.sampled_from(["design", "plan", "execute"]), artifacts=NAMES, files=NAMES,
       reason=TEXT, review=st.sampled_from(["", TERMINAL_REVIEW_CHANGES, "Look at it."]))
def test_cancellation_message(model, stage, artifacts, files, reason, review):
    said = _cancellation_message(stage, _memory(artifacts, files), reason, review)
    assert model("msg_cancellation", stage=stage, artifacts=artifacts, files=files,
                 reason=reason, review=review) == said


@mirrors("logic.workflows.staged.StagedWorkflow._out_of_time")
@SETTINGS
@given(budget=st.sampled_from([None, 1, 90, 2.5]), stage=st.sampled_from(["plan", "execute"]),
       artifacts=NAMES, files=NAMES, review=st.sampled_from(["", TERMINAL_REVIEW_CHANGES]))
def test_out_of_time(model, budget, stage, artifacts, files, review):
    bounds = WorkflowBounds() if budget is None else WorkflowBounds(time_budget_seconds=budget)
    request = SimpleNamespace(review_words=lambda: review, journal=None)
    raised = StagedWorkflow._out_of_time(bounds, stage, 1, _memory(artifacts, files), request)
    assert isinstance(raised, TimeBudgetExhausted)
    limit = describe_limit(bounds.time_budget, "seconds")
    assert model("msg_out_of_time", limit=limit, stage=stage, artifacts=artifacts, files=files,
                 review=review) == str(raised)


@mirrors("logic.workflows.staged._bound_reason")
def test_bound_reason(model):
    assert model("msg_bound_reason", time_budget=True) == _bound_reason(TimeBudgetExhausted("x"))
    assert model("msg_bound_reason", time_budget=False) == _bound_reason(Exception("x"))


CHANGE = st.builds(
    lambda path, restorable, reason, outside: FileChange(
        path=path, before=b"a", after=b"b", restorable=restorable, reason=reason,
        edited_outside=outside),
    st.text(alphabet="abc./", min_size=1, max_size=6), st.booleans(),
    st.sampled_from(["", "too big", "past the cap"]), st.booleans())


def _change_json(change: FileChange) -> dict:
    return {"path": change.path, "restorable": change.restorable, "reason": change.reason,
            "edited_outside": change.edited_outside}


@mirrors("gui.bridge.dashboard_review_changes")
@mirrors("logic.workflows.base.WorkflowRequest.review_words")
@SETTINGS
@given(changes=st.lists(CHANGE, max_size=4), dashboard=st.booleans(), journal=st.booleans())
def test_review_words(model, changes, dashboard, journal):
    """`review_words` of a request whose `review_changes` is the session's: the terminal's fixed
    words, or the dashboard's function of the journal's changes (none without a journal)."""
    review = dashboard_review_changes if dashboard else TERMINAL_REVIEW_CHANGES
    request = SimpleNamespace(
        review_changes=review,
        journal=SimpleNamespace(changes=tuple(changes)) if journal else None)
    said = WorkflowRequest.review_words(request)  # type: ignore[arg-type]
    seen = changes if journal else []
    assert model("msg_review_words", dashboard=dashboard,
                 changes=[_change_json(c) for c in seen]) == said


@mirrors("logic.session.Session.review_changes_with")
@mirrors("gui.bridge.SessionBridge._open_session")
def test_sessions_start_with_the_terminal_words_and_the_dashboard_sets_its_own():
    """`sessionReview`: a session's runs get `TERMINAL_REVIEW_CHANGES` until an Adapter calls
    `review_changes_with`; the bridge calls it with `dashboard_review_changes` when it opens a
    session, and no other Adapter calls it."""
    init = inspect.getsource(session_module.Session.__init__)
    assert "self._review_changes: ReviewChanges = TERMINAL_REVIEW_CHANGES" in init
    opened = textwrap.dedent(inspect.getsource(bridge_module.SessionBridge._open_session))
    calls = [node for node in ast.walk(ast.parse(opened)) if isinstance(node, ast.Call)
             and isinstance(node.func, ast.Attribute) and node.func.attr == "review_changes_with"]
    assert [ast.unparse(c.args[0]) for c in calls] == ["dashboard_review_changes"]
    src = Path(session_module.__file__).resolve().parents[1]
    callers = sorted(str(p.relative_to(src)) for p in src.rglob("*.py")
                     if ".review_changes_with(" in p.read_text(encoding="utf-8"))
    assert callers == ["gui/bridge.py"]


@mirrors("logic.session.failure_message")
@SETTINGS
@given(kind=st.sampled_from(["malformed", "autose", "foreign"]), message=TEXT, reason=TEXT)
def test_failure_message(model, kind, message, reason):
    exc: BaseException
    if kind == "malformed":
        exc = MalformedToolCallError(message, reason=reason)
    elif kind == "autose":
        exc = ConfigurationError(message) if len(message) % 2 else InferenceError(message)
    else:
        exc = KeyError(message) if len(message) % 2 else ValueError(message)
    lean = model("msg_failure", kind=kind, message=str(exc) if kind != "malformed" else message,
                 reason=reason, type=type(exc).__name__)
    assert lean == failure_message(exc)


@mirrors("logic.workflows.staged._StageStop.reason")
@mirrors("logic.common.agent.BaseAgent._cancelled")
@pytest.mark.parametrize("person_asked", [True, False])
@pytest.mark.parametrize("expired", [True, False])
@pytest.mark.parametrize("person_reason", ["", "ctrl-c"])
def test_stage_stop_event(model, tmp_path, person_asked, expired, person_reason):
    """The `agent_cancelled` event of a stage whose stop is the person's or the budget's,
    seen before its first round; with neither, the stage answers and there is no event."""
    parent = CancelToken()
    if person_asked:
        parent.request(person_reason)
    events = RecordingEventSink()
    agent = _Stage(model=ScriptedChatModel([answer("done")]), tools=catalog_subset("read_file"),
                   workspace=Workspace.at(tmp_path), events=events,
                   cancel=_StageStop(parent, lambda: expired))
    agent.run("go")
    lean = model("msg_stage_stop", person_asked=person_asked, expired=expired,
                 person_reason=person_reason, agent=_Stage.name)
    fired = events.of_type("agent_cancelled")
    if not (person_asked or expired):
        assert fired == [] and lean == [f"{_Stage.name} stopped at your request", "", ""]
        return
    (event,) = fired
    assert [event.message, event.data["reason"], event.data["cause"]] == lean
    assert (lean[1] == TIME_BUDGET_REASON) == (expired and not person_asked)


def _stuck_answer(script, tmp_path):
    """Run craft on *script* until its Plan stage gives up; return the answer and the
    reason the message quotes (the last complaint, as `give_up_if_stuck` gets it)."""
    complaints: list[str] = []
    adopt = StagedWorkflow._adopt

    def recording(self, stage, content, memory):
        try:
            return adopt(self, stage, content, memory)
        except RequirementsFormatError as exc:
            complaints.append(str(exc))
            raise

    with mock.patch.object(StagedWorkflow, "_adopt", recording):
        outcome = CraftWorkflow(pause=_Pauses()).run(_craft_request(tmp_path, script))
    assert outcome.stop_reason == "stage_failed"
    return outcome.answer, complaints


@mirrors("logic.workflows.staged.StagedWorkflow._run_stage")
def test_stuck_message_quotes_the_complaint(model, tmp_path):
    said, complaints = _stuck_answer([_answer("1. Add a docstring.")] * 40, tmp_path)
    lean = model("msg_stuck", n=staged_module.SAME_FAILURE_LIMIT, said=complaints[-1].strip(),
                 tier="craft")
    assert lean in said


@mirrors("logic.workflows.staged.StagedWorkflow._run_stage")
def test_stuck_message_names_the_stop_reason(model, tmp_path):
    said, _ = _stuck_answer([_answer("")] * 40, tmp_path)
    stop = said.split("each stopped before finishing (")[1].split(")")[0]
    lean = model("msg_stuck", n=staged_module.SAME_FAILURE_LIMIT,
                 said=f"each stopped before finishing ({stop}).", tier="craft")
    assert lean in said


@mirrors("logic.workflows.staged.StagedWorkflow._run_stage")
@pytest.mark.parametrize("who", ["budget", "person"])
def test_a_stage_stopped_mid_way_ends_by_whose_stop_it_was(model, tmp_path, who):
    """`stoppedStage`: Execute writes a file, then its next model call takes 1000 s of a 600 s
    budget (or the person asks to stop during it). The stage sees its stop before the next round: the
    budget's ends the run `time_budget_exhausted` with the out-of-time message, the person's
    `cancelled` with the stop's message."""
    from logic.common.changes import ChangeJournal
    from logic.inference.types import CompletionResult, ToolCall, Usage
    from logic.workflows.stages import EXECUTE, PLAN
    from tests.support.fakes import RecordingApprovalGate
    from tests.test_staged_workflow import plan

    now = [0.0]
    cancel = CancelToken()
    write = CompletionResult(content="", finish_reason="tool_calls", usage=Usage(), tool_calls=(
        ToolCall(id="w1", name="write_file", arguments={"path": "a.py", "content": "x = 2\n"}),))
    look = CompletionResult(content="", finish_reason="tool_calls", usage=Usage(), tool_calls=(
        ToolCall(id="r1", name="read_file", arguments={"path": "a.py"}),))
    replies = [(_answer(plan("R1")), 10.0), (write, 10.0),
               (look, 1000.0 if who == "budget" else 10.0)]

    class Timed(ScriptedChatModel):
        def _next(self, messages, tools, max_output_tokens, reasoning_effort=None):
            self.requests.append({})
            reply, duration = replies.pop(0)
            now[0] += duration
            if who == "person" and reply is look:
                cancel.request("ctrl-c")
            return reply

    workspace = Workspace.at(tmp_path)
    request = WorkflowRequest(prompt="set x", workspace=workspace, model=Timed([]),
                              events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True), cancel=cancel,
                              journal=ChangeJournal(workspace))
    bounds = WorkflowBounds(time_budget_seconds=600.0)
    outcome = StagedWorkflow(CRAFT_TIER, (PLAN, EXECUTE), bounds=bounds,
                             clock=lambda: now[0]).run(request)
    lean = model("msg_stopped_stage", person_asked=who == "person", expired=who == "budget",
                 limit=describe_limit(bounds.time_budget, "seconds"), stage="execute",
                 person_reason="ctrl-c", review=TERMINAL_REVIEW_CHANGES,
                 artifacts=["plan"], files=["a.py"])
    assert [outcome.stop_reason, outcome.answer] == lean
