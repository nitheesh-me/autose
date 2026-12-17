"""DR-030: every cap is unlimited by default, and the user is what stops a run.

Two halves, and they only make sense together: removing the caps is safe *only*
because a person can stop the work, so the same file covers "it no longer stops
on its own" and "asking it to stop works, and keeps what was done".
"""

from __future__ import annotations

import itertools
from functools import partial

import pytest

from logic.common.agent import (
    _MAX_IDENTICAL_READ_ONLY_CALLS,
    _MAX_STALLED_ROUNDS,
    DEFAULT_MAX_TOOL_ROUNDS,
    BaseAgent,
)
from logic.common.approval import ApprovalPolicy
from logic.common.cancel import CancelToken
from logic.common.context import ContextBudget
from logic.common.events import RecordingEventSink
from logic.common.memory import RequestMemory
from logic.common.processes import ProcessManager
from logic.common.tool_output import BoundedToolOutput
from logic.common.tools import background as background_tools
from logic.common.tools import catalog_subset
from logic.common.tools.background import (
    NO_BACKGROUND_PROCESSES,
    process_output,
    stop_process,
)
from logic.common.tools.editing import edit_file
from logic.common.tools.shell import run_command
from logic.common.workspace import Workspace
from logic.errors import RunCancelled
from logic.inference.types import CompletionResult
from logic.limits import (
    UNLIMITED,
    count_limit,
    counted,
    describe_limit,
    duration_limit,
    is_unlimited,
)
from logic.tiers import CRAFT
from logic.tuning import TierBounds, Tuning
from logic.workflows.base import WorkflowRequest
from logic.workflows.craft import CraftWorkflow
from logic.workflows.staged import DEFAULT_BOUNDS, _track_commands
from logic.workflows.stages import _reading_shell
from tests.support.fakes import (
    RecordingApprovalGate,
    ScriptedChatModel,
    answer,
    calls,
    tool_call,
)
from tests.test_staged_workflow import _answer, execute, plan, validate

# -- the sentinel ---------------------------------------------------------------


@pytest.mark.parametrize("value", [-1, -2, -100.0, None])
def test_any_negative_value_and_none_mean_unlimited(value):
    """-1 is the documented convention, not a magic number to match exactly."""
    assert is_unlimited(value)
    assert count_limit(value) is None
    assert duration_limit(value) is None


def test_a_count_of_zero_is_raised_to_the_minimum_but_a_duration_is_unlimited():
    """A stage allowed no attempts cannot answer; a run of no seconds cannot start."""
    assert count_limit(0) == 1
    assert count_limit(0, minimum=0) == 0
    assert duration_limit(0) is None


def test_counted_stops_at_a_limit_and_never_when_unlimited():
    assert list(counted(3)) == [1, 2, 3]
    assert list(itertools.islice(counted(None), 5)) == [1, 2, 3, 4, 5]


def test_describe_limit_says_unlimited_rather_than_printing_the_sentinel():
    assert describe_limit(UNLIMITED) == "unlimited"
    assert describe_limit(None, "seconds") == "unlimited"
    assert describe_limit(30) == "30"
    assert describe_limit(3600.0, "seconds") == "3600 seconds"


# -- the defaults ---------------------------------------------------------------


def test_every_work_stopping_cap_is_unlimited_by_default():
    assert DEFAULT_MAX_TOOL_ROUNDS == UNLIMITED
    assert TierBounds() == TierBounds(
        max_tool_rounds=UNLIMITED,
        max_validation_iterations=UNLIMITED,
        time_budget_seconds=UNLIMITED,
        max_format_retries=UNLIMITED,
    )
    assert DEFAULT_BOUNDS.unlimited
    for tier in ("spark", "craft", "forge"):
        assert Tuning().bounds(tier) == TierBounds()


def test_the_caps_that_shape_one_request_keep_real_defaults():
    """DR-030 removed the caps that stop work, not the ones that fit a window."""
    tuning = Tuning()
    assert tuning.context.max_history_rounds > 0
    assert tuning.tool_output.max_chars > 0
    assert tuning.shell.command_timeout_seconds > 0
    assert tuning.session.max_history_exchanges > 0


def test_a_config_file_turns_any_cap_off_with_minus_one():
    tuning = Tuning.from_mapping(
        {
            "context": {"max_history_rounds": -1},
            "tool_output": {"max_chars": -1, "max_artifacts": -1},
            "shell": {"command_timeout_seconds": -1},
            "editing": {"max_edits_per_call": -1},
            "classifier": {"max_output_tokens": -1},
            "spark": {"max_tool_rounds": 12},
        }
    )
    assert tuning.context.max_history_rounds == UNLIMITED
    assert tuning.tool_output.max_chars == UNLIMITED
    assert tuning.editing.max_edits_per_call == UNLIMITED
    # And a repo that wants a bound back gets exactly the one it asked for.
    assert tuning.bounds("spark").max_tool_rounds == 12
    assert tuning.bounds("craft").max_tool_rounds == UNLIMITED


# -- unlimited rounds -----------------------------------------------------------


class _Stage(BaseAgent):
    name = "test-stage"

    def system_prompt(self) -> str:
        return "You are a test stage."


def _looping_agent(workspace, rounds: int, **kwargs) -> tuple[_Stage, RecordingEventSink]:
    """A stage that works for *rounds* rounds and then answers.

    Each round reads a *different* file, because that is what genuine work in
    many small steps looks like — which is the case DR-030 lifted the round cap
    for. A script that re-read one file every round would instead be modelling
    a stall, and is stopped by the no-progress guard rather than running to the
    end (see `test_repeated_identical_reads_are_stopped_as_a_stall`).
    """
    for index in range(rounds):
        (workspace.root / f"m{index}.txt").write_text(f"x{index}", encoding="utf-8")
    script = [
        calls(tool_call("read_file", path=f"m{index}.txt"), content="still looking")
        for index in range(rounds)
    ] + [answer("finished")]
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(script),
        tools=catalog_subset("read_file"),
        workspace=workspace,
        events=events,
        **kwargs,
    )
    return agent, events


def test_a_tool_loop_past_the_old_cap_of_thirty_now_finishes(workspace):
    agent, events = _looping_agent(workspace, 45)
    result = agent.run("keep reading")
    assert result.stop_reason == "answered"
    assert result.content == "finished"
    assert result.rounds == 46
    assert not events.of_type("agent_round_cap_reached")


def test_a_configured_round_cap_still_stops_the_loop(workspace):
    agent, events = _looping_agent(workspace, 45, max_tool_rounds=4)
    result = agent.run("keep reading")
    assert result.stop_reason == "round_cap"
    assert events.of_type("agent_round_cap_reached")


def test_format_retries_are_unlimited(tmp_path):
    """The old cap of 2 retries gave up on the third malformed ledger."""
    script = [_answer("no ledger here")] * 5 + [
        _answer(plan("R1")),
        _answer(execute("R1")),
        _answer(validate("R1")),
    ]
    outcome = CraftWorkflow().run(_craft_request(tmp_path, script))
    assert outcome.succeeded, outcome.answer


def test_validation_may_send_work_back_indefinitely(tmp_path):
    failing = validate("R1", status="Failed", verdict="VERDICT: FAIL execute — nope")
    script = [plan("R1")] + [execute("R1"), failing] * 5 + [
        execute("R1"),
        validate("R1"),
    ]
    outcome = CraftWorkflow().run(
        _craft_request(tmp_path, [_answer(item) for item in script])
    )
    assert outcome.succeeded, outcome.answer


def test_an_untimed_run_still_reports_how_long_it_took(tmp_path):
    """No budget must not mean no clock: the elapsed figure is what a user reads."""
    ticks = itertools.count(0, 1000)
    events = RecordingEventSink()
    request = _craft_request(
        tmp_path,
        [_answer(plan("R1")), _answer(execute("R1")), _answer(validate("R1"))],
        events=events,
    )
    from logic.workflows.staged import StagedWorkflow
    from logic.workflows.stages import EXECUTE, PLAN, VALIDATE

    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), clock=lambda: next(ticks)
    ).run(request)
    assert outcome.succeeded
    assert events.of_type("workflow_finished")[0].data["elapsed_seconds"] > 0


# -- stopping ------------------------------------------------------------------


def test_a_token_reports_who_asked_first_and_can_be_re_armed():
    token = CancelToken()
    assert not token.requested
    assert token.request("ctrl-c") is True
    assert token.request("again") is False
    assert token.reason == "ctrl-c"  # the first reason wins, not the last
    token.clear()
    assert not token.requested
    assert token.reason == ""


def test_a_stop_after_clear_stop_survives_an_armed_turn_start(tmp_path):
    """#96: `clear_stop` then `stream(..., stop_armed=True)` keeps a stop asked in between, as
    `AutoSE.Session.Limits.stop_before_the_turn_starts_stands` states; without `stop_armed` the
    turn clears it (DR-030.c8, `cleared_at_every_turn`)."""
    from logic.inference.catalog import ModelInfo
    from logic.inference.registry import Provider, register_provider
    from logic.inference.settings import InferenceSettings
    from logic.session import Session
    from logic.tiers import SPARK

    info = ModelInfo(name="m", context_length=262144, supports_tools=True)
    register_provider(
        Provider(
            name="test-limits-96",
            chat_model=lambda settings: ScriptedChatModel([answer("Done.")] * 4),
            catalog=lambda settings: type("C", (), {"list_models": lambda self: (info,)})(),
            is_local=True,
        ),
        replace=True,
    )
    session = Session(
        inference=InferenceSettings(base_url="http://test/v1", model="m", provider="test-limits-96"),
        workspace=Workspace.at(tmp_path), model_info=info, auto_classify=False, default_tier=SPARK,
    )
    session.clear_stop()
    session.request_stop("ctrl-c")
    assert session.run("say done", stop_armed=True).stop_reason == "cancelled"
    session.request_stop("ctrl-c while idle")
    assert session.run("say done").stop_reason != "cancelled"


def test_stopping_an_agent_keeps_the_draft_it_had_written(workspace):
    token = CancelToken()
    agent, events = _looping_agent(workspace, 45, cancel=token)
    token.request("you pressed ctrl-c")

    result = agent.run("keep reading")

    assert result.stop_reason == "cancelled"
    assert not result.complete
    assert events.of_type("agent_cancelled")


def test_the_stop_event_says_whether_a_reply_was_kept(workspace):
    """#150: `agent_cancelled` carries `kept`, whether the call ends with a reply to keep. A
    round the stop cut short is not kept, so a one-round reply stopped mid-stream keeps none."""
    from logic.inference.types import StreamChunk

    def run(rounds):
        token, events = CancelToken(), RecordingEventSink()
        (workspace.root / "m.txt").write_text("x", encoding="utf-8")

        class _Model(ScriptedChatModel):
            def stream(self, messages, **kwargs):
                if len(self.requests) < rounds - 1:
                    self.requests.append({})
                    yield StreamChunk(content="Let me look.")
                    yield StreamChunk(result=calls(tool_call("read_file", path="m.txt"),
                                                   content="Let me look."))
                    return
                yield StreamChunk(content="The bug is in parse()")
                token.request("ctrl-c")
                yield StreamChunk(content=": it splits on")
                yield StreamChunk(result=answer("never reached"))

        agent = _Stage(model=_Model([]), tools=catalog_subset("read_file"),
                       workspace=workspace, events=events, cancel=token)
        stream = agent.stream("why?")
        "".join(stream)
        return stream.result, events.of_type("agent_cancelled")[0].data

    result, data = run(1)
    assert (result.content, data["kept"]) == ("", False)
    result, data = run(2)
    assert (result.content, data["kept"]) == ("Let me look.", True)


def test_a_stop_mid_round_skips_the_tool_calls_that_had_not_run_yet(workspace):
    """A stop lands between tool calls, never in the middle of one."""
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")
    token = CancelToken()

    class _StopOnFirstToolResult(RecordingEventSink):
        def emit(self, event):
            super().emit(event)
            if event.type == "tool_completed":
                token.request("stop now")

    events = _StopOnFirstToolResult()
    model = ScriptedChatModel(
        [
            calls(
                tool_call("read_file", path="m.txt"),
                tool_call("read_file", path="m.txt"),
                content="looking",
            ),
            answer("never reached"),
        ]
    )
    agent = _Stage(
        model=model,
        tools=catalog_subset("read_file"),
        workspace=workspace,
        events=events,
        cancel=token,
    )

    result = agent.run("read both")

    assert result.stop_reason == "cancelled"
    # The first call ran; the second was not dispatched, so the stop cost one
    # tool call rather than the whole round.
    assert len(events.of_type("tool_completed")) == 1
    # The skipped call is answered in the transcript but not counted as work.
    assert result.tool_calls == 1


def test_a_stop_mid_stream_abandons_the_round_still_generating(workspace):
    """A stop must not wait for the round it lands in to finish streaming.

    The first delta of the round in progress has already reached the caller
    when the stop is asked for — that text stays on screen — but the round
    itself is abandoned rather than completed: the result falls back to what
    the previous, finished round had written (DR-030).
    """
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")
    token = CancelToken()

    class _StopAfterFirstDelta(ScriptedChatModel):
        """Requests a stop after the second round's first streamed chunk."""

        def stream(self, *args, **kwargs):
            chunks = super().stream(*args, **kwargs)
            first = next(chunks)
            yield first
            if self.call_count == 2:
                token.request("stop now")
            yield from chunks

    model = _StopAfterFirstDelta(
        [
            calls(tool_call("read_file", path="m.txt"), content="draft answer"),
            answer("a much longer second reply that never finishes streaming"),
        ]
    )
    events = RecordingEventSink()
    agent = _Stage(
        model=model,
        tools=catalog_subset("read_file"),
        workspace=workspace,
        events=events,
        cancel=token,
    )

    stream = agent.stream("read then answer")
    streamed = "".join(stream)
    result = stream.result

    # The finished first round streamed in full, and the abandoned second
    # round's first delta reached the caller before the stop took effect...
    assert streamed == "draft answer" + "a much l"
    # ...but the second round never completed, so the result is the first
    # round's content, not a sentence cut off mid-word.
    assert result.stop_reason == "cancelled"
    assert result.content == "draft answer"
    assert events.of_type("agent_cancelled")
    # The model was never asked for anything past the abandoned round.
    assert model.call_count == 2


def test_stopping_a_staged_run_keeps_its_finished_artifacts(tmp_path):
    token = CancelToken()
    script = [_answer(plan("R1"))] + [_answer(execute("R1"))] * 4

    class _StopAfterPlan(ScriptedChatModel):
        """Presses ctrl-c the moment the first stage finishes streaming."""

        def stream(self, *args, **kwargs):
            yield from super().stream(*args, **kwargs)
            token.request("you pressed ctrl-c")

    request = WorkflowRequest(
        prompt="add a helper",
        workspace=Workspace.at(tmp_path),
        model=_StopAfterPlan(script),
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = CraftWorkflow().run(request)

    assert outcome.stop_reason == "cancelled"
    assert not outcome.succeeded
    # The plan the first stage produced is not thrown away with the run.
    assert "plan" in outcome.artifacts
    assert "Stopped at your request" in outcome.answer
    assert "you pressed ctrl-c" in outcome.answer


def test_a_stopped_stage_does_not_say_it_kept_its_text(tmp_path):
    """#150 in craft: Execute narrates a round ("Let me look.") and is stopped before the
    next. The staged run drops that text (only finished stages' artifacts are kept), so the
    stage's `agent_cancelled` says nothing was kept, as the panel below it does."""
    (tmp_path / "m.txt").write_text("x", encoding="utf-8")
    token = CancelToken()
    script = [
        _answer(plan("R1")),
        calls(tool_call("read_file", path="m.txt"), content="Let me look."),
    ] + [_answer(execute("R1"))] * 2

    class _StopAfterExecutesFirstRound(ScriptedChatModel):
        def stream(self, *args, **kwargs):
            yield from super().stream(*args, **kwargs)
            if self.call_count == 2:
                token.request("you pressed ctrl-c")

    events = RecordingEventSink()
    request = WorkflowRequest(
        prompt="add a helper",
        workspace=Workspace.at(tmp_path),
        model=_StopAfterExecutesFirstRound(script),
        events=events,
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = CraftWorkflow().run(request)

    assert outcome.stop_reason == "cancelled"
    assert "Let me look." not in outcome.answer
    (stopped,) = events.of_type("agent_cancelled")
    assert (stopped.data["stage"], stopped.data["kept"]) == ("execute", False)


def test_a_stopped_run_is_never_reported_as_a_success(tmp_path):
    """DR-009's rule, extended to DR-030's new stop reason."""
    from logic.workflows.base import WorkflowOutcome

    assert not WorkflowOutcome(tier=CRAFT, answer="", stop_reason="cancelled").succeeded


def test_the_error_carries_the_stage_it_stopped_in():
    error = RunCancelled("stopped", stage="execute", reason="ctrl-c")
    assert error.stage == "execute"
    assert error.reason == "ctrl-c"


class _StopDuringToolFreeCall(ScriptedChatModel):
    """Asks for a stop while the model writes a reply it was offered no tools for.

    The forced answer after a stall and the format repair are such calls. They
    block, and nothing in them looks at the cancel token, so a stop pressed
    during them is only seen afterwards (#5).
    """

    def __init__(self, script, token: CancelToken, *, tool_free_reply: str | None = None):
        super().__init__(script)
        self._token = token
        self._tool_free_reply = tool_free_reply

    def complete(self, messages, *, tools=None, **kwargs):
        if tools is None:
            self._token.request("you pressed Stop")
            if self._tool_free_reply is not None:
                self.requests.append({"messages": messages, "tools": None})
                return answer(self._tool_free_reply)
        return super().complete(messages, tools=tools, **kwargs)


def test_a_stop_during_execute_s_forced_answer_is_not_a_success(tmp_path):
    """#5 (DR-030.c10/c11): Execute stalls, the person presses Stop while it
    writes the answer it is asked for with tools removed, and that answer is a
    complete report. The run is `cancelled` and keeps the report."""
    (tmp_path / "m.txt").write_text("x", encoding="utf-8")
    token = CancelToken()
    stalled = [
        calls(tool_call("read_file", path="m.txt"), content="still looking")
        for _ in range(_MAX_STALLED_ROUNDS + _MAX_IDENTICAL_READ_ONLY_CALLS + 2)
    ]
    model = _StopDuringToolFreeCall(
        [_answer(plan("R1")), *stalled], token, tool_free_reply=execute("R1")
    )
    request = WorkflowRequest(
        prompt="add a helper",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = CraftWorkflow().run(request)

    assert outcome.stop_reason == "cancelled"
    assert not outcome.succeeded
    assert any(sent["tools"] is None for sent in model.requests)
    assert {"plan", "execution_summary"} <= set(outcome.artifacts)


@pytest.mark.parametrize("cap", [0, None])
def test_a_stop_during_an_unusable_forced_answer_is_still_a_stop(tmp_path, cap):
    """DR-030: the forced answer the stop was pressed during is empty, so the
    stage ends `stalled`. The run is `cancelled`, with or without a repo cap on
    retries, and no retry that will not happen is announced."""
    from logic.workflows.staged import StagedWorkflow, WorkflowBounds
    from logic.workflows.stages import EXECUTE, PLAN

    (tmp_path / "m.txt").write_text("x", encoding="utf-8")
    token = CancelToken()
    stalled = [
        calls(tool_call("read_file", path="m.txt"), content="still looking")
        for _ in range(_MAX_STALLED_ROUNDS + _MAX_IDENTICAL_READ_ONLY_CALLS + 2)
    ]
    model = _StopDuringToolFreeCall([_answer(plan("R1")), *stalled], token, tool_free_reply="")
    events = RecordingEventSink()
    request = WorkflowRequest(
        prompt="add a helper",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=events,
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    bounds = WorkflowBounds(max_format_retries=cap) if cap is not None else None
    outcome = StagedWorkflow(CRAFT, (PLAN, EXECUTE), bounds=bounds).run(request)

    assert outcome.stop_reason == "cancelled"
    assert any(sent["tools"] is None for sent in model.requests)
    assert not events.of_type("stage_retry")


def test_a_stop_during_the_stalled_rounds_skips_the_forced_answer(workspace):
    """No model call is made for a call the person has already stopped."""
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")
    token = CancelToken()

    class _StopWhenStalled(RecordingEventSink):
        def emit(self, event):
            super().emit(event)
            if event.type == "agent_stalled":
                token.request("you pressed Stop")

    script = [
        calls(tool_call("read_file", path="m.txt"), content="still looking")
        for _ in range(_MAX_STALLED_ROUNDS + _MAX_IDENTICAL_READ_ONLY_CALLS + 2)
    ]
    model = ScriptedChatModel(script + [answer("never asked for")])
    agent = _Stage(model=model, tools=catalog_subset("read_file"), workspace=workspace,
                   events=_StopWhenStalled(), cancel=token)

    result = agent.run("explain this project")

    assert result.stop_reason == "cancelled"
    assert all(request["tools"] is not None for request in model.requests)


def test_a_stop_during_a_spark_answer_is_not_a_success(workspace):
    """Spark reports the agent's own ending: a stop during its last call is a stop."""
    from logic.workflows.spark import SparkWorkflow

    token = CancelToken()

    class _StopDuringAnswer(ScriptedChatModel):
        """The whole answer has been generated when the stop lands."""

        def complete(self, *args, **kwargs):
            result = super().complete(*args, **kwargs)
            token.request("you pressed Stop")
            return result

        def stream(self, *args, **kwargs):
            yield from super().stream(*args, **kwargs)
            token.request("you pressed Stop")

    request = WorkflowRequest(
        prompt="what does this do?",
        workspace=workspace,
        model=_StopDuringAnswer([answer("It parses dates.")]),
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = SparkWorkflow().run(request)

    assert outcome.stop_reason == "cancelled"
    assert not outcome.succeeded


def test_a_stop_during_spark_s_unusable_forced_answer_is_a_stop(tmp_path):
    """DR-030.c10: spark stalls, the stop lands during the forced answer, and
    that answer comes back empty. The run is `cancelled`, not `stalled`."""
    from logic.workflows.spark import SparkWorkflow

    (tmp_path / "m.txt").write_text("x", encoding="utf-8")
    token = CancelToken()
    stalled = [
        calls(tool_call("read_file", path="m.txt"), content="still looking")
        for _ in range(_MAX_STALLED_ROUNDS + _MAX_IDENTICAL_READ_ONLY_CALLS + 2)
    ]
    model = _StopDuringToolFreeCall(stalled, token, tool_free_reply="")
    request = WorkflowRequest(
        prompt="what does this do?",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = SparkWorkflow().run(request)

    assert any(sent["tools"] is None for sent in model.requests)
    assert outcome.stop_reason == "cancelled"


def test_a_stop_during_execute_s_format_repair_is_not_a_success(tmp_path):
    """DR-030.c10/c11 (#5): Execute is the last stage since DR-083, so nothing
    after it checked for a stop asked for during its repair."""
    token = CancelToken()
    model = _StopDuringToolFreeCall(
        [_answer(plan("R1")), _answer("Done, no ledger."), _answer(execute("R1"))], token
    )
    request = WorkflowRequest(
        prompt="add a helper",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = CraftWorkflow().run(request)

    assert outcome.stop_reason == "cancelled"
    assert not outcome.succeeded
    # The repaired report is the stage's finished output, so it is kept.
    assert {"plan", "execution_summary"} <= set(outcome.artifacts)


def test_a_stop_before_a_repair_skips_it_and_keeps_the_work(tmp_path):
    """DR-030 and DR-085: with a stop already asked for, a report without its
    ledger is not sent for a rewrite (a model call), but the work Execute
    already wrote is kept, as `_keep_ledger` keeps it without a call."""
    from logic.inference.types import ToolCall

    (tmp_path / "f.txt").write_text("old\n", encoding="utf-8")
    token = CancelToken()
    edit = CompletionResult(tool_calls=(ToolCall(
        id="c1", name="edit_file",
        arguments={"path": "f.txt", "edits": [{"old_str": "old", "new_str": "new"}]},
        raw_arguments="{}"),))

    class _StopAfterReport(ScriptedChatModel):
        """Stop pressed just after Execute's report has streamed in full."""

        def stream(self, *args, **kwargs):
            yield from super().stream(*args, **kwargs)
            if self.call_count == 3:
                token.request("you pressed Stop")

    model = _StopAfterReport([_answer(plan("R1")), edit, _answer("Done: changed f.txt.")])
    request = WorkflowRequest(
        prompt="add a helper",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = CraftWorkflow().run(request)

    assert outcome.stop_reason == "cancelled"
    assert all(sent["tools"] is not None for sent in model.requests)
    assert {"plan", "execution_summary"} <= set(outcome.artifacts)


def test_a_stop_before_a_repair_on_the_last_attempt_is_still_a_stop(tmp_path):
    """DR-030: with a repo cap on format retries, a stop that skips the repair
    on the last allowed attempt ends the run `cancelled`, not `stage_failed`,
    and no retry that will not happen is announced."""
    from logic.workflows.staged import StagedWorkflow, WorkflowBounds
    from logic.workflows.stages import EXECUTE, PLAN

    token = CancelToken()

    class _StopAfterPlan(ScriptedChatModel):
        """Stop pressed as Plan's ledger-less reply finishes streaming."""

        def stream(self, *args, **kwargs):
            yield from super().stream(*args, **kwargs)
            token.request("you pressed Stop")

    model = _StopAfterPlan([_answer("a plan with no ledger")])
    events = RecordingEventSink()
    request = WorkflowRequest(
        prompt="add a helper",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=events,
        approval_gate=RecordingApprovalGate(default=True),
        cancel=token,
    )
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE), bounds=WorkflowBounds(max_format_retries=0)
    ).run(request)

    assert outcome.stop_reason == "cancelled"
    assert not events.of_type("stage_retry")
    assert len(model.requests) == 1


# -- the shaping caps still work when turned off -------------------------------


def test_unbounded_tool_output_passes_the_whole_result_through():
    bounded = BoundedToolOutput(max_chars=UNLIMITED)
    result = "x" * 50_000
    content, location = bounded.apply("read_file", {}, result)
    assert content == result
    assert location is None


def test_an_unbounded_edit_batch_is_accepted(tmp_path):
    workspace = Workspace.at(tmp_path)
    target = tmp_path / "many.txt"
    # Zero-padded so no `old_str` is a prefix of another line: DR-007 refuses an
    # ambiguous match, which has nothing to do with how many edits are allowed.
    target.write_text("\n".join(f"line {n:03d}" for n in range(40)), encoding="utf-8")
    edits = [
        {"old_str": f"line {n:03d}", "new_str": f"row {n:03d}"} for n in range(40)
    ]

    refused = edit_file("many.txt", edits, workspace=workspace, max_edits_per_call=20)
    assert refused.startswith("Error:")

    accepted = edit_file(
        "many.txt", edits, workspace=workspace, max_edits_per_call=UNLIMITED
    )
    assert accepted.startswith("Edited 40 block(s)")


def test_unbounded_history_keeps_every_round():
    budget = ContextBudget(max_history_rounds=UNLIMITED)
    messages = [{"role": "system", "content": "s"}] + [
        {"role": "assistant", "content": f"round {n}"} for n in range(50)
    ]
    prepared = budget.prepare(messages)
    assert len(prepared.messages) == len(messages)


# -- helpers -------------------------------------------------------------------


def _craft_request(tmp_path, script, *, events=None, cancel=None) -> WorkflowRequest:
    return WorkflowRequest(
        prompt="add a retry helper",
        workspace=Workspace.at(tmp_path),
        model=ScriptedChatModel(script),
        events=events or RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        # Not `cancel or …`: a token nobody has pressed yet is falsy.
        cancel=cancel if cancel is not None else CancelToken(),
    )


# -- the no-progress guard ------------------------------------------------------
#
# DR-030 made rounds unlimited, which removed the only thing that ended a call
# the model could not finish. What ends one now is the absence of progress, so
# these cover the shapes a stall actually takes in a trace: an identical call
# repeated, and the same call respelled to dodge the repeat tally.


def _stalling_agent(workspace, script, **kwargs) -> tuple[_Stage, RecordingEventSink]:
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(script),
        tools=catalog_subset("read_file", "list_files"),
        workspace=workspace,
        events=events,
        **kwargs,
    )
    return agent, events


def test_repeated_identical_reads_are_stopped_as_a_stall(workspace):
    """Unlimited rounds must not mean an unlimited loop.

    Nothing in the script ever answers, so before the no-progress guard this
    ran until the user pressed Stop.
    """
    script = [
        calls(tool_call("read_file", path="m.txt"), content="still looking")
        for _ in range(60)
    ]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("explain this project")

    assert result.stop_reason == "stalled"
    # Stopped in the first handful of rounds rather than running the script out.
    assert result.rounds < 10
    stalled = events.of_type("agent_stalled")
    assert stalled
    assert "learned nothing new" in stalled[0].message


def test_respelling_a_path_does_not_dodge_the_repeat_tally(workspace):
    """`.`, `./` and `.//.` are one directory, so they are one call.

    The tally keys on arguments, and a model that is stalling varies them
    without varying the answer — which is how a loop survived a guard that
    compared them as typed.
    """
    spellings = [".", "./", ".//.", "  .  ", "./././"]
    script = [
        calls(tool_call("list_files", directory=spelling), content="looking")
        for spelling in spellings
    ] + [answer("finished")]
    agent, events = _stalling_agent(workspace, script)
    agent.run("look around")

    refusals = events.of_type("tool_call_repeated")
    assert refusals, "every spelling was treated as a fresh call"
    # The tally keeps climbing across *different* spellings, which is the proof
    # they share one key: compared as typed, each would have sat at count 1.
    assert [event.data["count"] for event in refusals] == [
        _MAX_IDENTICAL_READ_ONLY_CALLS + 1,
        _MAX_IDENTICAL_READ_ONLY_CALLS + 2,
        _MAX_IDENTICAL_READ_ONLY_CALLS + 3,
    ]
    assert [event.data["arguments"]["directory"] for event in refusals] == [
        ".//.",
        "  .  ",
        "./././",
    ]


def test_errors_that_differ_only_in_a_number_are_a_stall(workspace):
    """DR-084: a model asking for p473, then p474, ... gets a fresh-looking
    error every round. The number is not news; the loop is a stall."""
    script = [
        calls(tool_call("read_file", path=f"job{index}.log"), content="checking")
        for index in range(60)
    ]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("look at the job logs")

    assert result.stop_reason == "stalled"
    assert result.rounds < 10
    assert events.of_type("agent_stalled")


def test_errors_that_say_different_things_are_still_progress(workspace):
    names = ["alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta"]
    script = [
        calls(tool_call("read_file", path=f"{name}.txt"), content="checking")
        for name in names
    ] + [answer("none of them exist")]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("which of these files exist?")

    assert result.stop_reason == "answered"
    assert not events.of_type("agent_stalled")


def test_genuine_work_in_many_rounds_is_never_called_a_stall(workspace):
    """The case DR-030 lifted the cap for must survive the new guard."""
    for index in range(40):
        (workspace.root / f"f{index}.txt").write_text(f"body {index}", encoding="utf-8")
    script = [
        calls(tool_call("read_file", path=f"f{index}.txt"), content="reading")
        for index in range(40)
    ] + [answer("finished")]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("read everything")

    assert result.stop_reason == "answered"
    assert result.content == "finished"
    assert result.rounds == 41
    assert not events.of_type("agent_stalled")


def test_re_reading_one_file_between_new_ones_is_not_a_stall(workspace):
    """A round that learns anything resets the count, even if it re-reads too."""
    for index in range(6):
        (workspace.root / f"f{index}.txt").write_text(f"body {index}", encoding="utf-8")
    script = [
        calls(
            tool_call("read_file", call_id="a", path="m.txt"),
            tool_call("read_file", call_id="b", path=f"f{index}.txt"),
            content="reading",
        )
        for index in range(6)
    ] + [answer("finished")]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("read around")

    assert result.stop_reason == "answered"
    assert not events.of_type("agent_stalled")


def test_walking_an_already_read_file_in_slices_is_a_stall(workspace):
    """Every slice differs, but none of them shows a line not already seen.

    One Plan stage read a 450-line file whole and then walked it backwards ten
    lines at a time for 30 minutes: no argument and no result ever repeated.
    """
    (workspace.root / "big.py").write_text(
        "\n".join(f"line {n}" for n in range(1, 121)), encoding="utf-8"
    )
    script = [calls(tool_call("read_file", path="big.py"), content="reading")] + [
        calls(
            tool_call("read_file", path="big.py", start_line=start, end_line=start + 9),
            content="reading",
        )
        for start in range(101, 0, -10)
    ]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("plan")

    assert result.stop_reason == "stalled"
    assert result.rounds < 10
    assert events.of_type("agent_stalled")


def test_reading_a_long_file_in_new_slices_is_progress(workspace):
    """Slices that each show unseen lines are genuine work, however small."""
    (workspace.root / "big.py").write_text(
        "\n".join(f"line {n}" for n in range(1, 201)), encoding="utf-8"
    )
    script = [
        calls(
            tool_call("read_file", path="big.py", start_line=start, end_line=start + 9),
            content="reading",
        )
        for start in range(1, 200, 10)
    ] + [answer("finished")]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("plan")

    assert result.stop_reason == "answered"
    assert not events.of_type("agent_stalled")


def test_flipping_a_file_between_two_versions_is_a_stall(workspace):
    """Each write changes the file, but only back to a version already seen."""
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(
            [
                calls(
                    tool_call(
                        "write_file", path="t.py", content=f"v{index % 2}\n"
                    ),
                    content="trying",
                )
                for index in range(40)
            ]
        ),
        tools=catalog_subset("read_file", "write_file"),
        workspace=workspace,
        events=events,
    )
    result = agent.run("fix the test")

    assert result.stop_reason == "stalled"
    assert result.rounds < 12


def test_copying_one_script_into_new_paths_is_a_stall(workspace):
    """Each write is a new path, but the same content, read back the same."""
    script = "print('checking the same thing again')\n" * 3
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(
            [
                calls(
                    tool_call("write_file", path=f"t{index}/check.py", content=script),
                    content="again",
                )
                for index in range(40)
            ]
        ),
        tools=catalog_subset("read_file", "write_file"),
        workspace=workspace,
        events=events,
    )
    result = agent.run("check it")

    assert result.stop_reason == "stalled"
    assert result.rounds < 12


def test_running_copies_of_one_script_is_a_stall(workspace):
    """Each copy has a new name, and the command echoes it, but nothing else differs."""
    script = "console.log('checking the same thing again');\n" * 3
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(
            [
                calls(
                    tool_call("write_file", path=f"debug{index}.js", content=script),
                    tool_call("run_command", command=f"echo ran debug{index}.js"),
                    content="again",
                )
                for index in range(40)
            ]
        ),
        tools=catalog_subset("read_file", "write_file", "run_command"),
        workspace=workspace,
        events=events,
    )
    result = agent.run("check it")

    assert result.stop_reason == "stalled"
    assert result.rounds < 12


def test_numbered_copies_with_timed_output_are_a_stall(workspace):
    """Copies differ only in a number, runs only in how long they took."""
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(
            [
                calls(
                    tool_call(
                        "write_file",
                        path=f"check{index}.js",
                        content=f"// check {index}\n" + "expect(render()).toBe(1);\n" * 4,
                    ),
                    tool_call(
                        "run_command",
                        command=f"echo 'Tests: 1 failed, Time: {index}.{index}2 s'",
                    ),
                    content="again",
                )
                for index in range(40)
            ]
        ),
        tools=catalog_subset("read_file", "write_file", "run_command"),
        workspace=workspace,
        events=events,
    )
    result = agent.run("check it")

    assert result.stop_reason == "stalled"
    assert result.rounds < 12


def test_writing_the_same_short_file_to_several_paths_is_progress(workspace):
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(
            [
                calls(
                    tool_call("write_file", path=f"pkg{index}/__init__.py", content=""),
                    content="w",
                )
                for index in range(15)
            ]
            + [answer("finished")]
        ),
        tools=catalog_subset("read_file", "write_file"),
        workspace=workspace,
        events=events,
    )
    result = agent.run("make packages")

    assert result.stop_reason == "answered"
    assert not events.of_type("agent_stalled")


def test_writing_new_versions_of_a_file_is_progress(workspace):
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(
            [
                calls(tool_call("write_file", path="t.py", content=f"v{index}\n"), content="w")
                for index in range(15)
            ]
            + [answer("finished")]
        ),
        tools=catalog_subset("read_file", "write_file"),
        workspace=workspace,
        events=events,
    )
    result = agent.run("write it")

    assert result.stop_reason == "answered"
    assert not events.of_type("agent_stalled")


def test_unlimited_empty_turn_nudges_do_not_raise(workspace):
    """`None` is DR-030's "no limit"; it used to be compared against an int."""
    script = [answer(""), answer(""), answer("finally")]
    agent, _ = _stalling_agent(workspace, script, max_empty_turn_nudges=UNLIMITED)
    result = agent.run("say something")
    assert result.content == "finally"


# -- a stall that is really a context window ------------------------------------
#
# The failure this covers reached a user as "Stopped — Stalled" on `tell me
# about this project`: Ollama was serving a 262k-capable model in a 4,096-token
# window, the budget evicted each round's tool results to fit, and the model
# re-read the file it could no longer see. Blaming the model there sends the
# user to swap it, which cannot help.
#
# The shape matters. Repeating one call *identically* never evicts anything —
# the repeat guard refuses the third one and the refusal is two lines long. It
# is the model that respells its way around that tally, cycling a few real
# calls whose results it has already been given, that keeps filling the window
# while learning nothing. That is what the trace showed, and what these build.


def _cycling_reader(workspace, limit, files="abc"):
    """An agent that re-reads a few large files in rotation, forever."""
    for name in files:
        (workspace.root / f"{name}.txt").write_text(name * 40_000, encoding="utf-8")
    script = [
        calls(tool_call("read_file", path=f"{name}.txt"), content="looking")
        for name in itertools.islice(itertools.cycle(files), 60)
    ]
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(script),
        tools=catalog_subset("read_file", "list_files"),
        workspace=workspace,
        events=events,
        budget=ContextBudget(context_limit=limit),
    )
    return agent, events


def test_a_stall_caused_by_eviction_is_reported_as_the_window_not_the_model(workspace):
    """The no-progress guard must not blame a model the budget is starving."""
    agent, events = _cycling_reader(workspace, limit=4096)
    result = agent.run("tell me about this project")

    assert result.stop_reason == "context_thrashing"
    assert not events.of_type("agent_stalled")
    thrashing = events.of_type("agent_context_thrashing")
    assert thrashing
    assert "4,096-token context window" in thrashing[0].message
    # The advice has to point at the window, not at the model.
    assert "being made to forget" in thrashing[0].message
    assert thrashing[0].data["context_limit"] == 4096
    # Every one of the rounds it gave up over had lost history.
    assert all(
        metric.dropped_message_count
        for metric in result.context_metrics[-thrashing[0].data["stalled_rounds"] :]
    )


def test_a_stall_with_room_to_spare_is_still_blamed_on_the_model(workspace):
    """The new diagnosis must not swallow the old one.

    A model that loops in a window big enough to hold everything it read is
    genuinely going in circles, and `agent_stalled` is the honest verdict.
    """
    script = [
        calls(tool_call("read_file", path="m.txt"), content="still looking")
        for _ in range(60)
    ]
    agent, events = _stalling_agent(
        workspace, script, budget=ContextBudget(context_limit=128_000)
    )
    result = agent.run("explain this project")

    assert result.stop_reason == "stalled"
    stalled = events.of_type("agent_stalled")
    assert stalled
    assert not events.of_type("agent_context_thrashing")
    # Nothing was evicted, so nothing is said about the window.
    assert stalled[0].data["evicting_rounds"] == 0
    assert "context window" not in stalled[0].message


def test_a_stall_that_only_partly_evicted_still_mentions_the_window(workspace):
    """Between the two verdicts is a case that must not be reported as either.

    The model began looping while it still had what it had read, so the window
    is not the cause — but it is short enough to be making things worse, and a
    verdict that says only "the model went in circles" sends the user to change
    the one thing that was not the whole problem.
    """
    agent, events = _cycling_reader(workspace, limit=8192)
    result = agent.run("tell me about this project")

    assert result.stop_reason == "stalled"
    stalled = events.of_type("agent_stalled")
    assert stalled
    assert 0 < stalled[0].data["evicting_rounds"] < stalled[0].data["stalled_rounds"]
    assert "raising it may help as well" in stalled[0].message


def test_a_stalled_stage_answers_from_what_it_gathered_when_tools_are_removed(workspace):
    """A stall asks once for the answer with no tools before giving up.

    Retrying the stage from scratch discarded everything it had read and
    walked into the same loop again; the forced answer keeps it.
    """
    script = [
        calls(tool_call("read_file", path="m.txt"), content="still looking")
        # One read that learns something, then six that do not: the stall.
        for _ in range(7)
    ] + [answer("the plan")]
    agent, events = _stalling_agent(workspace, script)
    result = agent.run("explain this project")

    assert result.stop_reason == "answered"
    assert result.content == "the plan"
    nudged = events.of_type("agent_nudged")
    assert any("tools disabled" in event.message for event in nudged)


def test_a_write_cut_off_by_the_output_limit_is_not_run(workspace):
    """A truncated write_file would write a truncated file; it is refused instead."""
    cut = CompletionResult(
        content="",
        tool_calls=(tool_call("write_file", path="new.txt", content="partial"),),
        finish_reason="length",
    )
    agent = _Stage(
        model=ScriptedChatModel([cut, answer("done")]),
        tools=catalog_subset("write_file", "read_file"),
        workspace=workspace,
        events=RecordingEventSink(),
    )
    agent.run("write it")
    assert not (workspace.root / "new.txt").exists()


def test_resending_a_failing_write_is_stopped_as_a_stall(workspace):
    """A failing write changes nothing, so repeating it is no progress."""
    broken = calls(tool_call("write_file", path="x.txt"), content="writing")
    agent = _Stage(
        model=ScriptedChatModel([broken] * 40),
        tools=catalog_subset("write_file", "read_file"),
        workspace=workspace,
        events=RecordingEventSink(),
    )
    result = agent.run("write it")
    assert result.stop_reason == "stalled"
    assert result.rounds < 10


# -- a failed write sent again (DR-070) -----------------------------------------


def _bad_edit(old: str = "assert divide(10, 2) == 5", new: str = "x"):
    """An edit whose old text is not in t.py, as qwen3:8b kept sending."""
    return calls(
        tool_call("edit_file", path="t.py", edits=[{"old_str": old, "new_str": new}]),
        content="editing",
    )


def _editing_agent(workspace, script, **kwargs) -> tuple[_Stage, RecordingEventSink]:
    (workspace.root / "t.py").write_text("def test_add():\n    pass\n", encoding="utf-8")
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel(script),
        tools=kwargs.pop("tools", catalog_subset("edit_file", "write_file", "read_file")),
        workspace=workspace,
        events=events,
        **kwargs,
    )
    return agent, events


def _edits_run(events: RecordingEventSink) -> int:
    return sum(1 for e in events.of_type("tool_called") if e.data.get("tool") == "edit_file")


def test_a_failed_edit_sent_again_is_refused_without_running(workspace):
    """The same edit against unchanged files can only fail the same way.

    A read in between changes no file, so it does not make the repeat worth
    running: on qwen3:8b the model re-read the file and then sent the same
    failing edit again.
    """
    agent, events = _editing_agent(
        workspace,
        [
            _bad_edit(),
            calls(tool_call("read_file", path="t.py"), content="looking"),
            _bad_edit(),
            answer("done"),
        ],
    )
    result = agent.run("fix it")

    assert result.content == "done"
    assert _edits_run(events) == 1
    refused = events.of_type("tool_call_repeated")
    assert len(refused) == 1
    assert refused[0].data["tool"] == "edit_file"
    assert refused[0].data["count"] == 2
    assert not events.of_type("agent_stalled")


def test_the_refusal_tells_the_model_not_to_resend_it(workspace):
    model = ScriptedChatModel([_bad_edit(), _bad_edit(), answer("done")])
    (workspace.root / "t.py").write_text("x\n", encoding="utf-8")
    _Stage(
        model=model,
        tools=catalog_subset("edit_file", "read_file"),
        workspace=workspace,
        events=RecordingEventSink(),
    ).run("fix it")

    last_request = model.requests[-1]
    refusal = last_request["messages"][-1]["content"]
    assert refusal.startswith("Refused: you already sent this exact edit_file call for t.py")
    assert "it was not run" in refusal


def test_a_failed_edit_sent_a_third_time_ends_the_stage(workspace):
    """The third send ends the call at once, not six stalled rounds later.

    It ends the way a stall does, with one request for the answer and the
    tools removed, so the stage still reports what it did.
    """
    agent, events = _editing_agent(
        workspace, [_bad_edit(), _bad_edit(), _bad_edit(), answer("what I did")]
    )
    result = agent.run("fix it")

    assert result.stop_reason == "answered"
    assert result.content == "what I did"
    assert result.rounds == 3
    assert _edits_run(events) == 1
    (stalled,) = events.of_type("agent_stalled")
    assert stalled.message == (
        "test-stage stopped after sending the same failing edit_file call for "
        "t.py 3 times"
    )
    assert not events.of_type("agent_context_thrashing")


def test_two_different_failed_edits_both_run(workspace):
    agent, events = _editing_agent(
        workspace, [_bad_edit("a"), _bad_edit("b"), answer("done")]
    )
    agent.run("fix it")

    assert _edits_run(events) == 2
    assert not events.of_type("tool_call_repeated")


def test_two_failed_edits_alternated_are_each_refused_on_their_second_send(workspace):
    """One run alternated two failing edits; each is its own repeat."""
    agent, events = _editing_agent(
        workspace,
        [_bad_edit("a"), _bad_edit("b"), _bad_edit("a"), _bad_edit("b"), answer("done")],
    )
    result = agent.run("fix it")

    assert result.content == "done"
    assert _edits_run(events) == 2
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2, 2]
    assert not events.of_type("agent_stalled")


def test_a_failed_edit_runs_again_once_a_write_has_changed_the_file(workspace):
    """After a write succeeds, the same edit may now match, so it runs."""
    agent, events = _editing_agent(
        workspace,
        [
            _bad_edit("old", "new"),
            calls(tool_call("write_file", path="t.py", content="old\n"), content="writing"),
            _bad_edit("old", "new"),
            answer("done"),
        ],
    )
    agent.run("fix it")

    assert _edits_run(events) == 2
    assert not events.of_type("tool_call_repeated")
    assert (workspace.root / "t.py").read_text(encoding="utf-8") == "new\n"


def test_a_failed_edit_runs_again_once_a_command_has_run(workspace):
    """A shell command may change files, so it clears the record too."""
    agent, events = _editing_agent(
        workspace,
        [
            _bad_edit("old", "new"),
            calls(tool_call("run_command", command="echo old > t.py"), content="fixing"),
            _bad_edit("old", "new"),
            answer("done"),
        ],
        tools=catalog_subset("edit_file", "read_file", "run_command"),
        approval_gate=RecordingApprovalGate(default=True),
    )
    agent.run("fix it")

    assert _edits_run(events) == 2
    assert not events.of_type("tool_call_repeated")
    assert (workspace.root / "t.py").read_text(encoding="utf-8") == "new\n"


def _between_two_failed_edits(
    workspace, *middle, approve: bool, tools=("run_command",), gate=None, **kwargs
):
    """Send a failing edit, then the `middle` calls, then the same failing edit again."""
    agent, events = _editing_agent(
        workspace,
        [_bad_edit("old", "new"), *(calls(m, content="trying") for m in middle),
         _bad_edit("old", "new"), answer("done")],
        tools=catalog_subset("edit_file", "write_file", "read_file", *tools),
        approval_gate=gate or RecordingApprovalGate(default=approve),
        **kwargs,
    )
    agent.run("fix it")
    return events


def test_a_denied_command_leaves_the_failed_edit_refused(workspace):
    """A command the person denied did not run, so no file changed (#58)."""
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", command="echo old > t.py"), approve=False
    )

    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]
    assert (workspace.root / "t.py").read_text(encoding="utf-8") == "def test_add():\n    pass\n"


def test_an_unknown_tool_leaves_the_failed_edit_refused(workspace):
    """A made-up tool name runs nothing, so it does not clear the record (#58)."""
    events = _between_two_failed_edits(
        workspace, tool_call("fix_everything", path="t.py"), approve=True
    )

    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


def test_a_web_call_that_ran_leaves_the_failed_edit_refused(workspace):
    """A fetch runs but changes no file in the workspace (DR-070, #58)."""
    events = _between_two_failed_edits(
        workspace, tool_call("fetch_url", url="http://127.0.0.1:9/"), approve=True,
        tools=("fetch_url",),
    )

    assert [e.data["tool"] for e in events.of_type("tool_called")] == ["edit_file", "fetch_url"]
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


@pytest.mark.parametrize("tool", ["fetch_url", "web_search"])
def test_a_web_call_that_returned_a_page_leaves_the_failed_edit_refused(workspace, tool):
    """A web call that succeeded still changed no file in the workspace (#58)."""
    def page(**_):
        return "Example Domain. This domain is for use in examples."

    args = {"url": "https://example.test/"} if tool == "fetch_url" else {"query": "x"}
    events = _between_two_failed_edits(
        workspace, tool_call(tool, **args), approve=True, tools=(tool,),
        tool_overrides={tool: page},
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == tool]
    assert not done.data["failed"]
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


def test_a_denied_write_back_to_an_earlier_version_leaves_the_failed_edit_refused(workspace):
    """A denied write whose file is at a version the stage already wrote takes the
    revert path; it still changed no file (#58)."""
    agent, events = _editing_agent(
        workspace,
        [
            calls(tool_call("write_file", path="a.py", content="one\n")),
            _bad_edit("old", "new"),
            calls(tool_call("write_file", path="a.py", content="two\n")),
            _bad_edit("old", "new"),
            answer("done"),
        ],
        # The first write and the edit are approved, the second write is not.
        approval_gate=RecordingApprovalGate(True, True, False, default=False),
        approval_policy=ApprovalPolicy.including_edits(),
    )
    agent.run("fix it")

    assert (workspace.root / "a.py").read_text(encoding="utf-8") == "one\n"
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


@pytest.mark.parametrize(
    "command",
    [{"command": "echo old > t.py", "cwd": "nope"}, {"command": "cat /etc/hostname"}],
    ids=["missing-cwd", "outside-path"],
)
def test_a_command_refused_by_its_own_checks_leaves_the_failed_edit_refused(
    workspace, command
):
    """`run_command` refused it before starting a shell, so no file changed (#121)."""
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", **command), approve=True
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["failed"]
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


def test_a_command_that_timed_out_lets_the_failed_edit_run_again(workspace):
    """A command that timed out started and ran until it was stopped, so it may have
    changed files; its error result still clears the record (DR-070)."""
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", command="sleep 5"), approve=True,
        tool_overrides={"run_command": partial(run_command, timeout=0.3)},
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["preview"].startswith("Error: command timed out")
    assert _edits_run(events) == 2
    assert not events.of_type("tool_call_repeated")


def test_a_command_that_failed_after_its_process_started_lets_the_failed_edit_run_again(
    workspace, monkeypatch,
):
    """A timeout `communicate` cannot use (NaN) fails only after the shell was started,
    so the call counts as started and clears the record (#121). The model cannot send a
    timeout any more (GHSA-r238-5fvh-pr53), so the limit itself is made NaN here."""
    from logic.common.tools import shell as shell_module

    monkeypatch.setattr(shell_module, "duration_limit", lambda _timeout: float("nan"))
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", command="true"), approve=True,
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["preview"].startswith("Error: tool 'run_command' failed")
    assert _edits_run(events) == 2
    assert not events.of_type("tool_call_repeated")


def test_a_denied_write_leaves_the_failed_edit_refused(workspace):
    """A write the person denied at the approval prompt changed no file (#58)."""
    events = _between_two_failed_edits(
        workspace, tool_call("write_file", path="other.py", content="x\n"), approve=False,
        gate=RecordingApprovalGate(True, False, default=False),
        approval_policy=ApprovalPolicy.including_edits(),
    )

    assert not (workspace.root / "other.py").exists()
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


BACKGROUND = ("run_command", "process_output", "stop_process")


@pytest.fixture
def manager(monkeypatch):
    """The session's background commands, wired in as spark and the stages do (DR-062)."""
    monkeypatch.setattr(background_tools, "FIRST_LOOK_SECONDS", 0.3)
    made = ProcessManager(stop_grace=0.5)
    yield made
    made.stop_all()


def _background_overrides(manager: ProcessManager) -> dict:
    return {
        "run_command": partial(run_command, processes=manager),
        "process_output": partial(process_output, processes=manager),
        "stop_process": partial(stop_process, processes=manager),
    }


@pytest.mark.parametrize(
    ("middle", "said"),
    [
        (tool_call("process_output"), NO_BACKGROUND_PROCESSES),
        (tool_call("process_output", process_id="p999999"), "Error: "),
        (tool_call("stop_process", process_id="p999999"), "Error: "),
    ],
    ids=["nothing-started", "unknown-output", "unknown-stop"],
)
def test_a_background_call_that_found_no_process_leaves_the_failed_edit_refused(
    workspace, manager, middle, said
):
    """No background command exists, so nothing could have changed the file (#58)."""
    events = _between_two_failed_edits(
        workspace, middle, approve=True, tools=BACKGROUND,
        tool_overrides=_background_overrides(manager),
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == middle.name]
    assert done.data["preview"].startswith(said)
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


def test_a_background_call_with_no_process_manager_leaves_the_failed_edit_refused(workspace):
    """A run that cannot keep a command in the background has none to read (#58)."""
    events = _between_two_failed_edits(
        workspace, tool_call("process_output"), approve=True, tools=BACKGROUND
    )

    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


@pytest.mark.parametrize(
    "middle",
    [tool_call("process_output"), tool_call("stop_process", process_id="FIRST")],
    ids=["read", "stop"],
)
def test_reading_or_stopping_a_background_command_lets_the_failed_edit_run_again(
    workspace, manager, middle
):
    """A background command may have changed the files since the edit failed, so
    reading or stopping it clears the record (DR-062, DR-070)."""
    # Started before the failing edit, so its own run does not clear the record.
    # One still running when it is stopped, so the stop really stops it; one that
    # has ended when it is read, so the read does not wait for news.
    stopping = middle.name == "stop_process"
    first = manager.start("sleep 30" if stopping else "echo started", cwd=workspace.root)
    if stopping:
        middle = tool_call("stop_process", process_id=first.id)
    events = _between_two_failed_edits(
        workspace, middle, approve=True, tools=BACKGROUND,
        tool_overrides=_background_overrides(manager),
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == middle.name]
    assert not done.data["failed"]
    if stopping:
        assert done.data["preview"].startswith(f"Stopped process {first.id}")
    assert _edits_run(events) == 2
    assert not events.of_type("tool_call_repeated")


def test_a_repeated_shell_command_with_the_same_output_is_stopped_as_a_stall(workspace):
    """A command re-run without any edit in between teaches nothing new."""
    same = calls(tool_call("run_command", command="echo hi"), content="checking")
    agent = _Stage(
        model=ScriptedChatModel([same] * 40),
        tools=catalog_subset("run_command", "read_file"),
        workspace=workspace,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
    )
    result = agent.run("check it")
    assert result.stop_reason == "stalled"
    assert result.rounds < 10


def test_a_stage_that_must_change_files_is_told_when_it_has_not(workspace):
    """An execute-like stage may not finish having written nothing."""
    agent = _Stage(
        model=ScriptedChatModel([
            answer("done, nothing to change"),
            calls(tool_call("write_file", path="a.txt", content="x")),
            answer("implemented"),
        ]),
        tools=catalog_subset("write_file", "read_file"),
        workspace=workspace,
        events=RecordingEventSink(),
    )
    agent.requires_changes = True
    result = agent.run("implement it")
    assert result.content == "implemented"
    assert (workspace.root / "a.txt").read_text(encoding="utf-8") == "x"


@pytest.mark.parametrize("stage", ["plain", "read-only", "execute"])
@pytest.mark.parametrize(
    "arguments", [{"cmd": "echo old > t.py"}, {}, {"cwd": "."}],
    ids=["misnamed", "no-arguments", "no-command"],
)
def test_a_run_command_with_arguments_that_do_not_fit_leaves_the_failed_edit_refused(
    workspace, stage, arguments
):
    """`cmd` for `command`: the handler was never entered, so nothing started (#121).
    Also when a stage wraps `run_command` in a handler that takes any keyword: the
    read-only stages' shell, and Execute's command record (`_track_commands`)."""
    overrides = (
        {"run_command": _reading_shell(run_command, "Plan")} if stage == "read-only" else {}
    )
    agent, events = _editing_agent(
        workspace,
        [_bad_edit("old", "new"),
         calls(tool_call("run_command", **arguments), content="trying"),
         _bad_edit("old", "new"), answer("done")],
        tools=catalog_subset("edit_file", "write_file", "read_file", "run_command"),
        approval_gate=RecordingApprovalGate(default=True),
        tool_overrides=overrides,
    )
    if stage == "execute":
        _track_commands(agent, RequestMemory("fix it"))
    agent.run("fix it")

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["preview"].startswith("Error: invalid arguments for tool 'run_command'")
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


@pytest.mark.parametrize("stage", ["plain", "read-only"])
@pytest.mark.parametrize(
    "arguments",
    [{"command": "pwd", "cwd": None}, {"command": None}, {"command": 123}],
    ids=["null-cwd", "null-command", "number-command"],
)
def test_a_run_command_with_arguments_of_the_wrong_type_leaves_the_failed_edit_refused(
    workspace, stage, arguments
):
    """Names that fit but values that are not text: refused before anything starts (#121)."""
    overrides = (
        {"run_command": _reading_shell(run_command, "Plan")} if stage == "read-only" else {}
    )
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", **arguments), approve=True,
        tool_overrides=overrides,
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["preview"].startswith("Error: invalid arguments for tool 'run_command'")
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


@pytest.mark.parametrize(
    "arguments",
    [{"command": "echo hi\x00x"}, {"command": "echo hi", "cwd": "a\x00b"},
     {"command": "echo hi", "cwd": "a" * 5000}, {"command": "echo hi \ud800"},
     {"command": "echo hi", "cwd": "loop-a/x"}],
    ids=["nul-in-command", "nul-in-cwd", "cwd-too-long", "lone-surrogate", "cwd-in-symlink-loop"],
)
def test_a_run_command_that_failed_before_starting_leaves_the_failed_edit_refused(
    workspace, arguments
):
    """Raised before a shell starts (a NUL byte, a name too long): nothing ran (#121)."""
    (workspace.root / "loop-a").symlink_to("loop-b")
    (workspace.root / "loop-b").symlink_to("loop-a")
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", **arguments), approve=True
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["failed"]
    assert _edits_run(events) == 1
    assert [e.data["count"] for e in events.of_type("tool_call_repeated")] == [2]


def test_a_writing_command_a_read_only_stage_refused_leaves_the_failed_edit_refused(
    workspace,
):
    """The read-only stages' shell refuses a command that writes before running it."""
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", command="echo old > t.py"), approve=True,
        tool_overrides={"run_command": _reading_shell(run_command, "Plan")},
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["preview"].startswith("Refused: Plan does not change files")
    assert _edits_run(events) == 1


def test_a_background_command_with_no_process_manager_leaves_the_failed_edit_refused(
    workspace,
):
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", command="sleep 1 &"), approve=True
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["preview"].startswith("Error: this run cannot keep a command running")
    assert _edits_run(events) == 1


def test_a_background_command_the_manager_could_not_start_leaves_the_failed_edit_refused(
    workspace, manager
):
    manager.stop_all()
    events = _between_two_failed_edits(
        workspace, tool_call("run_command", command="sleep 1", background=True),
        approve=True, tool_overrides=_background_overrides(manager),
    )

    (done,) = [e for e in events.of_type("tool_completed") if e.data["tool"] == "run_command"]
    assert done.data["preview"].startswith("Error:")
    assert not manager.running()
    assert _edits_run(events) == 1


# -- a stage stuck on the same failure (DR-030 as amended for #130) -------------


class _Pauses:
    """Records the format-retry pauses instead of waiting them out."""

    def __init__(self, on_pause=None) -> None:
        self.seconds: list[float] = []
        self._on_pause = on_pause

    def __call__(self, cancel: CancelToken, seconds: float) -> None:
        self.seconds.append(seconds)
        if self._on_pause is not None:
            self._on_pause(cancel)


def _malformed(i: int) -> CompletionResult:
    """A ledger whose one line is malformed differently each time."""
    return _answer(f"The plan.\n\n## REQUIREMENTS STATUS\n- R1 step {i} has no status")


def test_a_stage_refused_the_same_way_five_times_in_a_row_fails(tmp_path):
    """#130: with no cap configured, a model that never writes the ledger is not
    asked forever. Five attempts (each a call and a repair), three pauses (none
    before the first retry), then a failed stage whose message names the reason."""
    from logic.workflows.staged import (
        RETRY_PAUSE_SECONDS,
        SAME_FAILURE_LIMIT,
    )

    assert SAME_FAILURE_LIMIT == 5
    events = RecordingEventSink()
    request = _craft_request(tmp_path, [_answer("1. Add a docstring.")] * 40, events=events)
    pauses = _Pauses()
    outcome = CraftWorkflow(pause=pauses).run(request)

    assert outcome.stop_reason == "stage_failed"
    assert not outcome.succeeded
    assert "plan stage failed" in outcome.answer
    assert "5 attempts in a row failed for the same reason" in outcome.answer
    assert "Missing the '## REQUIREMENTS STATUS' section" in outcome.answer
    assert "tuning.craft.max_format_retries" in outcome.answer
    assert len(request.model.requests) == 2 * SAME_FAILURE_LIMIT
    assert len(events.of_type("stage_retry")) == SAME_FAILURE_LIMIT - 1
    assert pauses.seconds == [RETRY_PAUSE_SECONDS] * (SAME_FAILURE_LIMIT - 2)


def test_a_malformed_line_that_changes_each_time_is_still_the_same_reason(tmp_path):
    """#161: the complaint quotes the model's line, but the line is the model's text, not the
    reason. A different malformed line each time is the same reason, so the stage stops after
    five, as for a missing ledger."""
    script = [r for i in range(8) for r in (_malformed(i), _malformed(100 + i))]
    script += [_answer(plan("R1")), _answer(execute("R1"))]
    outcome = CraftWorkflow(pause=_Pauses()).run(_craft_request(tmp_path, script))

    assert outcome.stop_reason == "stage_failed"
    assert "5 attempts in a row failed for the same reason" in outcome.answer
    assert "Malformed ledger line" in outcome.answer


def test_a_status_the_stage_may_not_use_is_one_reason_whatever_it_says(tmp_path):
    """#161: a refused status counts by its requirement and the statuses allowed, not by the
    status the model wrote."""
    statuses = ["Done", "Finished", "Complete", "Implemented", "Verified", "OK", "Yes"]
    script = [r for status in statuses for r in (
        _answer(f"The plan.\n\n## REQUIREMENTS STATUS\n- R1 [{status}] — a step"),) * 2]
    script += [_answer(plan("R1")), _answer(execute("R1"))]
    outcome = CraftWorkflow(pause=_Pauses()).run(_craft_request(tmp_path, script))

    assert outcome.stop_reason == "stage_failed"
    assert "5 attempts in a row failed for the same reason" in outcome.answer


def test_a_model_whose_complaint_changes_kind_is_still_retried(tmp_path):
    """DR-030's "a fourth attempt at a ledger" still gets through, and so does a ninth, when
    the reason itself changes: a malformed line, then no ledger at all, by turns."""
    script = [r for i in range(4) for r in (
        _malformed(i), _malformed(100 + i), _answer("no ledger here"), _answer("no ledger here"))]
    script += [_answer(plan("R1")), _answer(execute("R1"))]
    pauses = _Pauses()
    outcome = CraftWorkflow(pause=pauses).run(_craft_request(tmp_path, script))

    assert outcome.succeeded, outcome.answer
    assert len(pauses.seconds) == 7


def test_the_count_starts_again_when_the_reason_changes(tmp_path):
    """Four refusals for a missing ledger, one for a malformed line, then four more
    for a missing ledger: never five in a row, so the ninth reply is adopted."""
    missing = [_answer("no ledger here")] * 8
    script = missing + [_malformed(1), _malformed(2)] + missing + [
        _answer(plan("R1")),
        _answer(execute("R1")),
    ]
    outcome = CraftWorkflow(pause=_Pauses()).run(_craft_request(tmp_path, script))
    assert outcome.succeeded, outcome.answer


def test_the_first_format_retry_is_not_delayed(tmp_path):
    """The common case — one refusal, then a valid ledger — waits for nothing."""
    script = [_answer("no ledger"), _answer("still none"), _answer(plan("R1")),
              _answer(execute("R1"))]
    pauses = _Pauses()
    outcome = CraftWorkflow(pause=pauses).run(_craft_request(tmp_path, script))
    assert outcome.succeeded, outcome.answer
    assert pauses.seconds == []


@pytest.mark.parametrize("retries", [0, 2, 9])
def test_a_configured_retry_cap_applies_exactly_and_alone(tmp_path, retries):
    """An explicit `max_format_retries` is not cut short by the same-reason stop:
    N retries means N + 1 attempts, with the old message."""
    from logic.workflows.staged import StagedWorkflow, WorkflowBounds
    from logic.workflows.stages import EXECUTE, PLAN

    request = _craft_request(tmp_path, [_answer("1. Add a docstring.")] * 40)
    pauses = _Pauses()
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE), bounds=WorkflowBounds(max_format_retries=retries), pause=pauses
    ).run(request)

    assert outcome.stop_reason == "stage_failed"
    assert f"after {retries + 1} attempt(s)" in outcome.answer
    assert "in a row" not in outcome.answer
    assert len(request.model.requests) == 2 * (retries + 1)
    assert len(pauses.seconds) == max(0, retries - 1)


def test_a_stop_during_the_pause_ends_the_run_with_no_further_request(tmp_path):
    """The pause is where a stuck run spends its time now, so a stop there is a stop."""
    request = _craft_request(tmp_path, [_answer("1. Add a docstring.")] * 40)
    pauses = _Pauses(on_pause=lambda cancel: cancel.request("you pressed Stop"))
    outcome = CraftWorkflow(pause=pauses).run(request)

    assert outcome.stop_reason == "cancelled"
    assert len(pauses.seconds) == 1
    assert len(request.model.requests) == 4


def test_the_real_pause_is_cut_short_by_a_stop(tmp_path, monkeypatch):
    """With the default wait, a stop pressed while the run waits before a retry ends
    the run at once, not after the pause (set to a minute here so waiting it out would
    show)."""
    import threading
    import time

    import logic.workflows.staged as staged

    monkeypatch.setattr(staged, "RETRY_PAUSE_SECONDS", 60.0)
    token = CancelToken()

    timers = []

    class _StopOnSecondRetry(RecordingEventSink):
        """Presses Stop 0.2 s after the second retry is announced: during its wait."""

        def emit(self, event):
            super().emit(event)
            if event.type == "stage_retry" and event.data["attempt"] == 2:
                timer = threading.Timer(0.2, token.request, args=("you pressed Stop",))
                timers.append(timer)
                timer.start()

    request = _craft_request(tmp_path, [_answer("1. Add a docstring.")] * 40,
                             events=_StopOnSecondRetry(), cancel=token)
    started = time.monotonic()
    try:
        outcome = CraftWorkflow().run(request)
    finally:
        for timer in timers:
            timer.cancel()

    assert outcome.stop_reason == "cancelled"
    assert time.monotonic() - started < 10
    assert len(request.model.requests) == 4


def test_an_empty_turn_every_time_stops_after_five_and_is_paced(tmp_path):
    """DR-030.c18's other stuck model: a reply that is always empty ends each attempt
    incomplete (after the DR-019 nudges). Those retries are paced and counted too."""
    from logic.workflows.staged import RETRY_PAUSE_SECONDS, SAME_FAILURE_LIMIT

    events = RecordingEventSink()
    request = _craft_request(tmp_path, [_answer("")] * 200, events=events)
    pauses = _Pauses()
    outcome = CraftWorkflow(pause=pauses).run(request)

    assert outcome.stop_reason == "stage_failed"
    assert "5 attempts in a row failed for the same reason" in outcome.answer
    assert "each stopped before finishing (" in outcome.answer
    assert len(events.of_type("stage_retry")) == SAME_FAILURE_LIMIT - 1
    assert pauses.seconds == [RETRY_PAUSE_SECONDS] * (SAME_FAILURE_LIMIT - 2)


def test_an_incomplete_attempt_is_a_different_reason_from_a_refusal(tmp_path):
    """Empty turns and missing ledgers alternating are never five of one reason in a
    row; every retry after the first still waits."""
    stall = [_answer("")] * 3  # one attempt: the reply and the two DR-019 nudges
    refused = [_answer("no ledger here")] * 2  # one attempt: the reply and its repair
    script = (stall + refused) * 4 + [_answer(plan("R1")), _answer(execute("R1"))]
    pauses = _Pauses()
    outcome = CraftWorkflow(pause=pauses).run(_craft_request(tmp_path, script))

    assert outcome.succeeded, outcome.answer
    assert len(pauses.seconds) == 7


def test_an_attempt_cut_off_by_a_configured_round_cap_is_not_counted(tmp_path):
    """A repo that sets `max_tool_rounds` and leaves `max_format_retries` unset: each
    attempt cut off at the round cap may still be making progress, so six of them in a
    row do not end the stage. They are still paced."""
    from logic.workflows.staged import StagedWorkflow, WorkflowBounds
    from logic.workflows.stages import EXECUTE, PLAN

    (tmp_path / "client.py").write_text("def call():\n    return 1\n", encoding="utf-8")
    script = [calls(tool_call("read_file", path="client.py"), content="")] * 6
    script += [_answer(plan("R1")), _answer(execute("R1"))]
    events = RecordingEventSink()
    pauses = _Pauses()
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE), bounds=WorkflowBounds(max_tool_rounds=1), pause=pauses
    ).run(_craft_request(tmp_path, script, events=events))

    assert outcome.succeeded, outcome.answer
    retries = events.of_type("stage_retry")
    assert len(retries) == 6
    assert all("round_cap" in r.data["reason"] for r in retries)
    assert len(pauses.seconds) == 5


def test_a_round_capped_attempt_starts_the_same_reason_count_again(tmp_path):
    """Four refusals, an attempt cut off at a configured round cap, four more of the same
    refusal: never five in a row, so the valid ledger that follows is adopted."""
    from logic.workflows.staged import StagedWorkflow, WorkflowBounds
    from logic.workflows.stages import EXECUTE, PLAN

    (tmp_path / "client.py").write_text("def call():\n    return 1\n", encoding="utf-8")
    refused = [_answer("1. Add a docstring to client.py."), _answer("")]  # reply, failed repair
    script = refused * 4
    script += [calls(tool_call("read_file", path="client.py"), content="")]
    script += refused * 4
    script += [_answer(plan("R1")), _answer(execute("R1"))]
    events = RecordingEventSink()
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE), bounds=WorkflowBounds(max_tool_rounds=1), pause=_Pauses()
    ).run(_craft_request(tmp_path, script, events=events))

    assert outcome.succeeded, outcome.answer
    reasons = [r.data["reason"] for r in events.of_type("stage_retry")]
    assert len(reasons) == 9
    assert "round_cap" in reasons[4]


def test_the_stop_message_ends_the_reason_with_a_full_stop(tmp_path):
    """A complaint with no closing punctuation (a duplicate requirement ID) still reads
    as its own sentence in the stop message."""
    from logic.workflows.staged import StagedWorkflow
    from logic.workflows.stages import EXECUTE, PLAN

    dup = "## REQUIREMENTS STATUS\n- R1 [Not Started] — a\n- R1 [Not Started] — b\n"
    script = [_answer(dup), _answer(dup)] * 5
    outcome = StagedWorkflow(CRAFT, (PLAN, EXECUTE), pause=_Pauses()).run(
        _craft_request(tmp_path, script)
    )
    assert not outcome.succeeded
    assert "Duplicate requirement ID: R1. Another attempt" in outcome.answer, outcome.answer


def test_the_wait_ends_soon_after_a_stop_from_another_thread():
    """`_wait` reads the token in short sleeps: a stop pressed 0.1 s into a minute's
    wait ends it within a slice or two."""
    import threading
    import time

    from logic.workflows.staged import _wait

    token = CancelToken()
    timer = threading.Timer(0.1, token.request, args=("you pressed Stop",))
    started = time.monotonic()
    timer.start()
    try:
        _wait(token, 60.0)
    finally:
        timer.cancel()
    assert token.requested
    assert time.monotonic() - started < 5


def test_what_counts_as_the_same_reason():
    """Case and spacing are not progress; for a missing section, only the section
    counts; the model's quoted text does not count (#161); anything else that differs is a
    different reason."""
    from logic.workflows.staged import _failure_reason

    missing = ("Missing the '## REQUIREMENTS STATUS' section. End the response with "
               "exactly one such section, one line per requirement.")
    assert _failure_reason(missing) == _failure_reason("  " + missing.upper() + "\n")
    assert _failure_reason(missing) == _failure_reason(
        "Missing the '## REQUIREMENTS STATUS' section. Something else entirely."
    )
    assert _failure_reason(missing) != _failure_reason(
        "Missing the '## VERDICT' section. End the response with exactly one such section."
    )
    assert _failure_reason("Malformed ledger line: '- R1 a'.") == _failure_reason(
        "Malformed ledger line: '- R1 b'."
    )
    assert _failure_reason("Malformed ledger line: '- R1 a'.") != _failure_reason(missing)
    assert _failure_reason("Duplicate requirement ID: R1") == _failure_reason(
        "Duplicate requirement ID: R9")
    changed = "The requirement IDs changed: {}. Echo back exactly the IDs you were given."
    assert _failure_reason(changed.format("invented R7")) == _failure_reason(
        changed.format("dropped R1; invented R8"))
    large = "the '{}' artifact is {} characters, over the 60000 limit for one stage output."
    assert _failure_reason(large.format("plan", 61234)) == _failure_reason(
        large.format("plan", 70001))
    assert _failure_reason(large.format("plan", 61234)) != _failure_reason(
        large.format("execution_summary", 61234))
    kinds = {_failure_reason(c) for c in (
        "Duplicate requirement ID: R1", changed.format("invented R7"),
        large.format("plan", 61234), "Malformed ledger line: '- R1 a'.", missing)}
    assert len(kinds) == 5
    refused = "Requirement R1 has status '{}'; this stage may only use: Not Started."
    assert _failure_reason(refused.format("Done")) == _failure_reason(refused.format("x'; y"))
    assert _failure_reason(refused.format("Done")) != _failure_reason(
        "Requirement R2 has status 'Done'; this stage may only use: Not Started.")
    assert _failure_reason(refused.format("Done")) != _failure_reason(
        "Requirement R1 has status 'Done'; this stage may only use: Implemented, Not Started.")
    assert _failure_reason("Duplicate requirement ID:  R1") == _failure_reason(
        "duplicate requirement id: r1"
    )


# -- another way before giving up (DR-070, amended) ---------------------------


def _rewrite(content="x = 2\n"):
    return calls(tool_call("write_file", path="t.py", content=content), content="writing")


def test_a_stage_that_must_change_files_is_asked_to_rewrite_once(workspace):
    agent, events = _editing_agent(
        workspace, [_bad_edit(), _bad_edit(), _bad_edit(), _rewrite(), answer("done")]
    )
    agent.requires_changes = True
    result = agent.run("fix it")
    assert [e.data["cause"] for e in events.of_type("agent_nudged")] == ["failed_edits"]
    assert not events.of_type("agent_stalled")
    assert result.content == "done"
    assert (workspace.root / "t.py").read_text() == "x = 2\n"


def test_the_same_edit_after_that_still_ends_the_stage(workspace):
    agent, events = _editing_agent(
        workspace, [*[_bad_edit()] * 4, answer("what I did")]
    )
    agent.requires_changes = True
    agent.run("fix it")
    assert [e.data["cause"] for e in events.of_type("agent_nudged")] == [
        "failed_edits", "stalled"]
    assert len(events.of_type("agent_stalled")) == 1


@pytest.mark.parametrize("tool", ["edit", "write"])
def test_a_write_that_drops_a_method_names_it(workspace, tool):
    from logic.common.tools.editing import edit_file
    from logic.common.tools.filesystem import write_file

    before = "class A:\n    def get(self):\n        pass\n\n    def post(self):\n        pass\n"
    (workspace.root / "a.py").write_text(before)
    after = "class A:\n    def get(self):\n        return 1\n"
    if tool == "edit":
        said = edit_file("a.py", [{"old_str": before, "new_str": after}], workspace=workspace)
    else:
        said = write_file("a.py", after, workspace=workspace)
    assert "no longer defines post;" in said
    assert "no longer defines" not in write_file("a.py", after + "\nx = 1\n", workspace=workspace)
