"""The shared enforcement point: dispatch, permissions, and error containment."""

from __future__ import annotations

from logic.common.events import RecordingEventSink
from logic.common.execution import ToolExecutor
from logic.common.tool import Tool, clone_tools
from logic.common.tool_output import BoundedToolOutput, NullToolOutputStore
from logic.common.tools import catalog_subset
from logic.common.tools.shell import run_command
from logic.inference.types import ToolCall
from tests.support.fakes import RecordingApprovalGate, tool_call


def _executor(workspace, names=("read_file",), **kwargs) -> ToolExecutor:
    return ToolExecutor(
        clone_tools(catalog_subset(*names)), workspace=workspace, **kwargs
    )


def test_a_tool_absent_from_this_stage_is_refused_by_name(workspace):
    result = _executor(workspace).execute(tool_call("edit_file", path="m.py", edits=[]))
    assert not result.executed
    assert "not available at this stage" in result.content
    assert "read_file" in result.content


def test_a_validation_style_registry_cannot_reach_a_write_tool(workspace):
    executor = _executor(workspace, names=("read_file", "search_files"))
    target = workspace.root / "m.py"
    result = executor.execute(tool_call("write_file", path="m.py", content="x"))
    assert not result.executed
    assert not target.exists()


def test_unparsable_arguments_are_reported_to_the_model(workspace):
    call = ToolCall.from_payload(
        {"id": "c1", "function": {"name": "read_file", "arguments": "{not json"}}
    )
    result = _executor(workspace).execute(call)
    assert not result.executed
    assert "could not parse tool arguments" in result.content


def test_arguments_sent_as_an_object_instead_of_a_string_are_accepted(workspace):
    (workspace.root / "m.txt").write_text("body", encoding="utf-8")
    call = ToolCall.from_payload(
        {"id": "c1", "function": {"name": "read_file", "arguments": {"path": "m.txt"}}}
    )
    assert "body" in _executor(workspace).execute(call).content


def test_wrong_arguments_return_an_error_rather_than_raising(workspace):
    result = _executor(workspace).execute(tool_call("read_file", nonexistent="x"))
    assert "invalid arguments" in result.content


def test_a_raising_handler_is_contained_as_a_tool_result(workspace):
    def explode(**kwargs):
        raise RuntimeError("handler bug")

    exploding = Tool(
        name="read_file", description="d", parameters={}, required=[], fn=explode
    )
    executor = ToolExecutor({"read_file": exploding}, workspace=workspace)
    result = executor.execute(tool_call("read_file"))
    assert "handler bug" in result.content


def test_the_workspace_is_injected_not_taken_from_the_model(workspace):
    seen: dict = {}

    def capture(*, workspace, **kwargs):
        seen["root"] = workspace.root
        return "ok"

    executor = ToolExecutor(
        {"probe": Tool("probe", "d", {}, [], capture)}, workspace=workspace
    )
    executor.execute(tool_call("probe", workspace="/etc"))
    assert seen["root"] == workspace.root


def test_call_and_completion_are_emitted_as_events(workspace):
    (workspace.root / "m.txt").write_text("x", encoding="utf-8")
    events = RecordingEventSink()
    _executor(workspace, events=events).execute(tool_call("read_file", path="m.txt"))
    assert events.of_type("tool_called")[0].data["tool"] == "read_file"
    assert events.of_type("tool_completed")[0].data["truncated"] is False


def test_oversized_results_are_bounded_and_flagged(workspace):
    big = Tool("probe", "d", {}, [], lambda **kwargs: "y" * 20_000)
    events = RecordingEventSink()
    executor = ToolExecutor(
        {"probe": big},
        workspace=workspace,
        events=events,
        bounded_output=BoundedToolOutput(NullToolOutputStore(), max_chars=500),
    )
    result = executor.execute(tool_call("probe"))
    assert len(result.content) < 20_000
    assert events.of_type("tool_completed")[0].data["truncated"] is True


def test_approval_is_requested_before_the_tool_is_dispatched(workspace):
    events = RecordingEventSink()
    _executor(
        workspace,
        names=("run_command",),
        approval_gate=RecordingApprovalGate(True),
        events=events,
    ).execute(tool_call("run_command", command="echo x"))
    types = [event.type for event in events.events]
    assert types.index("approval_requested") < types.index("tool_called")


def test_a_handler_that_started_nothing_is_marked_so(workspace):
    """`run_command` refusing a missing `cwd` started nothing (#121); a command that
    ran and failed did start. Both read as plain text to the model."""
    executor = _executor(workspace, names=("run_command",),
                         approval_gate=RecordingApprovalGate(default=True))

    refused = executor.execute(tool_call("run_command", command="echo hi", cwd="nope"))
    failed = executor.execute(tool_call("run_command", command="exit 3"))

    assert refused.content == "Error: working directory not found: nope"
    assert type(refused.content) is str
    assert (refused.executed, refused.started) == (True, False)
    assert (failed.executed, failed.started) == (True, True)


def test_a_call_that_was_not_executed_did_not_start(workspace):
    executor = _executor(workspace, names=("run_command",),
                         approval_gate=RecordingApprovalGate(default=False))

    denied = executor.execute(tool_call("run_command", command="echo hi"))

    assert (denied.executed, denied.started) == (False, False)


def test_arguments_that_do_not_fit_the_handler_started_nothing(workspace):
    """A misnamed argument never reaches the handler (#121); a `TypeError` raised
    inside the handler comes from a call that did start."""

    def breaks_inside(*, workspace) -> str:
        raise TypeError("inside")

    executor = ToolExecutor(
        {"breaks": Tool("breaks", "d", {}, [], breaks_inside)}, workspace=workspace
    )
    misnamed = _executor(workspace, names=("run_command",),
                         approval_gate=RecordingApprovalGate(default=True))

    unfit = misnamed.execute(tool_call("run_command", cmd="echo hi"))
    inside = executor.execute(tool_call("breaks"))

    assert unfit.content.startswith("Error: invalid arguments for tool 'run_command'")
    assert (unfit.executed, unfit.started) == (True, False)
    assert inside.content == "Error: invalid arguments for tool 'breaks': inside"
    assert (inside.executed, inside.started) == (True, True)


def test_arguments_outside_the_schema_started_nothing_behind_a_wrapper(workspace):
    """A stage's wrapper takes any keyword, so the signature alone cannot tell; the
    tool's schema can (#121)."""

    def wrapper(command: str = "", *args, **kwargs) -> str:
        return run_command(command, *args, **kwargs)

    (shell,) = clone_tools(catalog_subset("run_command")).values()
    shell.fn = wrapper
    executor = ToolExecutor({"run_command": shell}, workspace=workspace,
                            approval_gate=RecordingApprovalGate(default=True))

    unfit = executor.execute(tool_call("run_command", cmd="echo hi"))
    fits = executor.execute(tool_call("run_command", command="echo hi"))

    assert unfit.content.startswith("Error: invalid arguments for tool 'run_command'")
    assert (unfit.executed, unfit.started) == (True, False)
    assert (fits.executed, fits.started) == (True, True)



class _Guarded:
    """A handler with a precheck, as spark's `OneFileEdits` has (#200)."""

    def __init__(self, refuse):
        self.refuse = refuse
        self.calls = 0

    def precheck(self, path="", edits=None, *, workspace, **kwargs):
        if self.refuse == "raise":
            raise RuntimeError("precheck bug")
        return "Error: not this one" if self.refuse else None

    def __call__(self, path="", edits=None, *, workspace, **kwargs):
        self.calls += 1
        return f"Edited {path}"


def _gated(workspace, handler, gate, events):
    from logic.common.approval import ApprovalPolicy

    tools = clone_tools(catalog_subset("edit_file"), {"edit_file": handler})
    return ToolExecutor(tools, workspace=workspace, approval_gate=gate,
                        approval_policy=ApprovalPolicy.including_edits(), events=events)


def test_a_precheck_refusal_comes_before_the_gate(workspace):
    """#200 (DR-003.c10): a call the tool refuses anyway is not put to the person."""
    gate, events, handler = RecordingApprovalGate(default=True), RecordingEventSink(), _Guarded(True)
    result = _gated(workspace, handler, gate, events).execute(
        tool_call("edit_file", path="b.py", edits=[]))
    assert gate.requests == [] and handler.calls == 0
    assert result.content == "Error: not this one"
    assert result.executed and not result.started  # as a handler's own refusal (#121)
    assert [e.type for e in events.events] == ["tool_called", "tool_completed"]


def test_a_precheck_that_lets_the_call_through_or_fails_leaves_the_gate_as_it_was(workspace):
    for refuse in (False, "raise"):
        gate, events, handler = RecordingApprovalGate(default=True), RecordingEventSink(), _Guarded(refuse)
        result = _gated(workspace, handler, gate, events).execute(
            tool_call("edit_file", path="a.py", edits=[]))
        assert len(gate.requests) == 1 and handler.calls == 1
        assert result.content == "Edited a.py"


def test_a_wrapper_keeps_the_precheck_and_a_test_double_gains_none():
    """`instrument` replaces `fn` only; an object answering every attribute brings no precheck."""
    from unittest.mock import MagicMock

    handler = _Guarded(True)
    tool = clone_tools(catalog_subset("edit_file"), {"edit_file": handler})["edit_file"]
    assert tool.precheck is not None
    assert tool.clone(fn=lambda **kwargs: "wrapped").precheck is not None
    double = clone_tools(catalog_subset("edit_file"), {"edit_file": MagicMock()})["edit_file"]
    assert double.precheck is None
