"""The single enforcement point every tool call passes through.

Three cross-cutting rules meet here rather than being re-implemented per stage
or per Adapter:

* **DR-008** — a call naming a tool absent from *this stage's* registry is
  refused. A validation stage does not merely lack a description telling it
  about ``edit_file``; the call fails.
* **DR-012** — a call to an approval-required tool is surfaced with its actual
  arguments, blocks on a decision, and on denial returns an explanatory string
  *without ever reaching the handler*. Both halves of the exchange are emitted
  as audit events.
* **DR-011** — an oversized result is preserved in full and previewed
  head-and-tail.

Because the executor owns all three, a new Adapter inherits them by
construction: there is no path to a tool result that goes around it.
"""

from __future__ import annotations

import inspect
import time
from collections.abc import Mapping
from typing import Any

from ..inference.types import ToolCall
from ..settings import setting
from .approval import (
    ApprovalDecision,
    ApprovalGate,
    ApprovalPolicy,
    ApprovalRequest,
    DenyingApprovalGate,
    denial_result,
)
from .events import Event, EventSink, NullEventSink
from .tool import NothingStarted, Tool
from .tool_output import DEFAULT_MAX_TOOL_OUTPUT_CHARS, BoundedToolOutput
from .workspace import Workspace

__all__ = ["ToolExecutor", "ToolResult"]

#: Keyword arguments the executor injects itself. A model-supplied value for
#: one of these is dropped before dispatch, so a hallucinated (or deliberate)
#: ``workspace`` argument can never redirect a tool outside its sandbox. The
#: same goes for ``processes``, the session's background commands (DR-062).
_RESERVED_ARGUMENT_NAMES = frozenset({"workspace", "processes"})
#: Every other argument must be one the tool's schema offers. A handler's own
#: keywords that the schema does not list are configuration the stage binds
#: (``timeout``, ``max_edits_per_call``, ``max_chars``, ``wait``): a call that
#: names one is refused before it reaches the gate, as a precheck refuses
#: (#200), so a model cannot lift the caps a person configured
#: (GHSA-r238-5fvh-pr53).


class ToolResult:
    """What one tool call produced, plus how it was handled."""

    __slots__ = ("tool_name", "content", "approved", "executed", "started", "artifact")

    def __init__(
        self,
        tool_name: str,
        content: str,
        *,
        approved: bool = True,
        executed: bool = True,
        started: bool | None = None,
        artifact: str | None = None,
    ) -> None:
        self.tool_name = tool_name
        self.content = content
        self.approved = approved
        #: Whether the executor called the handler.
        self.executed = executed
        #: Whether the handler got as far as doing anything: false when it was
        #: not called, its arguments did not fit it, or it refused before
        #: starting (`NothingStarted`, #121).
        self.started = executed if started is None else started
        self.artifact = artifact


class ToolExecutor:
    """Dispatches tool calls against one agent's own cloned registry."""

    def __init__(
        self,
        tools: Mapping[str, Tool],
        *,
        workspace: Workspace,
        approval_gate: ApprovalGate | None = None,
        approval_policy: ApprovalPolicy | None = None,
        events: EventSink | None = None,
        bounded_output: BoundedToolOutput | None = None,
        max_output_chars: int = DEFAULT_MAX_TOOL_OUTPUT_CHARS,
    ) -> None:
        self._tools = dict(tools)
        self._workspace = workspace
        # Fail closed: an Adapter that supplies no gate gets denials, not
        # unreviewed shell execution (DR-012).
        self._approval_gate = approval_gate or DenyingApprovalGate()
        # DR-024: which tools are gated is a per-run value, not a global, so a
        # workspace requiring approval for edits cannot leak that stricter
        # posture into another session running in the same process.
        self._approval_policy = approval_policy or ApprovalPolicy.default()
        self._events = events or NullEventSink()
        self._output = bounded_output or BoundedToolOutput(max_chars=max_output_chars)

    # -- introspection --------------------------------------------------

    @property
    def tools(self) -> Mapping[str, Tool]:
        return self._tools

    @property
    def workspace(self) -> Workspace:
        return self._workspace

    def has(self, tool_name: str) -> bool:
        return tool_name in self._tools

    @property
    def approval_policy(self) -> ApprovalPolicy:
        return self._approval_policy

    # -- execution -------------------------------------------------------

    def execute(self, call: ToolCall) -> ToolResult:
        """Run one tool call, returning the string the model should see."""
        tool = self._tools.get(call.name)
        if tool is None:
            return ToolResult(
                call.name,
                self._unknown_tool_message(call.name),
                executed=False,
            )
        if call.parse_error:
            return ToolResult(
                call.name,
                f"Error: {call.parse_error}. Re-issue the call with valid JSON arguments.",
                executed=False,
            )

        arguments = {
            key: value
            for key, value in call.arguments.items()
            if key not in _RESERVED_ARGUMENT_NAMES
        }
        # A call its tool refuses whatever the answer is not put to the person
        # first (#200): the refusal is the result, as if the handler gave it.
        # So is a call naming an argument the schema does not offer: a cap the
        # stage binds is not the model's to set (GHSA-r238-5fvh-pr53), and the
        # handler is never entered, so nothing started (#121).
        unexpected = sorted(name for name in arguments if name not in tool.parameters)
        refusal = (
            NothingStarted(_unexpected_arguments(tool, unexpected))
            if unexpected
            else self._precheck(tool, arguments)
        )
        if refusal is None and self._approval_policy.requires(call.name):
            request = ApprovalRequest(tool_name=call.name, arguments=arguments)
            decision = self._resolve_approval(request)
            if not decision.approved:
                return ToolResult(
                    call.name,
                    denial_result(request, decision),
                    approved=False,
                    executed=False,
                )

        self._emit(
            "tool_called",
            f"{call.name}",
            tool=call.name,
            arguments=arguments,
            call_id=call.id,
        )
        started = time.monotonic()
        raw = refusal if refusal is not None else self._invoke(tool, arguments)
        # A handler that refused before doing anything says so by the type of
        # its result (#121); from here on it is plain text.
        did_start = not isinstance(raw, NothingStarted)
        raw = str(raw)
        elapsed_ms = round((time.monotonic() - started) * 1000)
        content, artifact = self._output.apply(call.name, arguments, raw)
        self._emit(
            "tool_completed",
            call.name,
            tool=call.name,
            call_id=call.id,
            result_chars=len(raw),
            truncated=artifact is not None or len(content) < len(raw),
            artifact=artifact,
            # DR-037: what the model was handed back, bounded, so an adapter
            # can show a step's result without re-reading anything.
            preview=_preview(content),
            failed=content.lstrip().startswith("Error"),
            elapsed_ms=elapsed_ms,
        )
        return ToolResult(
            call.name,
            content,
            started=did_start,
            artifact=artifact,
        )

    # -- internals --------------------------------------------------------

    def _resolve_approval(self, request: ApprovalRequest) -> ApprovalDecision:
        """Ask, record both halves, and return the decision (DR-012 step 4)."""
        self._emit(
            "approval_requested",
            f"{request.tool_name}: {request.summary}",
            **request.to_dict(),
        )
        try:
            decision = self._approval_gate.request(request)
        except Exception as exc:  # noqa: BLE001 - a broken gate must deny, not crash
            decision = ApprovalDecision.deny(f"approval gate failed: {exc}")
        self._emit(
            "approval_resolved",
            f"{request.tool_name}: {'approved' if decision.approved else 'denied'}",
            tool=request.tool_name,
            summary=request.summary,
            approved=decision.approved,
            reason=decision.reason,
        )
        return decision

    def _precheck(self, tool: Tool, arguments: dict[str, Any]) -> str | None:
        """The tool's refusal before the gate, as `NothingStarted`, or ``None``.

        A precheck that fails, or whose arguments do not fit, refuses nothing:
        the call goes on to the gate and the handler as before, and the
        handler's own checks still apply.
        """
        if tool.precheck is None:
            return None
        try:
            refusal = tool.precheck(workspace=self._workspace, **arguments)
        except Exception:  # noqa: BLE001 - a broken precheck must not skip the gate
            return None
        if refusal is None:
            return None
        return refusal if isinstance(refusal, NothingStarted) else NothingStarted(refusal)

    def _invoke(self, tool: Tool, arguments: dict[str, Any]) -> str:
        try:
            return tool(workspace=self._workspace, **arguments)
        except TypeError as exc:
            # Wrong or missing arguments: tell the model, do not fail the stage.
            message = f"Error: invalid arguments for tool '{tool.name}': {exc}"
            if not _binds(tool, self._workspace, arguments):
                # Refused at the call itself: the handler started nothing (#121).
                return NothingStarted(message)
            return message
        except Exception as exc:  # noqa: BLE001 - a tool fault is model-visible data
            return f"Error: tool '{tool.name}' failed: {exc}"

    def _unknown_tool_message(self, name: str) -> str:
        available = ", ".join(sorted(self._tools)) or "none"
        return (
            f"Error: '{name}' is not available at this stage. "
            f"Available tools: {available}."
        )

    def _emit(self, event_type: str, message: str = "", **data: Any) -> None:
        self._events.emit(Event(type=event_type, message=message, data=data))


#: Characters of a tool's result carried in ``tool_completed`` (DR-037). Enough
#: to see what came back; the full result went to the model, and an oversized
#: one is on disk as its artifact (DR-011).
TOOL_PREVIEW_CHARS = 1_200


def _unexpected_arguments(tool: Tool, names: list[str]) -> str:
    """The refusal of a call that names arguments *tool*'s schema does not offer."""
    offered = ", ".join(tool.parameters) or "none"
    listed = ", ".join(f"'{name}'" for name in names)
    return (
        f"Error: invalid arguments for tool '{tool.name}': it takes no argument {listed}. "
        f"Its arguments are: {offered}. Nothing was run; call it again without {listed}."
    )


def _binds(tool: Tool, workspace: Workspace, arguments: dict[str, Any]) -> bool:
    """Whether *arguments* fit *tool*, so a `TypeError` came from inside its handler.

    Checked against the tool's schema as well as the handler's signature: a
    wrapper the stage put around the handler (`_track_commands`, the read-only
    stages' shell) takes ``**kwargs`` and so binds anything. A handler whose
    signature cannot be read is judged by the schema alone.
    """
    if any(name not in tool.parameters for name in arguments) or any(
        name not in arguments for name in tool.required
    ):
        return False
    try:
        signature = inspect.signature(tool.fn)
    except (TypeError, ValueError):
        return True
    try:
        signature.bind(workspace=workspace, **arguments)
    except TypeError:
        return False
    return True


def _preview(content: str) -> str:
    tool_preview_chars = setting("events.tool_preview_chars", TOOL_PREVIEW_CHARS)
    if len(content) <= tool_preview_chars:
        return content
    return content[:tool_preview_chars].rstrip() + "\n…"
