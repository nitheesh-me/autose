"""The ``Tool`` definition and per-agent registry cloning (DR-008).

Module-level tool definitions elsewhere in this package are *immutable
catalog entries*. An agent never holds a reference to the catalog: its
constructor calls :func:`clone_tools` to take its own copy, optionally
swapping in instrumented handlers. Because the clone is discarded with the
agent, a runner that wraps a handler to capture diffs needs no restoration
step, and two concurrent runs cannot corrupt each other's tool state.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from copy import deepcopy
from dataclasses import dataclass, field, replace
from typing import Any

__all__ = [
    "NothingStarted",
    "Tool",
    "ToolHandler",
    "ToolPrecheck",
    "clone_tools",
    "tools_schema",
]

#: A tool handler receives the model-supplied arguments as keyword arguments,
#: plus a ``workspace`` keyword injected by the executor, and returns the text
#: the model will see as the tool result.
ToolHandler = Callable[..., str]

#: A refusal a tool can give before anything else, the approval gate included
#: (#200). Called like the handler (the call's arguments and ``workspace``), it
#: returns the result to hand back instead of running the call, or ``None`` to
#: go on. It must change nothing: it runs before the person is asked.
ToolPrecheck = Callable[..., "str | None"]


class NothingStarted(str):
    """A tool result from a handler that refused before starting anything.

    It reads as the plain text it holds, so the model and every caller see no
    difference. The executor reads its type, and the agent loop then knows no
    command ran (DR-070, #121). `run_command` returns one when its own checks
    refuse a command (a `command` or `cwd` that is not text, a NUL byte in
    `command`, a `cwd` or a path outside the workspace, a missing `cwd`, a
    background command with no process manager), when an `OSError`,
    `ValueError` or `RuntimeError` is raised by those checks before a process
    starts (a `cwd` too long, holding a NUL byte, or in a symlink loop), and
    when the shell never started (an `OSError` from the fork or exec, or a
    `UnicodeEncodeError` for a command that does not encode). So do `start_in_background` when the manager cannot start the
    command, the read-only stages' refusal of a command that writes, spark's
    refusal of an edit to a second file (`OneFileEdits`, #36), and the executor
    for arguments that do not fit the handler.
    """

    __slots__ = ()


@dataclass
class Tool:
    """One model-callable function: its schema and its Python implementation."""

    name: str
    description: str
    #: JSON Schema ``properties`` mapping: parameter name -> schema object.
    parameters: dict[str, dict]
    #: Names of the required parameters.
    required: list[str]
    fn: ToolHandler = field(repr=False)
    #: The handler's own refusal, checked before the approval gate (#200).
    #: Taken from a replacement handler's ``precheck`` attribute when it has
    #: one, and kept when a later wrapper (``instrument``) replaces the handler.
    precheck: ToolPrecheck | None = field(default=None, repr=False, compare=False)

    def __call__(self, **kwargs: Any) -> str:
        return self.fn(**kwargs)

    def clone(self, fn: ToolHandler | None = None) -> Tool:
        """Return an independent copy, optionally with a replacement handler.

        The schema containers are copied so an agent cannot mutate the catalog
        entry it was cloned from; the handler itself is shared by reference
        unless *fn* overrides it (DR-008 explicitly rejects deep-copying
        everything reachable from a tool).

        A replacement handler with a ``precheck`` attribute brings it along
        (spark's `OneFileEdits`, #200); otherwise the tool keeps its own.
        """
        return replace(
            self,
            parameters=deepcopy(self.parameters),
            required=list(self.required),
            fn=fn if fn is not None else self.fn,
            # Only a handler whose class defines one: an object that answers
            # every attribute (a test double) must not gain a refusal.
            precheck=(
                getattr(fn, "precheck")  # noqa: B009 - a handler is typed as a bare callable
                if fn is not None and callable(getattr(type(fn), "precheck", None))
                else self.precheck
            ),
        )

    def to_openai_schema(self) -> dict:
        """Return this tool in the OpenAI-compatible function-calling shape (DR-006)."""
        return {
            "type": "function",
            "function": {
                "name": self.name,
                "description": self.description,
                "parameters": {
                    "type": "object",
                    "properties": deepcopy(self.parameters),
                    "required": list(self.required),
                },
            },
        }


def clone_tools(
    tools: Mapping[str, Tool],
    overrides: Mapping[str, ToolHandler] | None = None,
) -> dict[str, Tool]:
    """Return an agent-owned registry cloned from immutable catalog definitions.

    *overrides* maps a tool name to a replacement handler; a name that is not
    present in *tools* is ignored, so instrumenting an optional tool never
    smuggles it into a stage whose registry deliberately excludes it.
    """
    handlers = overrides or {}
    return {
        name: tool.clone(fn=handlers.get(name)) for name, tool in tools.items()
    }


def tools_schema(tools: Iterable[Tool] | Mapping[str, Tool]) -> list[dict]:
    """Render a registry into the ``tools`` array of a chat-completions request."""
    values = tools.values() if isinstance(tools, Mapping) else tools
    return [tool.to_openai_schema() for tool in values]
