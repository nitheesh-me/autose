"""Stage definitions and their least-privilege tool registries (DR-008).

Each stage declares the tools it is entitled to *by name*. That is what makes
the permission auditable: the validation stage's registry has no ``write_file``
or ``edit_file`` in it, so the model is never told those exist. It is not
instructed to refrain — it structurally cannot.

A stage that needs more than a name list — write access confined to part of
the workspace, say — supplies a ``guard`` that wraps handlers on its own cloned
registry, because DR-008 is explicit that a prompt-level restriction is
guidance rather than enforcement.
"""

from __future__ import annotations

import os
import stat
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from functools import partial
from pathlib import Path

from ..common.agent import BaseAgent
from ..common.processes import ProcessManager
from ..common.tool import NothingStarted, ToolHandler
from ..common.tools import BACKGROUND_TOOL_NAMES, READ_ONLY_TOOL_NAMES, catalog_subset
from ..common.tools.background import process_output as _process_output
from ..common.tools.background import stop_process as _stop_process
from ..common.tools.editing import MAX_EDITS_PER_CALL
from ..common.tools.editing import edit_file as _edit
from ..common.tools.filesystem import write_file as _write
from ..common.tools.shell import COMMAND_TIMEOUT_SECONDS, changes_files, read_only_refusal
from ..common.tools.shell import run_command as _run_command
from ..common.workspace import Workspace
from ..errors import WorkspaceEscapeError
from ..prompt_overrides import format_prompt
from ..requirements import (
    EXECUTE_STATUSES,
    PLAN_STATUSES,
    VALIDATE_STATUSES,
)
from ..settings import setting
from .prompts import (
    DESIGN_PROMPT,
    EXECUTE_PROMPT,
    PLAN_PROMPT,
    SHARED_PROMPT,
    VALIDATE_PROMPT,
)

__all__ = [
    "DESIGN",
    "PLAN",
    "EXECUTE",
    "VALIDATE",
    "StageSpec",
    "STAGES",
    "StageAgent",
    "validate_scratch_guard",
    "VALIDATE_SCRATCH_DIRECTORY",
    "scratch_is_link",
]

DESIGN = "design"
PLAN = "plan"
EXECUTE = "execute"

#: Whether the execute stage must change at least one file before it may
#: finish (see BaseAgent.requires_changes). Tests whose scripted execute stage
#: legitimately writes nothing switch it off.
EXECUTE_REQUIRES_CHANGES = True

VALIDATE = "validate"

#: Sent to a validator that stalled, with its tools removed. It may only
#: report what it actually confirmed.
_FORCED_VERDICT_NOTICE = (
    "Stop re-reading and write your verdict now, from what you have already "
    "confirmed. Mark a requirement Verified only if a check you ran in this "
    "stage (a test or a command) confirmed it; every other requirement is "
    "Unverified, and any Unverified requirement fails the round. Follow the "
    "required format exactly."
)

#: Sent to an execute stage that stalled, with its tools removed: it reported
#: every requirement implemented in a file its last edits had never reached.
_FORCED_REPORT_NOTICE = (
    "You can make no more changes. Write your final response now, in the "
    "required format, about what the files hold at this moment: not what you "
    "planned, and not an edit that was refused. Mark a requirement Implemented "
    "only if a write that succeeded put all of it there and you ran it; mark "
    "every other one In Progress or Blocked, with what is missing."
)


@dataclass(frozen=True)
class StageSpec:
    """What one stage is: its prompt, its tools, and its ledger vocabulary."""

    name: str
    title: str
    system_prompt: str
    tool_names: tuple[str, ...]
    #: Ledger statuses this stage may emit. Empty when it owns no ledger.
    allowed_statuses: frozenset[str] = frozenset()
    #: Wraps handlers on this stage's cloned registry to narrow permissions.
    #: Takes the workspace plus the configured edit cap (DR-021), so a guard
    #: that wraps `edit_file` applies the same cap as every other stage.
    guard: Callable[..., Mapping[str, ToolHandler]] | None = None
    #: The artifact slot in ``RequestMemory`` this stage writes.
    artifact: str = ""
    label: str = ""
    #: The stage decides and does not change files, so ``run_command``
    #: refuses commands that plainly write (DR-008, DR-085).
    reads_only: bool = False

    @property
    def owns_ledger(self) -> bool:
        return bool(self.allowed_statuses)

    @property
    def can_write(self) -> bool:
        return bool({"write_file", "edit_file"} & set(self.tool_names))


def _shell() -> tuple[str, ...]:
    """``run_command`` and, with it, the tools for what it starts in the
    background (DR-062): a stage that can start a server can read it and
    stop it."""
    return ("run_command", *BACKGROUND_TOOL_NAMES)


def _read_only() -> tuple[str, ...]:
    """Every tool that only observes the workspace, from the one catalog list.

    Read from the catalog rather than restated here, so a read-only tool added
    there (DR-025's git handlers, for instance) reaches every stage that is
    entitled to observe, instead of reaching whichever stage lists it.
    """
    return READ_ONLY_TOOL_NAMES


#: The one place the validate stage may write: throwaway check scripts. Removed
#: when the stage ends, so nothing in it reaches the result.
VALIDATE_SCRATCH_DIRECTORY = ".autose-scratch"



def scratch_is_link(workspace: Workspace) -> bool:
    """Whether the workspace's `.autose-scratch` is a link (or a junction).

    A link there is not the validate stage's scratch directory: a repository
    can commit one, and a command run during Execute can make one
    (`ln -s src .autose-scratch`). Writing check scripts through it would put
    them in the target, and removing it as scratch would delete the target,
    files the change journal never saw (GHSA-5944-p5v6-v4x2). So the scratch
    directory is used only when it is a real directory or not there yet.
    """
    entry = workspace.root / VALIDATE_SCRATCH_DIRECTORY
    is_junction = getattr(entry, "is_junction", None)
    return entry.is_symlink() or bool(is_junction and is_junction())


#: A rewrite that repeats at least this many characters of the script it
#: replaces, from its start, is reported as an append sent the expensive way.
_RESENT_SCRIPT_CHARS = 1500

_RESENT_SCRIPT_NOTICE = (
    "\n\nNote: this rewrite repeated the first {chars} characters already in "
    "{path}. Every character of a rewrite is generated again — one validation "
    "pass spent four minutes per round re-sending a growing script. To add "
    "checks, write them to a new script (e.g. check_more.py), or pass "
    "append=true with only the new lines."
)


def validate_scratch_guard(
    workspace: Workspace, *, max_edits_per_call: int = MAX_EDITS_PER_CALL
) -> Mapping[str, ToolHandler]:
    """Let the validate stage write check scripts, and nothing else.

    `run_command` refuses any command text containing an absolute path, which
    also refuses ordinary test data — a cookie's `Path=/`, a URL path, a JSON
    value. Validators then could not run a single independent check and fell
    back on the implementation's own tests. A script written to a file and run
    by name keeps that text out of the command. DR-008 still holds: the
    validator cannot touch the code it is judging.
    """
    # Not `workspace.resolve`: that follows a link, and the entry is checked
    # to be no link before every write instead.
    root = workspace.root / VALIDATE_SCRATCH_DIRECTORY

    def guarded_write(
        path: str, content: str, *, workspace: Workspace, **kwargs
    ) -> str:
        try:
            resolved = workspace.resolve(path)
        except (WorkspaceEscapeError, OSError, ValueError):
            resolved = None
        if scratch_is_link(workspace):
            return (
                f"Error: {VALIDATE_SCRATCH_DIRECTORY} is a link, not a directory, "
                "so the validate stage writes nothing through it. Report what "
                "you would have checked instead."
            )
        if resolved is None or root not in resolved.parents:
            return (
                "Error: the validate stage may only write check scripts inside "
                f"{VALIDATE_SCRATCH_DIRECTORY}/, e.g. "
                f"{VALIDATE_SCRATCH_DIRECTORY}/check_x.py. '{path}' is outside "
                "it. Report what is wrong instead of fixing it."
            )
        if _shares_its_file(resolved):
            return (
                f"Error: '{path}' is a hard link to another file, so writing it "
                "would change that file too. Write the check under a new name."
            )
        root.mkdir(parents=True, exist_ok=True)
        append = bool(kwargs.get("append"))
        try:
            before = "" if append else resolved.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            before = ""
        result = _write(path, content, append, workspace=workspace)
        repeated = len(_common_prefix(before, content))
        if repeated >= setting(
            "workflow.resent_script_chars", _RESENT_SCRIPT_CHARS
        ) and not result.startswith("Error"):
            result += _RESENT_SCRIPT_NOTICE.format(chars=repeated, path=path)
        return result

    return {"write_file": guarded_write}


def _shares_its_file(path: Path) -> bool:
    """Whether *path* is a file with another name elsewhere (a hard link).

    `resolve` sees symbolic links but not hard links, and `write_file`
    rewrites a file in place, so a hard link made in the scratch directory
    during Execute would let Validate change the file it shares, such as a
    source file under review (GHSA-5944-p5v6-v4x2).
    """
    try:
        info = os.lstat(path)
    except OSError:
        return False
    return stat.S_ISREG(info.st_mode) and info.st_nlink > 1


#: Why a read-only stage runs no command where the shell is not POSIX sh.
NOT_POSIX = (
    "cannot run commands on Windows: cmd.exe quotes differently, "
    "so the reading check only runs on POSIX shells"
)


def _posix_shell() -> bool:
    """Whether `run_command`'s shell is POSIX sh (it is cmd.exe on Windows)."""
    return os.name != "nt"


#: What a read-only stage is told it may run (`read_only_refusal`).
READ_ONLY_HINT = (
    "It may run ls, cat, head, tail, wc, grep, find, pwd, tree, file, stat, "
    "git log/show/ls-files/grep and python --version, joined with |, ||, && or ;, "
    "with no redirection, wildcard or $. For git status and git diff, use the git_status and git_diff tools."
)


def _reading_shell(run: ToolHandler, stage: str) -> ToolHandler:
    """*run* for a stage that reads only: only read-only commands run.

    Plan once rewrote agent.py with `cat > agent.py << EOF` and `sed -i`
    before Execute started, and then stalled on its own edits (DR-085). A
    list of commands that write could only catch the writes someone thought
    of (`python3 tool.py`, `make` and `npm install` were not on it), so the
    stage runs only what `read_only_refusal` allows (DR-008, #59).
    """

    # Design was told to "produce a design note" and kept writing it to
    # DESIGN.md; told to put it "in the plan" it tried six more times.
    where = (
        "Your design note is your reply: write it there and the next stage gets it."
        if stage == "Design"
        else "Read and decide here; put the change in the plan and the next stage will make it."
    )

    # No default for `command`: a call without one then fails to bind, and the
    # executor knows nothing started (#121).
    def guarded(command: str, *args, **kwargs) -> str:
        # Text only: anything else is for `run_command` to refuse (#121).
        if isinstance(command, str):
            if not _posix_shell():
                return NothingStarted(f"Refused: {stage} {NOT_POSIX}. {where}")
            found = changes_files(command)
            if found:
                return NothingStarted(f"Refused: {stage} does not change files ({found}). {where}")
            why = read_only_refusal(command)
            if why:
                return NothingStarted(
                    f"Refused: {stage} runs only commands that read ({why}). {READ_ONLY_HINT} {where}"
                )
        return run(command, *args, **kwargs)

    return guarded


def _common_prefix(first: str, second: str) -> str:
    """The longest shared start of two strings."""
    limit = min(len(first), len(second))
    index = 0
    while index < limit and first[index] == second[index]:
        index += 1
    return first[:index]


STAGES: Mapping[str, StageSpec] = {
    DESIGN: StageSpec(
        name=DESIGN,
        title="Design",
        label="Deciding the approach",
        system_prompt=DESIGN_PROMPT,
        # Read-only, like Plan: in the free edition it decides, and writes no
        # record. It may run a command to inspect the repository it is
        # deciding about.
        tool_names=_read_only() + _shell(),
        reads_only=True,
        artifact="design_doc",
    ),
    PLAN: StageSpec(
        name=PLAN,
        title="Plan",
        label="Building the plan",
        system_prompt=PLAN_PROMPT,
        # Read-only, per DR-008. A planning stage that could edit would.
        tool_names=_read_only() + _shell(),
        reads_only=True,
        allowed_statuses=PLAN_STATUSES,
        artifact="plan",
    ),
    EXECUTE: StageSpec(
        name=EXECUTE,
        title="Execute",
        label="Implementing",
        system_prompt=EXECUTE_PROMPT,
        tool_names=_read_only() + _shell() + ("write_file", "edit_file"),
        allowed_statuses=EXECUTE_STATUSES,
        artifact="execution_summary",
    ),
    VALIDATE: StageSpec(
        name=VALIDATE,
        title="Validate",
        label="Checking the result",
        # No edit tool, and `write_file` only inside `.autose-scratch/`
        # (DR-008, as amended): this stage reports gaps and routes them back;
        # it never papers over its own findings.
        system_prompt=VALIDATE_PROMPT,
        # `write_file` is confined to throwaway scripts (see
        # validate_scratch_guard), so it cannot change the work under review.
        tool_names=_read_only() + _shell() + ("write_file",),
        guard=validate_scratch_guard,
        allowed_statuses=VALIDATE_STATUSES,
        artifact="validation_report",
    ),
}


class StageAgent(BaseAgent):
    """One stage's agent: a ``BaseAgent`` configured entirely by its spec."""

    #: A stopped stage's text is dropped: `StagedWorkflow` raises
    #: `RunCancelled` and keeps only the finished stages' artifacts.
    keeps_a_stopped_reply = False

    def __init__(
        self,
        spec: StageSpec,
        *,
        workspace: Workspace,
        command_timeout: float = COMMAND_TIMEOUT_SECONDS,
        max_edits_per_call: int = MAX_EDITS_PER_CALL,
        system_prompt_template: str | None = None,
        processes: ProcessManager | None = None,
        **kwargs,
    ) -> None:
        self.spec = spec
        # DR-021: a repo's configured timeout/edit cap applies to every stage
        # that has these tools, and to a guarded edit_file (below) the same
        # way, not just the unrestricted registry.
        self._system_prompt_template = system_prompt_template or spec.system_prompt
        overrides = dict(kwargs.pop("tool_overrides", None) or {})
        overrides.setdefault(
            "run_command",
            partial(_run_command, timeout=command_timeout, processes=processes),
        )
        # DR-062: the session's background commands, and only those.
        overrides.setdefault(
            "process_output", partial(_process_output, processes=processes)
        )
        overrides.setdefault("stop_process", partial(_stop_process, processes=processes))
        overrides.setdefault(
            "edit_file", partial(_edit, max_edits_per_call=max_edits_per_call)
        )
        if spec.reads_only:
            overrides["run_command"] = _reading_shell(overrides["run_command"], spec.title)
        if spec.guard is not None:
            overrides.update(
                spec.guard(workspace, max_edits_per_call=max_edits_per_call)
            )
        super().__init__(
            tools=catalog_subset(*spec.tool_names),
            workspace=workspace,
            tool_overrides=overrides,
            name=spec.name,
            **kwargs,
        )
        # The execute stage exists to change files; finishing without a single
        # change is not a result (see BaseAgent.requires_changes).
        self.requires_changes = spec.name == EXECUTE and EXECUTE_REQUIRES_CHANGES
        if spec.name == VALIDATE:
            # A stalled validator answering with its tools removed used to
            # approve work it had not checked, ending runs an hour early.
            self.forced_answer_notice = _FORCED_VERDICT_NOTICE
        elif spec.name == EXECUTE:
            self.forced_answer_notice = _FORCED_REPORT_NOTICE

    def system_prompt(self) -> str:
        return self._split_prompt()[0]

    def stage_rules(self) -> str:
        return self._split_prompt()[1]

    def _split_prompt(self) -> tuple[str, str]:
        """The shared opening, and this stage's own rules (DR-067).

        Every stage's system message is the same text, so the tool list that
        follows it is the same too, and a local runtime reading the next stage
        can reuse what it read for the last one instead of starting over. A
        configured prompt that does not begin with the shared opening (DR-021)
        is sent whole as the system message, as before.
        """
        full = format_prompt(self._system_prompt_template, workspace=self.workspace.root)
        shared = format_prompt(SHARED_PROMPT, workspace=self.workspace.root)
        if not full.startswith(shared):
            return full, ""
        return shared, full[len(shared) :].strip()
