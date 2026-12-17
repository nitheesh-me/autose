"""The workspace change journal: what a run wrote, and how to put it back (DR-024).

DR-012 gates the tools that reach *outside* the workspace. The tools that
rewrite the workspace itself were the gap: `write_file` and `edit_file` landed
their changes with no record of what the file said a moment earlier, so
"AutoSE changed three files" was the most a user could be told, and undoing a
turn meant reaching for git — which only helps if the work was committed
first.

A :class:`ChangeJournal` closes that. It wraps a mutating handler on an
agent's own cloned registry (DR-008's instrumentation seam), snapshots the
file either side of the call, and keeps the pair. From those pairs it can
render a unified diff of everything a turn did, and restore the workspace to
what it was before. The wrappers are `write_file` and `edit_file` only. An
approved ``run_command`` can change other files; those are not journalled,
and the summary, ``/diff``, and the dashboard say so (DR-024).

Three properties are load-bearing:

* **Per file, first-before and last-after.** Five edits to one file coalesce
  into one change whose *before* is what the file said when the turn started.
  Reverting therefore restores the original, not the fourth intermediate
  state, and the diff shows the net effect rather than a replay.
* **Revert verifies before it writes.** A file whose current content is no
  longer what the journal last wrote has been touched by someone else — the
  user, a formatter, a build. Restoring over that would destroy work AutoSE
  never made, so it is skipped and reported instead. The same holds for a
  file touched *between* two of the run's own writes: the second write finds
  it no longer saying what the journal last recorded, and the change is
  marked so undo skips it rather than restoring the original over that edit.
* **Bounded, and honest when it hits a bound.** A file too large to snapshot,
  or one past the number of files a turn keeps, is recorded as changed but
  explicitly *not* restorable, rather than being silently held in memory or
  silently forgotten. It keeps the size and SHA-256 of each side instead of
  the content, so it still knows whether the file existed (its kind) and
  whether a later write put it back where it started (#101, #50).
"""

from __future__ import annotations

import difflib
import hashlib
from collections.abc import Callable, Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any

from ..errors import WorkspaceEscapeError
from ..settings import DEFAULT, Default, setting
from .tool import ToolHandler
from .workspace import Workspace

__all__ = [
    "FileChange",
    "ChangeJournal",
    "RevertReport",
    "DEFAULT_MAX_SNAPSHOT_BYTES",
    "DEFAULT_MAX_TRACKED_FILES",
    "track_changes",
    "CHANGED_SINCE",
    "CHANGED_DURING_RUN",
    "NO_LONGER_INSIDE",
    "NO_LONGER_READABLE",
    "never_restorable",
    "ABSENT",
    "fingerprint",
    "file_fingerprint",
]

#: Largest file either side of a change that is held in memory for undo. A
#: generated bundle or a checked-in binary blows past this; source does not.
DEFAULT_MAX_SNAPSHOT_BYTES = 2 * 1024 * 1024

#: How many files one journal tracks for undo (a file too large to snapshot
#: still takes a place). A run touching more than this has gone wrong in a
#: way undo cannot help with; each file past it is still recorded, with no
#: content, as not restorable (DR-024).
DEFAULT_MAX_TRACKED_FILES = 500

#: Prefix every tool handler uses to report a refusal or failure. A result
#: starting with it means the handler did not change anything, which is how a
#: refused write is told apart from an applied one.
_ERROR_PREFIX = "Error:"

#: Why a revert left a file alone: it no longer says what the journal wrote.
#: Named so a caller that knows *what* changed it since — a later run, in
#: DR-061's one-file undo — can say so instead of this general reason.
CHANGED_SINCE = "it has changed since AutoSE wrote it"

#: Why a revert left a file alone: something other than the file tools changed
#: it between two of the run's writes, so its ``before`` predates that edit and
#: putting it back would throw the edit away (DR-024).
CHANGED_DURING_RUN = (
    "it was also changed outside AutoSE's file tools during the run, "
    "and putting it back would lose that change"
)

#: Why a revert left a file alone: since AutoSE wrote it, it was moved out of
#: the workspace (a changed link, say), or turned into something AutoSE cannot
#: read back, such as a directory or a file past the snapshot cap. Either way
#: something changed it after the run.
NO_LONGER_INSIDE = "it is no longer inside the workspace"
NO_LONGER_READABLE = "it can no longer be read"

#: The fingerprint of a side where the file did not exist.
ABSENT = "absent"


def fingerprint(content: bytes | None) -> str:
    """What a change keeps of one side when it does not keep the content.

    The size and the SHA-256 of *content*, or :data:`ABSENT` for a file that
    did not exist. Enough to tell an edit from a creation and a file put back
    from one that was not, while holding none of the bytes (#101, #50, #39).
    """
    if content is None:
        return ABSENT
    return f"{len(content)}:{hashlib.sha256(content).hexdigest()}"


def file_fingerprint(target: Path) -> str:
    """:func:`fingerprint` of the file at *target*, read in pieces, whatever its size.

    ``""`` when it cannot be told: not a regular file, or unreadable.
    """
    try:
        if not target.exists():
            return ABSENT
        if not target.is_file():
            return ""
        digest = hashlib.sha256()
        size = 0
        with target.open("rb") as handle:
            for block in iter(lambda: handle.read(1 << 20), b""):
                digest.update(block)
                size += len(block)
        return f"{size}:{digest.hexdigest()}"
    except OSError:
        return ""


def _existed(content: bytes | None, print_: str) -> bool:
    return content is not None or print_ not in ("", ABSENT)


def _side_print(content: bytes | None, print_: str, held: bool) -> str:
    """A side's fingerprint: from its content when held, else the one kept.

    A side with no content and no fingerprint was absent when it was held,
    and is unknown (``""``) when it was not.
    """
    if content is not None:
        return fingerprint(content)
    return print_ or (ABSENT if held else "")


@dataclass(frozen=True)
class FileChange:
    """One file, as it was and as it now is."""

    path: str
    #: ``None`` means the file did not exist. Bytes rather than text so a
    #: file that is not valid UTF-8 is still restorable exactly.
    before: bytes | None = None
    after: bytes | None = None
    #: Which tool made the change, for rendering and for the audit trail.
    tool: str = ""
    #: False when the content was too large to hold. The change is still
    #: reported; it simply cannot be undone or diffed.
    restorable: bool = True
    #: Why it is not restorable, when it is not.
    reason: str = ""
    #: True when something other than the file tools changed the file between
    #: two of the run's writes to it. Both halves are still held, so it still
    #: diffs, but undo skips it: ``before`` predates that edit (DR-024).
    edited_outside: bool = False
    #: For a change that is not restorable, each side's :func:`fingerprint`,
    #: kept when its content is not: so it still knows its kind and whether
    #: the file was put back (#101, #50, #39). ``""`` when not known, as for
    #: a change read from a session file written before they were kept, whose
    #: kind then comes from the halves alone. Empty on a restorable change,
    #: whose halves say it all.
    before_print: str = ""
    after_print: str = ""

    @property
    def kind(self) -> str:
        if not _existed(self.before, self.before_print):
            return "created"
        if not _existed(self.after, self.after_print):
            return "deleted"
        return "modified"

    @property
    def original(self) -> str:
        """The fingerprint of the file before the change, or ``""`` if unknown."""
        return _side_print(self.before, self.before_print, self.restorable)

    @property
    def result(self) -> str:
        """The fingerprint of the file after the change, or ``""`` if unknown."""
        return _side_print(self.after, self.after_print, self.restorable)

    def without_content(self, reason: str) -> FileChange:
        """This change with its content dropped: unrestorable, its kind kept (DR-026, #101)."""
        return replace(
            self,
            before=None,
            after=None,
            restorable=False,
            reason=self.reason or reason,
            before_print=self.original,
            after_print=self.result,
        )

    @property
    def is_text(self) -> bool:
        """Whether both sides decode as UTF-8 and hold no NUL byte."""
        return all(_is_text(side) for side in (self.before, self.after))

    @property
    def stats(self) -> tuple[int, int]:
        """``(lines added, lines removed)``. ``(0, 0)`` when undiffable."""
        if not self.restorable or not self.is_text:
            return (0, 0)
        added = removed = 0
        for line in self._diff_lines():
            if line.startswith("+") and not line.startswith("+++"):
                added += 1
            elif line.startswith("-") and not line.startswith("---"):
                removed += 1
        return (added, removed)

    def diff(self, *, context: int = 3) -> str:
        """A unified diff of this change, or a one-line note when it has none."""
        if not self.restorable:
            return f"# {self.path}: {self.reason}"
        if not self.is_text:
            return f"# {self.path}: binary file {self.kind}"
        return "\n".join(self._diff_lines(context=context))

    def _diff_lines(self, *, context: int = 3) -> list[str]:
        before = _decode(self.before).splitlines(keepends=True)
        after = _decode(self.after).splitlines(keepends=True)
        lines = difflib.unified_diff(
            before,
            after,
            fromfile=f"a/{self.path}" if self.before is not None else "/dev/null",
            tofile=f"b/{self.path}" if self.after is not None else "/dev/null",
            n=context,
        )
        # ``keepends`` preserves the trailing newline difflib needs to detect
        # a missing final newline; strip it back off for a line list.
        return [line.rstrip("\n") for line in lines]


def never_restorable(change: FileChange) -> str | None:
    """Why undo can never put *change* back, whatever the file holds now.

    ``None`` when it could, as long as the file still says what the run
    wrote. A change not held (too large, past the file cap) or edited outside
    the file tools during its run is skipped by every undo, so it stays on
    its run's record for good (DR-024, #102).
    """
    if not change.restorable:
        return change.reason or "its contents were too large to keep for undo"
    if change.edited_outside:
        return CHANGED_DURING_RUN
    return None


@dataclass(frozen=True)
class RevertReport:
    """What an undo actually managed to do."""

    restored: tuple[str, ...] = ()
    #: ``(path, why)`` for each file deliberately left alone.
    skipped: tuple[tuple[str, str], ...] = ()
    #: ``(path, why)`` for each file of a newer run that a whole-run undo
    #: passed over, because undo can never put that run's changes back; *why*
    #: names the run (DR-024, #102). Not part of what this undo left alone.
    passed_over: tuple[tuple[str, str], ...] = ()
    #: The run a whole-run undo reverted, as an index into the session's
    #: history; ``None`` for any other revert.
    turn: int | None = None

    @property
    def complete(self) -> bool:
        return bool(self.restored) and not self.skipped

    @property
    def empty(self) -> bool:
        return not self.restored and not self.skipped


class ChangeJournal:
    """Records what the mutating tools did to a workspace, and can undo it."""

    def __init__(
        self,
        workspace: Workspace,
        *,
        max_snapshot_bytes: int | Default = DEFAULT,
        max_tracked_files: int | Default = DEFAULT,
    ) -> None:
        max_snapshot_bytes = setting(
            "undo.max_snapshot_bytes", DEFAULT_MAX_SNAPSHOT_BYTES, max_snapshot_bytes
        )
        max_tracked_files = setting(
            "undo.max_tracked_files", DEFAULT_MAX_TRACKED_FILES, max_tracked_files
        )
        self._workspace = workspace
        self._max_snapshot_bytes = max_snapshot_bytes
        self._max_tracked_files = max_tracked_files
        #: Keyed by display path, in the order each file was first touched.
        self._changes: dict[str, FileChange] = {}
        #: Files past the cap: each is held as an unrestorable change with no
        #: content, and counted here.
        self.overflowed: int = 0

    @classmethod
    def from_changes(
        cls, workspace: Workspace, changes: tuple[FileChange, ...], **kwargs: Any
    ) -> ChangeJournal:
        """Rebuild a journal from changes that were carried on a finished turn.

        What makes undo work after the run that produced it has ended: a
        :class:`FileChange` holds both halves of the change, so the object
        that can revert it is reconstructible from the record rather than
        having to be kept alive.
        """
        journal = cls(workspace, **kwargs)
        journal._changes = {change.path: change for change in changes}
        return journal

    # -- introspection ---------------------------------------------------

    @property
    def workspace(self) -> Workspace:
        return self._workspace

    @property
    def changes(self) -> tuple[FileChange, ...]:
        return tuple(self._changes.values())

    @property
    def paths(self) -> tuple[str, ...]:
        return tuple(self._changes)

    def __bool__(self) -> bool:
        return bool(self._changes)

    def __len__(self) -> int:
        return len(self._changes)

    def __iter__(self) -> Iterator[FileChange]:
        return iter(self._changes.values())

    def stats(self) -> tuple[int, int]:
        """Total ``(added, removed)`` line counts across every change."""
        added = removed = 0
        for change in self._changes.values():
            gained, lost = change.stats
            added += gained
            removed += lost
        return (added, removed)

    def diff(self, *, context: int = 3) -> str:
        """One unified diff covering every file this journal recorded."""
        blocks = [change.diff(context=context) for change in self._changes.values()]
        return "\n".join(block for block in blocks if block)

    def clear(self) -> None:
        self._changes.clear()
        self.overflowed = 0

    # -- recording -------------------------------------------------------

    def observe(self, handler: ToolHandler, *, tool: str = "") -> ToolHandler:
        """Wrap *handler* so every accepted change it makes is journalled.

        Composes rather than replaces: whatever the stage already installed —
        DR-018's decision-records confinement, a per-tier edit cap — still
        runs, and only its *accepted* writes are recorded. A refused write
        returns an ``Error:`` string, which is how a refusal is told apart
        from a change.
        """

        def wrapped(path: str = "", *args: Any, **kwargs: Any) -> str:
            if not path:
                return handler(path, *args, **kwargs)
            before, before_ok, before_print = self._snapshot(path)
            result = handler(path, *args, **kwargs)
            if isinstance(result, str) and result.startswith(_ERROR_PREFIX):
                return result
            after, after_ok, after_print = self._snapshot(path)
            self.record(
                path,
                before=before,
                after=after,
                tool=tool,
                restorable=before_ok and after_ok,
                before_print=before_print,
                after_print=after_print,
            )
            return result

        return wrapped

    def record(
        self,
        path: str,
        *,
        before: bytes | None,
        after: bytes | None,
        tool: str = "",
        restorable: bool = True,
        before_print: str = "",
        after_print: str = "",
    ) -> None:
        """Note one file's before/after, coalescing with anything already held.

        *before_print* and *after_print* are each side's :func:`fingerprint`
        for a side whose content was not held; a side's content, when given,
        decides its fingerprint, and a side with neither is unknown.
        """
        display = self._display(path)
        if display is None:
            return
        held_before = _side_print(before, before_print, restorable)
        held_after = _side_print(after, after_print, restorable)
        existing = self._changes.get(display)
        if existing is None:
            if held_before and held_before == held_after:
                # A call that changed nothing is not a change, whether or not
                # its content was held: the fingerprints say so (#50).
                return
            # The cap counts the changes within it: those past it hold no
            # content, so they do not take a place.
            if len(self._changes) - self.overflowed >= self._max_tracked_files:
                # Past the file cap: still reported as changed, but with no
                # content held and marked not restorable, so undo says it
                # left the file alone instead of calling itself complete
                # (DR-024).
                self.overflowed += 1
                self._changes[display] = FileChange(
                    path=display,
                    tool=tool,
                    restorable=False,
                    reason=self._past_file_cap_reason(),
                    before_print=held_before,
                    after_print=held_after,
                )
                return
            # A change that is not restorable keeps each side's fingerprint;
            # a restorable one's halves say it all.
            self._changes[display] = FileChange(
                path=display,
                before=before,
                after=after,
                tool=tool,
                restorable=restorable,
                reason="" if restorable else self._too_large_reason(),
                before_print="" if restorable else held_before,
                after_print="" if restorable else held_after,
            )
            return

        past_file_cap = self._past_file_cap(existing)
        origin = existing.original
        if origin and origin == held_after:
            # Edited back to exactly where it started: no net change remains,
            # whether or not the content was held, since the fingerprints of
            # both sides are (DR-024, #50).
            del self._changes[display]
            if past_file_cap:
                self.overflowed -= 1
            return

        if past_file_cap:
            # A file past the cap holds no content, whatever it is written to
            # next; it stays reported and unrestorable, and only learns what
            # the file now is, for its kind.
            self._changes[display] = replace(existing, after_print=held_after)
            return

        # Coalesce: keep the *original* before, take the newest after, and let
        # one unrestorable snapshot poison the pair — a change whose halves
        # are not both held cannot be undone.
        combined_restorable = existing.restorable and restorable
        # The file should still say what this journal last recorded. If it
        # does not, something else wrote it in between — the user, a command,
        # a formatter — and undoing to the original would erase that write.
        edited_outside = existing.edited_outside or (
            combined_restorable and before != existing.after
        )
        self._changes[display] = FileChange(
            path=display,
            before=existing.before,
            after=after,
            tool=tool or existing.tool,
            restorable=combined_restorable,
            reason="" if combined_restorable else self._too_large_reason(),
            edited_outside=edited_outside,
            before_print="" if combined_restorable else origin,
            after_print="" if combined_restorable else held_after,
        )

    # -- undo ---------------------------------------------------------------

    def revert(self) -> RevertReport:
        """Put every recorded file back, skipping any that moved on since.

        Skipping rather than overwriting is the whole safety property: between
        the run and the undo, a file may have been edited by the user, a
        formatter, or a later turn. Restoring a stale snapshot over that would
        destroy work AutoSE never made.
        """
        restored: list[str] = []
        skipped: list[tuple[str, str]] = []

        # Newest first, so a file created inside a directory this run created
        # is removed before anything tries to reason about the directory.
        for change in reversed(list(self._changes.values())):
            outcome = self._revert_one(change)
            if outcome is None:
                restored.append(change.path)
            else:
                skipped.append((change.path, outcome))

        if restored:
            self._changes = {
                path: change
                for path, change in self._changes.items()
                if path not in set(restored)
            }
        return RevertReport(restored=tuple(restored), skipped=tuple(skipped))

    def _revert_one(self, change: FileChange) -> str | None:
        """Restore one file. Returns ``None`` on success, else why it was skipped."""
        why = never_restorable(change)
        if why is not None:
            return why
        try:
            target = self._workspace.resolve(change.path)
        except WorkspaceEscapeError:
            return NO_LONGER_INSIDE

        current, current_ok = self._read(target)
        if not current_ok:
            return NO_LONGER_READABLE
        if current != change.after:
            return CHANGED_SINCE

        try:
            if change.before is None:
                if target.exists():
                    target.unlink()
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(change.before)
        except OSError as exc:
            return f"it could not be written back ({exc})"
        return None

    def holds(self, path: str) -> bool:
        """Whether the journal still holds a change to *path*: a file written back
        to what it held when the turn started holds none (#50, #207)."""
        display = self._display(path)
        return display is not None and display in self._changes

    # -- internals ------------------------------------------------------------

    def _display(self, path: str) -> str | None:
        try:
            return self._workspace.display(self._workspace.resolve(path))
        except WorkspaceEscapeError:
            return None

    def _snapshot(self, path: str) -> tuple[bytes | None, bool, str]:
        """Read *path* for the journal. Returns ``(content, held, fingerprint)``.

        The fingerprint is there even when the content is not held because the
        file is past the snapshot cap (#101, #50); ``""`` when the file cannot
        be read at all.
        """
        try:
            target = self._workspace.resolve(path)
        except WorkspaceEscapeError:
            return (None, False, "")
        content, held = self._read(target)
        if held:
            return (content, True, fingerprint(content))
        return (None, False, file_fingerprint(target))

    def _read(self, target: Path) -> tuple[bytes | None, bool]:
        try:
            if not target.exists():
                return (None, True)
            if not target.is_file():
                return (None, False)
            if target.stat().st_size > self._max_snapshot_bytes:
                return (None, False)
            return (target.read_bytes(), True)
        except OSError:
            return (None, False)

    def _past_file_cap(self, change: FileChange) -> bool:
        return not change.restorable and change.reason == self._past_file_cap_reason()

    def _past_file_cap_reason(self) -> str:
        limit = self._max_tracked_files
        return f"it came after the {limit} files AutoSE keeps for undo in one turn"

    def _too_large_reason(self) -> str:
        limit = self._max_snapshot_bytes // 1024
        return f"it is larger than the {limit} KiB AutoSE keeps for undo"


def track_changes(
    agent: Any,
    journal: ChangeJournal | None,
    *,
    tools: tuple[str, ...] = ("write_file", "edit_file"),
    on_change: Callable[[str], None] | None = None,
    on_accept: Callable[[str], None] | None = None,
) -> None:
    """Journal every accepted write an agent makes.

    Instruments the agent's *own* cloned registry (DR-008), so the wrapper
    dies with the agent and no restoration step is needed. A ``None`` journal
    is a no-op, which is what lets a caller with nothing to record use the
    same code path. *on_change* is told the path of each accepted write that
    changed what the file holds; one that wrote back the same bytes is not a
    change (#77), and *on_accept* is told of it instead.
    """
    if journal is None and on_change is None and on_accept is None:
        return

    for name in tools:
        if not agent.has_tool(name):
            continue

        def wrap(handler: ToolHandler, tool: str = name) -> ToolHandler:
            recorded = (
                journal.observe(handler, tool=tool) if journal is not None else handler
            )
            if on_change is None and on_accept is None:
                return recorded

            def notifying(path: str = "", *args: Any, **kwargs: Any) -> str:
                before = _file_digest(agent, path)
                result = recorded(path, *args, **kwargs)
                if path and isinstance(result, str) and not result.startswith(
                    _ERROR_PREFIX
                ):
                    # A write that left the file as it was changed nothing,
                    # so it does not count as a change (DR-085, #77). When
                    # either read failed, equality proves nothing.
                    if before is None or before != _file_digest(agent, path):
                        if on_change is not None:
                            on_change(path)
                    elif on_accept is not None:
                        on_accept(path)
                return result

            return notifying

        agent.instrument(name, wrap)


# -- helpers ------------------------------------------------------------------


def _file_digest(agent: Any, path: str) -> str | None:
    """The journal's :func:`file_fingerprint` of what *path* holds in the agent's workspace.

    ``None`` when it cannot be told: no path, no workspace, a path outside it,
    not a regular file, or a read that failed. A file of any size is read, so a
    file past the snapshot cap written back unchanged is not a change here either,
    as it is not in the journal (#162).
    """
    workspace = getattr(agent, "workspace", None)
    if not path or workspace is None:
        return None
    try:
        print_ = file_fingerprint(workspace.resolve(path))
    except Exception:  # noqa: BLE001 - unreadable means "cannot tell"
        return None
    return print_ or None


def _decode(content: bytes | None) -> str:
    return "" if content is None else content.decode("utf-8", errors="replace")


def _is_text(content: bytes | None) -> bool:
    if content is None:
        return True
    if b"\x00" in content:
        return False
    try:
        content.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return True
