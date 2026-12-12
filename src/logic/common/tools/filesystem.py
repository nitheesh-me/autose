"""Read-only filesystem tool handlers, plus whole-file write.

Every handler takes the workspace as a keyword argument injected by the
executor, resolves paths through it, and returns a plain string — errors
included. A tool result is *information for the model*, not an exception:
returning "Error: file not found" lets the agent correct itself, whereas
raising would abort a stage over a typo.
"""

from __future__ import annotations

import fnmatch
import os
import re
import stat

try:  # not on Windows
    import fcntl
except ImportError:  # pragma: no cover
    fcntl = None  # type: ignore[assignment]
from collections.abc import Iterator
from pathlib import Path

from ...errors import WorkspaceEscapeError
from ...limits import count_limit
from ..workspace import Workspace
from .invisible import invisible_note
from .syntax import python_problem

__all__ = [
    "read_file",
    "list_files",
    "search_files",
    "find_files",
    "write_file",
    "READ_FILE_DEFAULT_MAX_LINES",
    "READ_FILE_DEFAULT_MAX_CHARS",
]

#: Lines returned by an unbounded ``read_file`` before it truncates and tells
#: the model to ask for a specific range.
READ_FILE_DEFAULT_MAX_LINES = 150

#: Characters returned by one ``read_file`` call before it truncates. Bounds
#: the axis `READ_FILE_DEFAULT_MAX_LINES` cannot: 150 lines of prose or
#: minified JSON is many times 150 lines of code. Without it an oversized
#: result is truncated a *second* time by `BoundedToolOutput` (DR-011), and
#: the model is handed two different truncation notices naming two different
#: recovery routes for one call — which a small local model answers by
#: re-issuing the identical read. Callers that know the real message budget
#: (the workflows do) inject a value derived from it; this default is only
#: the floor for a direct call.
READ_FILE_DEFAULT_MAX_CHARS = 3000

#: Directories never worth walking, and expensive to walk by accident.
#:
#: The build-tool caches matter as much as `.git` here: a repo that has run
#: mypy, pytest and ruff carries hundreds of hash-named cache files, and a
#: recursive listing that includes them spends the model's whole context
#: window on paths that say nothing about the project.
_SKIP_DIRECTORIES = frozenset(
    {
        ".git",
        ".hg",
        ".svn",
        "node_modules",
        "__pycache__",
        ".venv",
        "venv",
        ".autose",
        ".mypy_cache",
        ".pytest_cache",
        ".ruff_cache",
        ".tox",
        ".nox",
        ".ipynb_checkpoints",
        ".gradle",
        ".next",
        ".nuxt",
        ".parcel-cache",
        ".turbo",
        ".eggs",
        "site-packages",
    }
)


def read_file(
    path: str,
    start_line: int = 1,
    end_line: int = -1,
    *,
    workspace: Workspace,
    max_chars: int | None = READ_FILE_DEFAULT_MAX_CHARS,
) -> str:
    """Return a bounded, line-numbered-range view of a text file.

    Bounded on both axes — lines and characters — so the result stays inside
    the tool-output cap and carries exactly one truncation notice. That notice
    names the next call to make rather than describing the parameters, because
    the model that most needs it is the one least likely to compose the call
    itself.
    """
    try:
        target = workspace.resolve(path)
    except WorkspaceEscapeError as exc:
        return f"Error: {exc}"
    if not target.exists():
        return not_found("file", path, workspace)
    if not target.is_file():
        return f"Error: not a file: {path}"

    lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
    total = len(lines)
    low = max(1, int(start_line)) - 1
    explicit_end = int(end_line) != -1
    # What the caller asked for, before either bound narrows it. Truncation is
    # reported against *this*, so an explicit `end_line` that was honoured in
    # full is never announced as truncated.
    requested_end = min(int(end_line), total) if explicit_end else total
    high = requested_end
    if not explicit_end and (high - low) > READ_FILE_DEFAULT_MAX_LINES:
        high = low + READ_FILE_DEFAULT_MAX_LINES

    body = _clip_lines(lines[low:high], count_limit(max_chars, minimum=200))
    shown_end = low + len(body)

    header = f"# {workspace.display(target)}  (lines {low + 1}-{shown_end} of {total})\n"
    suffix = (
        f"\n\n[Truncated: showing lines {low + 1}-{shown_end} of {total}. "
        f"Continue with read_file(path={workspace.display(target)!r}, "
        f"start_line={shown_end + 1}).]"
        if shown_end < requested_end
        else ""
    )
    shown = "\n".join(body)
    return header + shown + suffix + invisible_note(shown, low + 1)


def not_found(kind: str, given: str, workspace: Workspace) -> str:
    """Say a *kind* was not found, naming what was probably meant (DR-085).

    The 4B guessed `harness/llm/chat.py` for the module `harness/llm.py`, and
    `fab/agent.py` for `agent.py`, a third of the not-found errors in the
    hackathon runs; each cost a round of listing directories.
    """
    message = f"Error: {kind} not found: {given}"
    parts = Path(given).parts
    if not parts or Path(given).is_absolute():
        return message
    near: list[str] = []
    for index in range(1, len(parts)):
        module = workspace.root.joinpath(*parts[:index]).with_suffix(".py")
        if module.is_file():
            near.append(workspace.display(module))
    for seen, (dirpath, dirnames, filenames) in enumerate(os.walk(workspace.root)):
        dirnames[:] = sorted(name for name in dirnames if name not in _SKIP_DIRECTORIES)
        if seen >= 2000 or len(near) >= 3:
            break
        if parts[-1] in filenames or parts[-1] in dirnames:
            found = workspace.display(Path(dirpath) / parts[-1])
            if found != given and found not in near:
                near.append(found)
    if not near:
        return message
    return f"{message}. Did you mean {', '.join(near[:3])}?"


def _clip_lines(lines: list[str], limit: int | None) -> list[str]:
    """Return the leading whole lines of *lines* that fit in *limit* chars.

    Always returns at least one line — hard-sliced when a single line is
    longer than the whole budget — so a file of one enormous minified line
    returns its beginning rather than nothing at all.
    """
    if limit is None or not lines:
        return list(lines)
    kept: list[str] = []
    used = 0
    for line in lines:
        cost = len(line) + 1
        if used + cost > limit:
            if not kept:
                return [line[:limit]]
            break
        kept.append(line)
        used += cost
    return kept


def list_files(
    directory: str = ".",
    pattern: str = "*",
    recursive: bool = False,
    *,
    workspace: Workspace,
) -> str:
    """List entries in a directory, optionally recursing.

    The *pattern* is a glob under *directory*: one that is absolute or climbs
    with ``..`` is refused, and an entry is listed only when the folder it is
    in lands inside the workspace, so a pattern through a symlinked folder
    (``link/*``) lists nothing outside either.
    """
    try:
        root = workspace.resolve(directory)
    except WorkspaceEscapeError as exc:
        return f"Error: {exc}"
    if not root.exists():
        return not_found("directory", directory, workspace)
    if not root.is_dir():
        return f"Error: not a directory: {directory}"
    if _pattern_escapes(pattern):
        return (
            f"Error: pattern must stay inside the directory: {pattern}. "
            "Give a glob such as '*.py' or 'src/*', and name another folder with directory."
        )

    folders: dict[Path, bool] = {}
    if recursive:
        matches = sorted(
            path
            for path in root.rglob(pattern)
            if path.is_file()
            and not _is_skipped(path, root)
            and _folder_inside(path, workspace, folders)
        )
    else:
        # Skipped directories are filtered here as well as in the recursive
        # branch: a plain listing of a repository root that shows `.mypy_cache`
        # and `.ruff_cache` alongside `src` misdirects the model just as
        # effectively, it simply costs fewer tokens to do it.
        matches = sorted(
            path
            for path in root.glob(pattern)
            if path.name not in _SKIP_DIRECTORIES and _folder_inside(path, workspace, folders)
        )
    if not matches:
        return f"No files matching '{pattern}' in {directory}"
    return "\n".join(workspace.display(path) for path in matches)


def search_files(
    text: str,
    directory: str = ".",
    file_pattern: str = "*",
    max_results: int = 50,
    *,
    workspace: Workspace,
) -> str:
    """Return matching lines for a regex across files, with path and line number."""
    try:
        root = workspace.resolve(directory)
    except WorkspaceEscapeError as exc:
        return f"Error: {exc}"
    if not root.exists():
        return not_found("directory", directory, workspace)
    try:
        regex = re.compile(text, re.IGNORECASE)
    except re.error as exc:
        return f"Error: invalid pattern: {exc}"

    cap = max(1, int(max_results))
    results: list[str] = []
    for filepath in _search_candidates(root, file_pattern):
        content = read_inside(filepath, workspace)
        if content is None:
            continue
        for number, line in enumerate(content.splitlines(), start=1):
            if not regex.search(line):
                continue
            results.append(
                f"{workspace.display(filepath)}:{number}: {line.rstrip()}"
            )
            if len(results) >= cap:
                results.append(f"... (results capped at {cap})")
                return "\n".join(results)
    return "\n".join(results) if results else f"No matches for '{text}' in {directory}"


def _search_candidates(root: Path, file_pattern: str) -> Iterator[Path]:
    """Files search_files reads: the file itself when given one, else a walk.

    Models often name the file they want searched as the directory. Walking a
    file yields nothing, so that used to report "No matches" for text that
    was there, and the model retried the same search indefinitely.
    """
    if root.is_file():
        yield root
        return
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [name for name in dirnames if name not in _SKIP_DIRECTORIES]
        for filename in sorted(filenames):
            if _matches_name(filename, file_pattern):
                yield Path(dirpath) / filename


def find_files(
    name_pattern: str,
    directory: str = ".",
    *,
    workspace: Workspace,
) -> str:
    """Find files whose name matches a glob, anywhere beneath a directory."""
    try:
        root = workspace.resolve(directory)
    except WorkspaceEscapeError as exc:
        return f"Error: {exc}"
    if not root.exists():
        return not_found("directory", directory, workspace)
    matches = sorted(
        path
        for path in root.rglob("*")
        if path.is_file()
        and _matches_name(path.name, name_pattern)
        and not _is_skipped(path, root)
    )
    if not matches:
        return f"No files matching '{name_pattern}' under {directory}"
    return "\n".join(workspace.display(path) for path in matches)


def write_file(
    path: str, content: str, append: bool = False, *, workspace: Workspace
) -> str:
    """Create a file, or replace one wholesale, with *content*.

    With *append*, add *content* to the end instead, so a file longer than one
    reply can carry is written in parts.
    """
    try:
        target = workspace.resolve(path)
    except WorkspaceEscapeError as exc:
        return f"Error: {exc}"
    if target.exists() and not target.is_file():
        return f"Error: not a file: {path}"
    target.parent.mkdir(parents=True, exist_ok=True)
    # newline="" keeps the content byte-exact; otherwise Windows turns each
    # LF into CRLF, unlike edit_file, which preserves line endings.
    if append:
        # Not parse-checked, even as the first part of a new file: a file
        # written in parts is incomplete until the last one (DR-085, #72).
        with target.open("a", encoding="utf-8", newline="") as handle:
            handle.write(content)
        total = len(target.read_text(encoding="utf-8").splitlines())
        return (
            f"Appended {len(content.splitlines())} line(s) to {workspace.display(target)} "
            f"({total} in total)"
        )
    target.write_text(content, encoding="utf-8", newline="")
    wrote = f"Wrote {len(content.splitlines())} line(s) to {workspace.display(target)}"
    return wrote + python_problem(target, content)


def _pattern_escapes(pattern: str) -> bool:
    """Whether a `list_files` glob is absolute (`/…`, `\\…`) or has a ``..`` part.

    A ``..`` part is refused even where it would land inside again
    (`src/../tests/*`): name the folder with *directory* instead. `glob`
    does not expand `~`, so `~$report.docx` is an ordinary name.
    """
    text = str(pattern)
    return text.startswith(("/", "\\")) or Path(text).is_absolute() or ".." in re.split(r"[/\\]", text)


def read_inside(
    path: Path, workspace: Workspace, limit: int | None = None, *, strict: bool = False
) -> str | None:
    """*path*'s text, or None when it is not a regular file inside the workspace.

    A walk does not enter a linked folder, but it does list a linked file:
    one whose target is outside is not read (GHSA-3pfj-322f-pvrm). The path
    is resolved and checked, then opened without following a link (and
    without waiting on a pipe). What decides is the opened file itself:
    where the system says the descriptor is (`/proc/self/fd`, or
    `F_GETPATH`) must lie inside the workspace, so no link swapped in for
    the file or a folder above it, at any point, can be read (tested on
    Linux; macOS's `F_GETPATH` is not exercised here). Where the system
    cannot say, the path is resolved and checked again and must name the
    opened file, which covers one swap. Newlines are read as `read_text` reads them. With
    *limit*, a larger file is not read; with *strict*, text that is not
    UTF-8 is not read either.
    """
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        if not stat.S_ISREG(os.stat(workspace.resolve(path)).st_mode):
            return None
        descriptor = os.open(workspace.resolve(path), flags)
        with open(descriptor, "rb") as handle:
            opened = os.fstat(handle.fileno())
            if not stat.S_ISREG(opened.st_mode):
                return None
            where = _descriptor_path(handle.fileno())
            if where is not None:
                # Already a real path: compared as text, not resolved again.
                root = workspace.root.resolve()
                if Path(where) != root and root not in Path(where).parents:
                    return None
            else:
                named = os.stat(workspace.resolve(path))
                if (opened.st_dev, opened.st_ino) != (named.st_dev, named.st_ino):
                    return None
            if limit is not None and opened.st_size > limit:
                return None
            data = handle.read()
        text = data.decode("utf-8", errors="strict" if strict else "replace")
        return text.replace("\r\n", "\n").replace("\r", "\n")
    except (OSError, WorkspaceEscapeError, ValueError):
        return None


def _descriptor_path(descriptor: int) -> str | None:
    """Where the system says an open file is, or None if it cannot say."""
    proc = Path(f"/proc/self/fd/{descriptor}")
    if proc.is_symlink():
        return os.readlink(proc)
    getpath = getattr(fcntl, "F_GETPATH", None) if fcntl is not None else None
    if getpath is not None:
        raw = fcntl.fcntl(descriptor, getpath, bytes(1024))
        return os.fsdecode(raw.split(b"\0", 1)[0])
    return None


def _folder_inside(path: Path, workspace: Workspace, seen: dict[Path, bool]) -> bool:
    """Whether the folder *path* is listed from lands inside the workspace (*seen* caches it)."""
    folder = path.parent
    if folder not in seen:
        seen[folder] = workspace.contains(folder)
    return seen[folder]


def _matches_name(name: str, pattern: str) -> bool:
    """Match a file name against a glob, ignoring case (DR-074).

    `fnmatch.fnmatch` folds case only via `os.path.normcase`, which is a no-op
    off Windows, so a pattern matched case-sensitively on macOS and Linux — on
    a disk that ignores case itself. A person types `problems.md`; the file is
    `docs/PROBLEMS.md`. Both sides are folded here, on every platform, and
    `fnmatchcase` is used so `fnmatch` cannot fold them again per platform.

    The exact, case-sensitive match is tried as well, so folding only ever
    adds matches: `[!a-z]*` still finds `Foo.py`, and `?.txt` still finds
    `ß.txt`, which folds to two letters (DR-074).
    """
    return fnmatch.fnmatchcase(name, pattern) or fnmatch.fnmatchcase(
        name.casefold(), pattern.casefold()
    )


def _is_skipped(path: Path, root: Path) -> bool:
    try:
        parts = path.relative_to(root).parts[:-1]
    except ValueError:
        return False
    return any(part in _SKIP_DIRECTORIES for part in parts)
