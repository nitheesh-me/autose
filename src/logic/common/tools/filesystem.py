"""Read-only filesystem tool handlers, plus whole-file write.

Every handler takes the workspace as a keyword argument injected by the
executor, resolves paths through it, and returns a plain string — errors
included. A tool result is *information for the model*, not an exception:
returning "Error: file not found" lets the agent correct itself, whereas
raising would abort a stage over a typo.
"""

from __future__ import annotations

import fnmatch
import json
import os
import queue
import re
import stat
import subprocess
import sys
import threading
import time

try:  # not on Windows
    import fcntl
except ImportError:  # pragma: no cover
    fcntl = None  # type: ignore[assignment]
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

from ...errors import WorkspaceEscapeError
from ...limits import count_limit
from ...settings import DEFAULT, Default, setting
from ..environment import child_environment
from ..workspace import SettingsFolder, Workspace
from .invisible import invisible_note
from .syntax import dropped_definitions, python_problem

if sys.platform == "win32":
    from ..processes import _Job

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
    max_chars: int | Default | None = DEFAULT,
) -> str:
    """Return a bounded, line-numbered-range view of a text file.

    Bounded on both axes — lines and characters — so the result stays inside
    the tool-output cap and carries exactly one truncation notice. That notice
    names the next call to make rather than describing the parameters, because
    the model that most needs it is the one least likely to compose the call
    itself.
    """
    max_chars = setting(
        "read_file.default_max_chars", READ_FILE_DEFAULT_MAX_CHARS, max_chars
    )
    default_max_lines = setting(
        "read_file.default_max_lines", READ_FILE_DEFAULT_MAX_LINES
    )
    try:
        target = workspace.resolve(path)
    except WorkspaceEscapeError as exc:
        return f"Error: {exc}"
    refusal = workspace.settings_refusal(target, reading=True)
    if refusal:
        return refusal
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
    if not explicit_end and (high - low) > default_max_lines:
        high = low + default_max_lines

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


#: Seconds ``search_files`` waits for its matcher to make progress.
#:
#: The pattern is the model's own and Python's ``re`` backtracks: ``(a+)+$``
#: on a line of letters that ends in anything else takes time that doubles
#: with each letter, and ``re`` holds the GIL while it runs. Run in the
#: agent's process, one such line froze every thread (the dashboard's server,
#: and with it its Stop button, included) until the match ended, hours later
#: (GHSA-p6jh-83vx-6xxf). So the lines are matched in a child process, which
#: reports after every file and every `_PROGRESS_LINES` lines, and is killed
#: when it has been silent this long: a line, or a run of `_PROGRESS_LINES`
#: lines, taking seconds to match is a pattern that backtracks, while a large
#: repository keeps making progress.
SEARCH_STALL_SECONDS = 5.0
#: The longest one search may take however it progresses: a pattern that
#: takes just under the stall limit on a line in each of many files.
SEARCH_TIMEOUT_SECONDS = 60.0
#: How long the child may take to start before the stall limit applies: on a
#: busy machine (or one whose virus scanner checks each new process) starting
#: Python can take a good part of a second.
SEARCH_START_SECONDS = 30.0
#: None is a tool argument, so a model cannot lift them.
_PROGRESS_LINES = 1000
#: Seconds of CPU the child may use, enforced by the kernel where it can be
#: (`RLIMIT_CPU`): when AutoSE itself is killed outright, its own kill never
#: comes, and the child would otherwise run its match to the end.
def _child_cpu_seconds() -> int:
    return int(setting("search.timeout_seconds", SEARCH_TIMEOUT_SECONDS)) + 5


#: The child: reads the job from stdin, prints a bare "." line once it is
#: ready and then as progress, and one JSON line per match. Files are read as
#: `search_files` always read them; one that is not a regular file (a named
#: pipe, say) is skipped, since reading it could block for ever.
_MATCHER = """
import json, re, sys
job = json.loads(sys.stdin.readline())
try:
    import resource
    resource.setrlimit(resource.RLIMIT_CPU, (job["cpu"], job["cpu"] + 5))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # SIGXCPU dumps no core
except (ImportError, OSError, ValueError):
    pass  # no such limit here (Windows); the parent's kill is all there is
regex = re.compile(job["pattern"], re.IGNORECASE)
sys.stdout.write(".\\n")
sys.stdout.flush()
found = 0
for entry in sys.stdin:
    index, content = json.loads(entry)
    for number, line in enumerate(content.splitlines(), start=1):
        if regex.search(line):
            sys.stdout.write(json.dumps([index, number, line]) + "\\n")
            found += 1
            if found >= job["cap"]:
                sys.stdout.flush()
                sys.exit(0)
        elif number % job["every"] == 0:
            sys.stdout.write(".\\n")
        else:
            continue
        sys.stdout.flush()
    sys.stdout.write(".\\n")
    sys.stdout.flush()
"""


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
    refusal = workspace.settings_refusal(root, reading=True)
    if refusal:
        return refusal
    if not root.exists():
        return not_found("directory", directory, workspace)
    try:
        re.compile(text, re.IGNORECASE)
    except re.error as exc:
        return f"Error: invalid pattern: {exc}"

    cap = max(1, int(max_results))
    settings = SettingsFolder.find()
    paths = list(_search_candidates(root, file_pattern, settings))
    hits, outcome = _match_in_child(
        text, paths, cap, lambda path: read_inside(path, workspace)
    )
    results: list[str] = []
    for index, number, line in hits:
        filepath = paths[index]
        results.append(
            f"{workspace.display(filepath)}:{number}: {line.rstrip()}"
        )
    if outcome == "failed":
        return "Error: the search could not run (its matching process failed)"
    if outcome == "timeout":
        results.append(
            "... (search stopped: the pattern took too long on some line, as nested "
            "repetition like (a+)+ does, or the search ran past "
            f"{setting('search.timeout_seconds', SEARCH_TIMEOUT_SECONDS):g} s. "
            "Simplify the "
            "pattern, or narrow directory or file_pattern.)"
        )
        return "\n".join(results)
    if len(results) >= cap:
        results.append(f"... (results capped at {cap})")
    return "\n".join(results) if results else f"No matches for '{text}' in {directory}"


def _match_in_child(
    pattern: str, paths: list[Path], cap: int, read: Callable[[Path], str | None]
) -> tuple[list[tuple[int, int, str]], str]:
    """Match *pattern* against the lines of *paths* in a child process.

    The files are read here, with *read* (`read_inside`, which keeps the
    reading inside the workspace, GHSA-3pfj-322f-pvrm), and their text is
    handed to the child one file per line: the child opens nothing itself.
    A file *read* refuses is skipped.

    Returns the matches found, as ``(path index, line number, line)``, and
    how the search ended: ``"done"``, ``"timeout"`` (silent for
    `SEARCH_STALL_SECONDS` once started, or past `SEARCH_TIMEOUT_SECONDS`) or
    ``"failed"``.
    Matches found before a timeout are kept. The child is killed on every way
    out, a ctrl-c included.
    """
    job = json.dumps(
        {
            "pattern": pattern,
            "cap": cap,
            "every": _PROGRESS_LINES,
            "cpu": _child_cpu_seconds(),
        }
    )
    try:
        # -I: the child ignores PYTHON* variables, the user's site and the
        # current directory, so nothing in the workspace is imported. It also
        # ignores PYTHONUTF8, so UTF-8 mode is passed on as a flag. The job is
        # ASCII (`json.dumps` escapes the rest), whatever the child's encoding.
        utf8 = ["-X", "utf8"] if sys.flags.utf8_mode else []
        # On Windows the child starts suspended and is put in a job object
        # set to end what it holds when its handle closes, as background
        # commands are: AutoSE killed outright then takes the match with it,
        # which `RLIMIT_CPU` does on POSIX.
        flags = 0
        if sys.platform == "win32":
            flags = _Job.creation_flags()
        child = subprocess.Popen(  # noqa: S603 - our own interpreter and code
            [_interpreter(), "-I", *utf8, "-c", _MATCHER],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            env=child_environment(),  # DR-073: no AutoSE settings, no keys
            creationflags=flags,
        )
        held: Any = None
        if sys.platform == "win32":
            held = _Job.around(child)
    except OSError:
        return [], "failed"
    budget = setting("search.timeout_seconds", SEARCH_TIMEOUT_SECONDS)
    deadline = time.monotonic() + budget
    # Whole batches of lines, not one line each: a child that writes faster
    # than they are handed over would otherwise keep this thread so busy that
    # the caller hardly ran, and never got to its own check of the limit.
    received: queue.SimpleQueue[list[bytes] | None] = queue.SimpleQueue()
    overran = threading.Event()

    def pump() -> None:
        assert child.stdout is not None
        source = child.stdout.fileno()
        # The part of a line not ended yet, as the reads brought it: joined
        # only once its newline comes, so a long line costs what it holds.
        pending: list[bytes] = []
        while True:
            data = os.read(source, 65536)  # what is there, up to 64 KiB
            if not data:
                break
            if b"\n" not in data:
                pending.append(data)
            else:
                *lines, rest = b"".join([*pending, data]).split(b"\n")
                pending = [rest] if rest else []
                received.put(lines)
            if time.monotonic() >= deadline:
                # The limit holds here too, however busy the caller is.
                overran.set()
                child.kill()
                break
        received.put(None)

    def feed() -> None:
        # In its own thread, so a child that never reads cannot hold the
        # caller past the limits on a job larger than the pipe holds.
        assert child.stdin is not None
        try:
            child.stdin.write(job.encode("utf-8") + b"\n")
            for index, path in enumerate(paths):
                if overran.is_set() or child.poll() is not None:
                    break
                content = read(path)
                if content is None:
                    continue
                child.stdin.write(json.dumps([index, content]).encode("utf-8") + b"\n")
        except (OSError, ValueError):
            pass  # it exited, or was killed; its return code says how
        try:
            child.stdin.close()
        except OSError:
            pass

    reader = threading.Thread(target=pump, name="search_files", daemon=True)
    writer = threading.Thread(target=feed, name="search_files_job", daemon=True)
    hits: list[tuple[int, int, str]] = []
    outcome = "done"
    try:
        # Inside the `try`: a thread that cannot start still has the child
        # killed and waited for.
        reader.start()
        writer.start()
        started = False
        while outcome == "done":
            silence = (
                setting("search.stall_seconds", SEARCH_STALL_SECONDS)
                if started
                else setting("search.start_seconds", SEARCH_START_SECONDS)
            )
            left = deadline - time.monotonic()
            if left <= 0:
                outcome = "timeout"
                break
            try:
                batch = received.get(timeout=min(silence, left))
            except queue.Empty:
                outcome = "timeout"
                break
            if batch is None:
                if overran.is_set():
                    outcome = "timeout"
                break
            started = True
            for raw in batch:
                if raw.strip() == b".":
                    continue
                try:
                    index, number, line = json.loads(raw)
                except ValueError:
                    continue  # not a line the matcher writes; nothing to report
                hits.append((index, number, line))
                if time.monotonic() >= deadline:
                    outcome = "timeout"
                    break
    finally:
        if child.poll() is None:
            child.kill()
        child.wait()
        if held is not None:
            held.close()  # ends whatever is still in the job
        if reader.ident is not None:
            reader.join(timeout=5)
        if writer.ident is not None:
            writer.join(timeout=5)
        if child.stdout is not None and not reader.is_alive():
            child.stdout.close()
    if outcome == "done" and child.returncode != 0:
        outcome = "failed"
    return hits[:cap], outcome


def _interpreter() -> str:
    """The Python to run the matcher with.

    On Windows a virtual environment's `python.exe` is a launcher that starts
    the real interpreter as its own child, so killing it could leave the
    match running; the matcher uses the standard library only, so it runs on
    the base interpreter directly.
    """
    if os.name == "nt":
        return getattr(sys, "_base_executable", "") or sys.executable
    return sys.executable


def _search_candidates(
    root: Path, file_pattern: str, settings: SettingsFolder | None = None
) -> Iterator[Path]:
    """Files search_files reads: the file itself when given one, else a walk.

    Models often name the file they want searched as the directory. Walking a
    file yields nothing, so that used to report "No matches" for text that
    was there, and the model retried the same search indefinitely.
    """
    if root.is_file():
        yield root
        return
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [
            name
            for name in dirnames
            if name not in _SKIP_DIRECTORIES
            and not (settings and settings.is_folder(Path(dirpath) / name))
        ]
        for filename in sorted(filenames):
            if not _matches_name(filename, file_pattern):
                continue
            path = Path(dirpath) / filename
            if settings and _links_into(path, settings):
                continue
            yield path


def _links_into(path: Path, settings: SettingsFolder) -> bool:
    """Whether *path* is a link to a file in AutoSE's settings folder.

    The walk does not enter linked folders and skips the settings folder
    itself, so only a file that is a link can lead there
    (GHSA-j48c-cpmp-pwxc). A link that cannot be resolved (a loop) is left to
    the read, which skips it as before.
    """
    if not path.is_symlink():
        return False
    try:
        return settings.holds(path.resolve())
    except (OSError, RuntimeError):
        return False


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
    refusal = workspace.settings_refusal(target)
    if refusal:
        return refusal
    refusal = workspace.git_refusal(target)
    if refusal:
        return refusal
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
    before = _text_before(target)
    target.write_text(content, encoding="utf-8", newline="")
    wrote = f"Wrote {len(content.splitlines())} line(s) to {workspace.display(target)}"
    return wrote + python_problem(target, content) + dropped_definitions(target, before, content)


def _text_before(target: Path) -> str:
    """What a Python file about to be replaced holds; "" when there is none to compare."""
    if target.suffix != ".py" or not target.is_file():
        return ""
    try:
        return target.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return ""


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
                root = workspace.root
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
