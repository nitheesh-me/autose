"""Read-only git inspection handlers (DR-025).

`git status`, `git diff` and `git log` are how an agent finds out what state
the working tree is actually in — the single most common reason a stage
reached for `run_command` and interrupted the user for approval. DR-012 gates
`run_command` because it runs *arbitrary* shell; these three run one fixed,
read-only subcommand each, so they are ordinary read-only tools and are not
gated.

Three properties make that claim hold rather than merely sound plausible:

* **No shell.** Every invocation is an argv list passed to ``subprocess.run``
  with ``shell=False``, so nothing in a model-supplied value can be a command
  substitution, a pipe, or a second command.
* **No model-supplied flags.** The only free-text argument any handler takes
  is a path, and it is resolved through :class:`Workspace` and placed after a
  ``--`` separator, so ``--upload-pack=…`` reaches git as a pathspec that does
  not match rather than as an option. Every pathspec is literal
  (``--literal-pathspecs``): ``:/x`` and ``:(top)x`` would otherwise name a
  file from the top of a repository the workspace is only a part of.
* **Only the workspace.** When the workspace is a directory inside a larger
  repository, a call without a path is limited to it (``-- .``), so status,
  diff and log do not show the files around it.
* **No config from the workspace.** git reads only AutoSE's own command line
  and the config of a repository whose git folder the edit tools refuse, and
  every program that config could name is switched off
  (:mod:`logic.common.repository`, DR-025 amended).
* **No revisions.** None of these handlers accepts a revision or a range.
  A revision is a place an option can hide (``--output=…`` behind a ``git
  log`` alias), and the questions the tier actually needs answered — what
  changed, what is uncommitted, what happened recently — are answerable
  without one.

Anything beyond these three subcommands stays with `run_command`, where a
human reads the exact command first.
"""

from __future__ import annotations

import os
from pathlib import Path

from ...errors import WorkspaceEscapeError
from ...settings import DEFAULT, Default, setting
from ..repository import GIT_TIMEOUT_SECONDS, run_git
from ..workspace import SettingsFolder, Workspace

__all__ = [
    "git_status",
    "git_diff",
    "git_log",
    "GIT_TIMEOUT_SECONDS",
    "GIT_LOG_DEFAULT_COUNT",
    "GIT_LOG_MAX_COUNT",
]

GIT_LOG_DEFAULT_COUNT = 15
GIT_LOG_MAX_COUNT = 100

#: What a handler returns when the workspace is not a repository. Phrased as
#: information rather than failure: plenty of workspaces legitimately are not
#: git repositories, and a stage should move on rather than retry.
_NOT_A_REPOSITORY = (
    "Not a git repository: this workspace has no git history to inspect. "
    "Answer from the files themselves."
)


def git_status(*, workspace: Workspace) -> str:
    """Report the branch and every uncommitted change, porcelain-formatted."""
    ok, output = _git(workspace, "status", "--porcelain=v1", "--branch", *_scope(workspace))
    if not ok:
        return output
    if not output.strip():
        return "Working tree clean, and no branch information reported."
    return _annotate_status(output)


def git_diff(
    path: str = "",
    staged: bool = False,
    *,
    workspace: Workspace,
) -> str:
    """Show uncommitted changes as a unified diff, optionally for one path."""
    arguments = ["diff"]
    if _truthy(staged):
        arguments.append("--staged")
    pathspec = _pathspec(path, workspace)
    if isinstance(pathspec, str):
        return pathspec
    ok, output = _git(workspace, *arguments, *pathspec)
    if not ok:
        return output
    output = _without_settings(output, workspace, tuple(arguments), pathspec)
    if not output.strip():
        scope = f" in {path}" if path else ""
        state = "staged" if _truthy(staged) else "unstaged"
        return f"No {state} changes{scope}."
    return output


def git_log(
    max_count: int | Default = DEFAULT,
    path: str = "",
    *,
    workspace: Workspace,
) -> str:
    """List recent commits — hash, relative date, author, subject."""
    max_count = setting("git_log.default_count", GIT_LOG_DEFAULT_COUNT, max_count)
    try:
        count = int(max_count)
    except (TypeError, ValueError):
        return f"Error: max_count must be an integer, got {max_count!r}"
    count = max(1, min(count, setting("git_log.max_count", GIT_LOG_MAX_COUNT)))

    pathspec = _pathspec(path, workspace)
    if isinstance(pathspec, str):
        return pathspec
    ok, output = _git(
        workspace,
        "log",
        f"--max-count={count}",
        "--date=short",
        "--pretty=format:%h  %ad  %an  %s",
        *pathspec,
    )
    if not ok:
        return output
    if not output.strip():
        scope = f" touching {path}" if path else ""
        return f"No commits{scope}."
    return output


# -- internals ---------------------------------------------------------------


def _pathspec(path: str, workspace: Workspace) -> list[str] | str:
    """Render *path* as a ``-- <relative path>`` pathspec, or explain why not.

    The separator is what makes this safe: after ``--`` git treats the value
    as a path even when it begins with a dash, so a model-supplied string can
    never become an option. Resolving through the workspace first keeps it
    from naming a file outside the root, and ``_git`` makes git read it
    literally, so pathspec magic (``:/``) cannot name one either. No path is
    the whole workspace (`_scope`). A path in AutoSE's settings folder is
    refused (GHSA-j48c-cpmp-pwxc).
    """
    if not path:
        return _scope(workspace)
    try:
        resolved = workspace.resolve(path)
    except WorkspaceEscapeError as exc:
        return f"Error: {exc}"
    refusal = workspace.settings_refusal(resolved, reading=True)
    if refusal:
        return refusal
    return ["--", workspace.display(resolved)]


def _scope(workspace: Workspace) -> list[str]:
    """Nothing at a repository's top, else ``-- .`` (the workspace only).

    At a repository's top nothing is added, so its log keeps the commits a
    pathspec would simplify away (merges, commits that change no file). If
    git cannot say where the workspace is, the call is limited to it anyway:
    a workspace that is no repository gets its own message from the call.
    """
    ok, prefix = run_git(workspace.root, "rev-parse", "--show-prefix")
    return [] if ok and not prefix.strip() else ["--", "."]


def _without_settings(
    output: str, workspace: Workspace, arguments: tuple[str, ...], pathspec: list[str]
) -> str:
    """*output*, a diff, with no file in AutoSE's settings folder in it.

    A repository that tracks the folder (dotfiles at the home directory, the
    workspace at or below it) would otherwise show `allowances.json`, the key
    that seals session rules included (GHSA-j48c-cpmp-pwxc). When such a
    repository holds the workspace, the files the diff covers are listed
    (``--name-only -z``: raw paths, whatever their characters) and each is
    checked with :class:`SettingsFolder` (case, Unicode form, another name);
    if any is in the folder, the diff is made again over the others only.
    """
    settings = SettingsFolder.find()
    if settings.path is None or not _repository_may_hold(settings.path, workspace.root):
        return output
    ok, top_text = run_git(workspace.root, "rev-parse", "--show-toplevel")
    if not ok or not top_text.strip():
        return output
    top = Path(top_text.strip())
    ok, listed = _git(workspace, *arguments, "--name-only", "-z", *pathspec)
    if not ok:
        return "Error: could not check which files the diff covers."
    names = [name for name in listed.split("\0") if name]
    # A listed name may be a submodule that holds the folder: with
    # `diff.submodule=diff` its files are shown inline under that one name.
    hidden = [
        name
        for name in names
        if settings.holds(top / name) or _within_folded(settings.path, top / name)
    ]
    if not hidden:
        return output
    shown = [os.path.relpath(top / name, workspace.root) for name in names if name not in hidden]
    note = "(changes in AutoSE's own settings folder are not shown)\n"
    if not shown:
        return note
    if len(shown) > _MAX_REDONE_PATHS:
        return (
            "Error: this diff covers AutoSE's own settings folder and too many other "
            "files to show without it; name a path."
        )
    ok, rest = _git(
        workspace,
        *arguments,
        "--submodule=short",
        "--no-renames",
        "--",
        *shown,
    )
    if not ok:
        return rest
    return rest.rstrip("\n") + "\n\n" + note


#: More paths than this are not passed back to git on one command line.
_MAX_REDONE_PATHS = 2000


def _within_folded(inner: Path, outer: Path) -> bool:
    """Whether *inner* is *outer* or inside it, compared across case."""
    a = str(inner).casefold().rstrip("/") + "/"
    b = str(outer).casefold().rstrip("/") + "/"
    return a.startswith(b)


def _repository_may_hold(folder: Path, root: Path) -> bool:
    """Whether a repository holding *root* could hold *folder*: some folder
    above both (matched by device and inode) has a ``.git``."""
    around: set[tuple[int, int]] = set()
    for place in (root, *root.parents):
        try:
            info = place.stat()
        except OSError:
            continue
        around.add((info.st_dev, info.st_ino))
    for place in folder.parents:
        try:
            info = place.stat()
        except OSError:
            continue
        if (info.st_dev, info.st_ino) in around and (place / ".git").exists():
            return True
    return False


def _git(workspace: Workspace, *arguments: str) -> tuple[bool, str]:
    """Run one read-only git subcommand, translating failures for a model.

    Shares its runner with :mod:`logic.common.repository` so the hardening —
    no shell, no index lock, no pager, no credential prompt — is defined once
    and cannot drift between AutoSE's own git calls and the model-facing ones.
    """
    ok, output = run_git(workspace.root, "--literal-pathspecs", *arguments)
    if ok:
        return (True, output)
    if "not a git repository" in output.lower():
        return (False, _NOT_A_REPOSITORY)
    if output.startswith("Error:"):
        return (False, output)
    return (False, f"Error: git failed: {output or 'no detail'}")


def _annotate_status(output: str) -> str:
    """Expand porcelain status codes into words, keeping the codes visible.

    The two-letter codes are precise but easy for a small model to misread —
    ` M` and `M ` mean opposite things about the index. Naming both columns
    costs one line each and removes the guess.
    """
    lines: list[str] = []
    for line in output.splitlines():
        if line.startswith("##"):
            lines.append(f"On branch {line[2:].strip()}")
            continue
        if len(line) < 3:
            continue
        index, worktree, name = line[0], line[1], line[3:]
        parts = []
        if index != " " and index != "?":
            parts.append(f"staged {_CODES.get(index, index)}")
        if worktree != " " and worktree != "?":
            parts.append(f"unstaged {_CODES.get(worktree, worktree)}")
        if index == "?" or worktree == "?":
            parts.append("untracked")
        lines.append(f"  {line[:2]}  {name}  ({', '.join(parts) or 'unchanged'})")
    return "\n".join(lines)


_CODES = {
    "M": "modified",
    "A": "added",
    "D": "deleted",
    "R": "renamed",
    "C": "copied",
    "U": "unmerged",
    "T": "type changed",
}


def _truthy(value: object) -> bool:
    """Coerce a model-supplied boolean, which arrives as a string often enough."""
    if isinstance(value, str):
        return value.strip().lower() in {"true", "1", "yes"}
    return bool(value)
