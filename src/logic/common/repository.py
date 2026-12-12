"""Repository facts `logic` needs for itself, not for a model.

The read-only git *tools* (DR-025) answer a model's questions and are shaped
for a model to read. This module answers AutoSE's own questions, and they are
different ones: what revision is checked out, what branch, and — the load
bearing one — is a given revision an ancestor of the current checkout.

That last question is what lets anything scoped to a revision stay safe
across branches: what holds on a feature branch is not necessarily true on
`main`, and reachability is the check that turns "somewhere in this
repository" into "somewhere this checkout actually descends from".

Everything here degrades to "unknown" rather than raising. A workspace that is
not a repository is an ordinary case for a local-first tool, and it must cost
a caller nothing more than a ``None``.
"""

from __future__ import annotations

import os
import subprocess
from functools import lru_cache
from pathlib import Path

from . import sandbox
from .environment import child_environment
from .workspace import Workspace

__all__ = [
    "run_git",
    "head_revision",
    "current_branch",
    "is_ancestor",
    "is_repository",
    "GIT_TIMEOUT_SECONDS",
]

#: Wall-clock ceiling for one git invocation. Generous enough for a large
#: repository's diff, short enough that a hung git does not hang a stage.
GIT_TIMEOUT_SECONDS = 30.0

#: Configuration that would make a read-only git call run a program, switched
#: off on every call AutoSE makes: `core.fsmonitor` runs on `status` and
#: `diff`, a hook on some subcommands, `diff.external` on `diff` and `log -p`,
#: and a signature check (`log.showSignature`) runs the `gpg.*program` named.
#: `safe.bareRepository=explicit` (git 2.38+) keeps git from opening the
#: workspace's top folder as a bare repository, whose `config` the edit tools
#: could write: only a `.git` the edit tools refuse is found. A repository's
#: config names these programs, and nothing the agent did may decide what
#: runs (DR-025, amended).
_NO_PROGRAMS = (
    "-c", "core.fsmonitor=",
    "-c", "core.hooksPath=/dev/null",
    "-c", "diff.external=",
    "-c", "safe.bareRepository=explicit",
    "-c", "log.showSignature=false",
    "-c", "gpg.program=",
    "-c", "gpg.x509.program=",
    "-c", "gpg.ssh.program=",
)

#: Subcommands that also take ``--no-ext-diff`` and ``--no-textconv``: a diff
#: driver or a textconv filter named in the config runs a program too.
_DIFFING = frozenset({"diff", "log", "show"})

#: Subcommands that also take ``--no-show-signature``.
_SIGNED = frozenset({"log", "show"})

#: The only settings taken from the person's own git config (system and
#: global scopes), passed on the command line. Every other setting git reads
#: comes from that command line or the repository's own config file: git is
#: run with ``GIT_CONFIG_NOSYSTEM=1`` and ``GIT_CONFIG_GLOBAL`` set to the null
#: device, because the global file is inside the workspace whenever the
#: workspace holds the home directory, and a filter driver or a signing
#: program named there would run. `safe.directory` (which repositories owned by
#: someone else git may open) names no program.
_CARRIED = ("safe.directory",)

#: What the top folder of a bare repository holds; git opens a folder with all
#: three as a repository when it has no `.git` of its own.
_BARE_LAYOUT = ("HEAD", "objects", "refs")


def _harden(arguments: tuple[str, ...] | list[str]) -> list[str]:
    """*arguments* (git's, after ``git --no-pager``) with every program a
    repository's config could have git run switched off: ``-c`` settings
    first, and ``--no-ext-diff --no-textconv`` right after a diffing
    subcommand (the first argument that is not an option), then
    ``--no-show-signature`` after ``log`` and ``show``."""
    args = list(arguments)
    at = next((k for k, value in enumerate(args) if not value.startswith("-")), len(args))
    if at < len(args) and args[at] in _DIFFING:
        switches = ["--no-ext-diff", "--no-textconv"]
        if args[at] in _SIGNED:
            switches.append("--no-show-signature")
        args[at + 1 : at + 1] = switches
    return [*_NO_PROGRAMS, *args]


def _bare_at(root: Path) -> bool:
    """Whether git could open *root* itself as a bare repository: it has no
    ``.git`` and does have ``HEAD``, ``objects`` and ``refs``.

    Those are files the edit tools can write, so their ``config`` would be
    one the agent wrote. ``safe.bareRepository=explicit`` stops git from
    opening it; this check stops it on a git older than 2.38 too, which
    ignores that setting. Broader than git's own test, so a folder git would
    not open may be refused as well."""
    try:
        if os.path.lexists(root / ".git"):
            return False
        return all(os.path.lexists(root / name) for name in _BARE_LAYOUT)
    except OSError:
        return True


def _carried(root: Path) -> list[str]:
    """``-c`` arguments for the :data:`_CARRIED` settings in the person's
    system and global git config, read once for each set of the variables
    that decide which files those are."""
    environment = child_environment()
    key = tuple(
        (name, environment.get(name))
        for name in ("HOME", "XDG_CONFIG_HOME", "GIT_CONFIG_GLOBAL", "GIT_CONFIG_SYSTEM",
                     "GIT_CONFIG_NOSYSTEM", "PATH")
    )
    return [argument for value in _read_carried(key, str(root)) for argument in ("-c", value)]


@lru_cache(maxsize=16)
def _read_carried(key: tuple[tuple[str, str | None], ...], root: str) -> tuple[str, ...]:
    """``name=value`` for each :data:`_CARRIED` value set in the system or
    global scope, in git's order (*key* only names the cache entry). Reading
    config runs no program."""
    found: list[str] = []
    for name in _CARRIED:
        try:
            completed = subprocess.run(  # noqa: S603 - fixed argv, shell=False
                ["git", "config", "--show-scope", "--get-all", name],  # noqa: S607
                cwd=root,
                capture_output=True,
                text=True,
                timeout=GIT_TIMEOUT_SECONDS,
                env=child_environment(),
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired):
            continue
        if completed.returncode != 0:
            continue
        for line in completed.stdout.splitlines():
            scope, _, value = line.partition("\t")
            if scope in ("system", "global"):
                found.append(f"{name}={value}")
    return tuple(found)


def run_git(root, *arguments: str) -> tuple[bool, str]:
    """Run one git subcommand under *root*. Returns ``(ok, output_or_message)``.

    An argv list with ``shell=False``, always — every caller in this codebase
    passes at least one value that ultimately came from a model, and a shell
    would make that a command-injection surface rather than an argument.

    A tuple rather than a raised exception because a git failure is usually
    information: "this is not a repository" is an answer.
    """
    # AutoSE's own settings are not git's, and a hook git runs is a child too
    # (DR-073). GIT_* below is added on top of that stripped copy.
    environment = child_environment()
    # Never take the index lock: an inspection must not block, or be blocked
    # by, a git command the user is running in another terminal.
    environment["GIT_OPTIONAL_LOCKS"] = "0"
    # A pager attached to a captured pipe hangs, and --no-pager alone is not
    # enough when a repository configures `core.pager` with a forced flag.
    environment["GIT_PAGER"] = "cat"
    environment["GIT_TERMINAL_PROMPT"] = "0"
    # S607: `git` is resolved from PATH deliberately. AutoSE must use
    # the same git the user does — their version — and pinning an absolute
    # path would break every environment that installs it somewhere else.
    # The config it reads is not all theirs, though: only the repository's
    # own file and the command line below (`_CARRIED`).
    unconfined = sandbox.refusal()
    if unconfined:
        return (False, unconfined)
    if _bare_at(Path(root)):
        return (
            False,
            "fatal: not a git repository: the workspace's top folder is laid out as a "
            "bare repository (HEAD, objects, refs), which AutoSE does not open",
        )
    carried = _carried(Path(root))
    environment["GIT_CONFIG_NOSYSTEM"] = "1"
    environment["GIT_CONFIG_GLOBAL"] = os.devnull
    # The carried settings first: they name no program, and none is one of
    # the settings `_harden` pins.
    argv = ["git", "--no-pager", *carried, *_harden(arguments)]
    # In the sandbox too (DR-086): a repository's own config and hooks can
    # name a program git runs (`core.fsmonitor`), and the workspace's `.git`
    # is where a sandboxed command can write.
    boxed = sandbox.wrap(argv, root=Path(root))

    try:
        completed = subprocess.run(  # noqa: S603 - fixed argv, shell=False
            boxed or argv,
            cwd=str(root),
            capture_output=True,
            text=True,
            timeout=GIT_TIMEOUT_SECONDS,
            env=environment,
            check=False,
            start_new_session=boxed is not None,
        )
    except FileNotFoundError:
        return (False, "Error: git is not installed or not on PATH.")
    except subprocess.TimeoutExpired:
        return (False, f"Error: git timed out after {GIT_TIMEOUT_SECONDS:.0f} seconds.")
    except OSError as exc:
        return (False, f"Error: could not run git: {exc}")

    if completed.returncode != 0:
        stderr = (completed.stderr or "").strip()
        return (False, stderr or f"git exited {completed.returncode}")
    return (True, completed.stdout)


def is_repository(workspace: Workspace) -> bool:
    ok, _ = run_git(workspace.root, "rev-parse", "--git-dir")
    return ok


def head_revision(workspace: Workspace) -> str | None:
    """The full commit hash of the current checkout, or ``None``.

    ``None`` covers both "not a repository" and "a repository with no commits
    yet" — neither is an error, and neither gives a revision to scope
    knowledge by.
    """
    ok, output = run_git(workspace.root, "rev-parse", "HEAD")
    revision = output.strip() if ok else ""
    return revision or None


def current_branch(workspace: Workspace) -> str | None:
    """The checked-out branch name, or ``None`` on a detached HEAD."""
    ok, output = run_git(workspace.root, "rev-parse", "--abbrev-ref", "HEAD")
    if not ok:
        return None
    name = output.strip()
    return None if name in ("", "HEAD") else name


def is_ancestor(workspace: Workspace, revision: str) -> bool:
    """Whether *revision* is reachable from the current checkout.

    Answers "could what was learned at that revision still be true here?".
    Deliberately strict: an unknown revision, an unreadable repository, or a
    workspace with no git at all all answer ``False``, because DR-004 requires
    an unreachable entry be treated as *stale for this session* rather than
    applied hopefully.
    """
    if not revision or not _looks_like_a_revision(revision):
        return False
    ok, _ = run_git(
        workspace.root, "merge-base", "--is-ancestor", revision, "HEAD"
    )
    return ok


@lru_cache(maxsize=256)
def _looks_like_a_revision(value: str) -> bool:
    """Reject anything that is not a plain hex hash before it reaches git.

    A revision is the one place an option could hide in these calls, and every
    revision this module stores is one it generated itself from ``rev-parse``.
    Requiring hex costs nothing and removes the question.
    """
    return 4 <= len(value) <= 64 and all(
        character in "0123456789abcdefABCDEF" for character in value
    )
