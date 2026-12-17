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
import shutil
import subprocess
from functools import lru_cache
from pathlib import Path

from ..settings import setting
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
#: runs (DR-025, amended). `diff.submodule=short` and
#: `status.submoduleSummary=false` keep git from starting a git inside a
#: submodule, where its own config (and its diff drivers) would apply.
_NO_PROGRAMS = (
    "-c", "core.fsmonitor=",
    "-c", "core.hooksPath=/dev/null",
    "-c", "diff.external=",
    "-c", "safe.bareRepository=explicit",
    "-c", "log.showSignature=false",
    "-c", "gpg.program=",
    "-c", "gpg.x509.program=",
    "-c", "gpg.ssh.program=",
    "-c", "diff.submodule=short",
    "-c", "status.submoduleSummary=false",
)

#: Subcommands that also take ``--no-ext-diff`` and ``--no-textconv``: a diff
#: driver or a textconv filter named in the config runs a program too.
_DIFFING = frozenset({"diff", "log", "show"})

#: Subcommands that also take ``--no-show-signature``.
_SIGNED = frozenset({"log", "show"})

#: Subcommands that also take ``--ignore-submodules=dirty``: a submodule's
#: content is not inspected, so no git runs in it with its own config.
_SUBMODULES = frozenset({"status", "diff"})

#: The only settings taken from the person's own git config (system and
#: global scopes), passed on the command line. Every other setting git reads
#: comes from that command line or the repository's own config: git is run
#: with ``GIT_CONFIG_NOSYSTEM=1``, ``GIT_CONFIG_GLOBAL`` set to the null
#: device and, for a git older than 2.32 that ignores that variable, ``HOME``
#: and ``XDG_CONFIG_HOME`` set to it as well. The global file is inside the
#: workspace whenever the workspace holds the home directory, and a filter
#: driver or a signing program named there would run. `safe.directory`
#: (which repositories owned by someone else git may open) names no program.
_CARRIED = ("safe.directory",)

#: Variables that switch git's trace output off: its targets can be named in
#: a config file, and a trace is a file git writes.
_NO_TRACE = {"GIT_TRACE2": "0", "GIT_TRACE2_EVENT": "0", "GIT_TRACE2_PERF": "0"}


def _harden(arguments: tuple[str, ...] | list[str]) -> list[str]:
    """*arguments* (git's, after ``git --no-pager``) with every program a
    repository's config could have git run switched off: ``-c`` settings
    first, and after the subcommand (the first argument that is not an
    option) ``--no-ext-diff --no-textconv`` for a diffing one,
    ``--no-show-signature`` for ``log`` and ``show``, and
    ``--ignore-submodules=dirty`` for ``status`` and ``diff``."""
    args = list(arguments)
    at = next((k for k, value in enumerate(args) if not value.startswith("-")), len(args))
    if at < len(args):
        sub = args[at]
        switches: list[str] = []
        if sub in _DIFFING:
            switches += ["--no-ext-diff", "--no-textconv"]
        if sub in _SIGNED:
            switches.append("--no-show-signature")
        if sub in _SUBMODULES:
            switches.append("--ignore-submodules=dirty")
        args[at + 1 : at + 1] = switches
    return [*_NO_PROGRAMS, *args]


def _bare_at(root: Path) -> bool:
    """Whether git could open *root* itself as a repository: it has no
    ``.git``, and has ``HEAD`` and either ``refs`` or ``commondir``.

    git's own test (``is_git_directory``) asks for ``HEAD``, and ``objects``
    and ``refs`` either here or in the folder ``commondir`` names; ``objects``
    can also come from ``GIT_OBJECT_DIRECTORY``. Those are files the edit
    tools can write, so their ``config`` would be one the agent wrote.
    ``safe.bareRepository=explicit`` stops git from opening it; this check
    stops it on a git older than 2.38 too, which ignores that setting. It is
    broader than git's test, so a folder git would not open may be refused
    as well."""
    try:
        if os.path.lexists(root / ".git"):
            return False
        return os.path.lexists(root / "HEAD") and (
            os.path.lexists(root / "refs") or os.path.lexists(root / "commondir")
        )
    except OSError:
        return True


def _inside(path: Path, root: Path) -> bool:
    return path == root or root in path.parents


def _carried(root: Path, git: str) -> list[str]:
    """``-c`` arguments for the :data:`_CARRIED` settings in the person's
    system and global git config files, leaving out any file inside the
    workspace (the agent could have written it). A leading ``~`` is
    expanded here, since git runs with ``HOME`` unset to a real folder."""
    environment = child_environment()
    real_root = Path(os.path.realpath(root))
    sources: list[tuple[str, ...]] = []
    if environment.get("GIT_CONFIG_NOSYSTEM", "") in ("", "0", "false"):
        sources.append(("--system",))
    home = environment.get("HOME") or os.path.expanduser("~")
    if environment.get("GIT_CONFIG_GLOBAL"):
        globals_ = [environment["GIT_CONFIG_GLOBAL"]]
    else:
        xdg = environment.get("XDG_CONFIG_HOME") or os.path.join(home, ".config")
        globals_ = [os.path.join(xdg, "git", "config"), os.path.join(home, ".gitconfig")]
    for name in globals_:
        real = Path(os.path.realpath(name))
        if not _inside(real, real_root) and real.is_file():
            sources.append(("--file", str(real)))
    stamp = []
    for source in sources:
        try:
            info = os.stat(source[1]) if len(source) > 1 else None
        except OSError:
            info = None
        stamp.append((info.st_mtime_ns, info.st_size) if info else None)
    out: list[str] = []
    for origin, value in _read_carried(git, tuple(sources), tuple(stamp)):
        if _inside(Path(os.path.realpath(origin)), real_root):
            continue
        name, _, setting = value.partition("=")
        if setting == "~" or setting.startswith("~/"):
            setting = home + setting[1:]
        out += ["-c", f"{name}={setting}"]
    return out


@lru_cache(maxsize=16)
def _read_carried(
    git: str, sources: tuple[tuple[str, ...], ...], stamp: tuple[object, ...]
) -> tuple[tuple[str, str], ...]:
    """``(file, name=value)`` for each :data:`_CARRIED` value in *sources*
    (``--system``, or ``--file`` and a path), in git's order; *stamp* only
    names the cache entry. Only those files are read, with no includes, no
    trace output, and from the file system's root rather than the
    workspace; the file each value came from is reported, so a system file
    inside the workspace can be left out too."""
    found: list[tuple[str, str]] = []
    for source in sources:
        for name in _CARRIED:
            try:
                completed = subprocess.run(  # noqa: S603 - fixed argv, shell=False
                    [
                        git,
                        "config",
                        "--no-includes",
                        "--show-origin",
                        "-z",
                        *source,
                        "--get-all",
                        name,
                    ],
                    cwd=os.path.abspath(os.sep),
                    capture_output=True,
                    text=True,
                    timeout=setting("git.timeout_seconds", GIT_TIMEOUT_SECONDS),
                    env=_reading_environment(),
                    check=False,
                )
            except (OSError, subprocess.TimeoutExpired):
                continue
            if completed.returncode != 0:
                continue
            fields = completed.stdout.split("\0")
            for origin, value in zip(fields[0::2], fields[1::2], strict=False):
                if origin.startswith("file:"):
                    found.append((origin[len("file:"):], f"{name}={value}"))
    return tuple(found)


def _reading_environment() -> dict[str, str]:
    """The environment `_read_carried` reads a config file in: the stripped
    copy (DR-073) with no trace output and no global config, and the system
    file left to the ``--system`` option."""
    environment = {
        **child_environment(),
        **_NO_TRACE,
        "GIT_CONFIG_GLOBAL": os.devnull,
        "HOME": os.devnull,
        "XDG_CONFIG_HOME": os.devnull,
    }
    environment.pop("GIT_CONFIG_NOSYSTEM", None)
    return environment


def _git_program(root: Path) -> str | None:
    """The git to run: the first on ``PATH`` outside the workspace.

    ``PATH`` can lead into the workspace (a project environment's ``bin``,
    ``~/.local/bin`` when the workspace holds the home directory), where the
    agent could overwrite a ``git`` that keeps its mode. Relative entries are
    skipped too: git would resolve them against the workspace."""
    real_root = Path(os.path.realpath(root))
    for folder in _outside_path(child_environment().get("PATH", os.defpath), real_root):
        candidate = shutil.which("git", path=folder)
        if candidate and not _inside(Path(os.path.realpath(candidate)), real_root):
            return candidate
    return None


def _outside_path(path: str, real_root: Path) -> list[str]:
    """The absolute entries of *path* that are not inside *real_root*."""
    return [
        entry
        for entry in path.split(os.pathsep)
        if os.path.isabs(entry) and not _inside(Path(os.path.realpath(entry)), real_root)
    ]


def _git_environment(root: Path) -> dict[str, str]:
    """The environment every git call gets (DR-073, DR-025)."""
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
    # No system and no global config (`_CARRIED`).
    environment["GIT_CONFIG_NOSYSTEM"] = "1"
    environment["GIT_CONFIG_GLOBAL"] = os.devnull
    environment["HOME"] = os.devnull
    environment["XDG_CONFIG_HOME"] = os.devnull
    # A partial clone fetches a missing object on demand, through the
    # remote's transport programs; an inspection fetches nothing (git 2.44+).
    environment["GIT_NO_LAZY_FETCH"] = "1"
    # A program git starts by name (a filter the person configured) is not
    # looked up in the workspace either (`_git_program`).
    if "PATH" in environment:
        environment["PATH"] = os.pathsep.join(
            _outside_path(environment["PATH"], Path(os.path.realpath(root)))
        )
    return environment


def _invoke(root, argv: list[str], environment: dict[str, str]) -> tuple[bool, str]:
    # In the sandbox too (DR-086): a repository's own config and hooks can
    # name a program git runs (`core.fsmonitor`), and the workspace's `.git`
    # is where a sandboxed command can write.
    timeout_seconds = setting("git.timeout_seconds", GIT_TIMEOUT_SECONDS)
    boxed = sandbox.wrap(argv, root=Path(root))
    try:
        completed = subprocess.run(  # noqa: S603 - fixed argv, shell=False
            boxed or argv,
            cwd=str(root),
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            env=environment,
            check=False,
            start_new_session=boxed is not None,
        )
    except FileNotFoundError:
        return (False, "Error: git is not installed or not on PATH.")
    except subprocess.TimeoutExpired:
        waited = timeout_seconds
        return (False, f"Error: git timed out after {waited:.0f} seconds.")
    except OSError as exc:
        return (False, f"Error: could not run git: {exc}")

    if completed.returncode != 0:
        stderr = (completed.stderr or "").strip()
        return (False, stderr or f"git exited {completed.returncode}")
    return (True, completed.stdout)


def _config_files(listing: str) -> list[str]:
    """The files named in ``git config --list --show-origin -z`` output."""
    fields = listing.split("\0")
    return [origin[len("file:"):] for origin in fields[0::2] if origin.startswith("file:")]


def _filter_pins(listing: str) -> list[str]:
    """``-c`` arguments that switch off every filter driver named in
    ``git config --list -z`` output.

    A filter is the person's (in the repository's own config), but the agent
    chooses which files use it (``.gitattributes``) and git runs it in the
    work tree, where a relative script, or ``python -m`` (`nbstripout`), loads
    code the agent wrote. With no clean, smudge or process command and
    ``required=false``, git compares a file's own bytes."""
    return [
        argument
        for name in _filter_names(listing)
        for setting in ("clean=", "smudge=", "process=", "required=false")
        for argument in ("-c", f"filter.{name}.{setting}")
    ]


def _filter_names(listing: str) -> list[str]:
    """The filter drivers named in ``git config --list -z`` output."""
    names: list[str] = []
    for entry in listing.split("\0")[1::2]:
        key = entry.split("\n", 1)[0]
        if key.startswith("filter.") and key.count(".") >= 2:
            name = key[len("filter.") : key.rindex(".")]
            if name not in names:
                names.append(name)
    return names


def _workspace_config(root: Path, files: list[str]) -> str | None:
    """The first of *files* (as git names them, relative to *root*) that is
    in the workspace but not in git's own folder, which the edit tools could
    have written: an ``include.path`` that names a tracked file, say."""
    real_root = Path(os.path.realpath(root))
    workspace = Workspace(real_root)
    for name in files:
        path = Path(os.path.realpath(Path(root) / name))
        if _inside(path, real_root) and not workspace.git_refusal(path):
            return workspace.display(path)
    return None


def run_git(root, *arguments: str) -> tuple[bool, str]:
    """Run one git subcommand under *root*. Returns ``(ok, output_or_message)``.

    An argv list with ``shell=False``, always — every caller in this codebase
    passes at least one value that ultimately came from a model, and a shell
    would make that a command-injection surface rather than an argument.

    A tuple rather than a raised exception because a git failure is usually
    information: "this is not a repository" is an answer.

    Before the call, git lists the config files it would read (with their
    includes); if one is a file in the workspace outside git's own folder,
    the call is refused (DR-025, amended).
    """
    environment = _git_environment(Path(root))
    # `git` is resolved from PATH, so AutoSE uses the same git the user does
    # (their version), but never one inside the workspace (`_git_program`).
    # The config it reads is not all theirs, though: only the repository's
    # own and the command line below (`_CARRIED`).
    unconfined = sandbox.refusal()
    if unconfined:
        return (False, unconfined)
    if _bare_at(Path(root)):
        return (
            False,
            "fatal: not a git repository: the workspace's top folder is laid out as a "
            "bare repository (HEAD, refs), which AutoSE does not open",
        )
    git = _git_program(Path(root))
    if git is None:
        return (
            False,
            "Error: git is not installed, or is found only inside the workspace, which "
            "AutoSE does not run it from.",
        )
    # The carried settings first: they name no program, and none is one of
    # the settings `_harden` pins.
    prefix = [git, "--no-pager", *_carried(Path(root), git)]
    ok, listing = _invoke(
        root, [*prefix, *_harden(("config", "--list", "--show-origin", "--includes", "-z"))],
        environment,
    )
    if not ok:
        return (False, listing)
    written = _workspace_config(Path(root), _config_files(listing))
    if written:
        return (
            False,
            f"Error: git's config here includes {written}, a file in the workspace outside "
            "git's own folder; the git tools do not run with config the agent could have "
            "written. Use run_command, which the person approves.",
        )
    if any("=" in name for name in _filter_names(listing)):
        # `-c filter.a=b.clean=` would set `filter.a` to `b.clean=`: such a
        # filter cannot be switched off on the command line.
        return (
            False,
            "Error: git's config here names a filter driver with '=' in its name, which "
            "the git tools cannot switch off. Use run_command, which the person approves.",
        )
    return _invoke(root, [*prefix, *_filter_pins(listing), *_harden(arguments)], environment)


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
