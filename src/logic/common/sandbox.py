"""The OS-level sandbox for the commands AutoSE runs in a workspace (DR-086).

``refuse_escaping_command`` reads a command's text and refuses the shapes it
knows reach outside the workspace (DR-084). A reader of text cannot know every
shape: quoted paths, here-documents, globs that match ``..`` and option values
glued to their letter all passed it. This module confines what the process can
do instead, whatever the command looks like.

On Linux, with bubblewrap (``bwrap``) installed and unprivileged user
namespaces allowed, each command runs in a mount namespace built from
:func:`mount_table`:

* the whole file system read-only;
* the home directory replaced by an empty, throwaway directory, with the
  toolchains people install there (``~/.local/bin``, ``~/.pyenv``,
  ``~/.cargo/bin``, ``~/.nvm`` …) put back read-only, and package caches
  (``~/.cache/uv``, ``~/.cache/pip`` …) put back with a throwaway layer on
  top;
* ``/run`` (where the session bus, the SSH agent and the Docker socket live)
  replaced the same way, keeping only the DNS resolver's files;
* a fresh ``/tmp``, ``/var/tmp``, ``/dev`` and ``/proc``;
* the repository the workspace sits in, when it is above the workspace,
  read-only, so ``git`` still finds it;
* the workspace itself read-write, with its ``.git/config`` and ``.git/hooks``
  read-only, because a command written there runs the next time git does;
* known secret locations (``~/.ssh``, AutoSE's own config and credentials …)
  hidden last, so nothing above can show them again.

It also gets a PID namespace of its own (it sees and signals only its own
processes) and dies with AutoSE (``--die-with-parent``). The network is kept
unless the person's config says ``sandbox: {network: false}``. The environment
is the one every child gets (DR-073).

Where there is no backend (macOS, Windows, a kernel or policy without user
namespaces) the commands run as before, under the shell check alone, and the
start-up warnings say so once. ``sandbox: {mode: require}`` refuses to run
commands at all instead.

The settings are the person's: they are read from their own config file and
the environment, never from a workspace's ``.autose/config.yaml``, which the
commands being confined can write.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import threading
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path

from .environment import child_environment

__all__ = [
    "MODES",
    "Mount",
    "SandboxSettings",
    "SandboxStatus",
    "HOME_TOOLS",
    "HOME_SECRETS",
    "configure",
    "current_settings",
    "mount_table",
    "resolve_mount",
    "shell",
    "status",
    "table_for",
    "wrap",
    "refusal",
    "notice",
    "auto_approval_notice",
]

#: ``auto`` sandboxes when a backend works and falls back to the shell check
#: otherwise; ``require`` refuses to run a command without one; ``off`` never
#: sandboxes.
MODES = ("auto", "require", "off")

#: What a mount gives the path below it.
RO = "ro"  # the machine's file, read-only
RW = "rw"  # the machine's file, read-write: only the workspace
TMPFS = "tmpfs"  # an empty directory in memory, gone when the command ends
DEV = "dev"  # a minimal /dev: null, zero, random, urandom, tty, a fresh shm
PROC = "proc"  # /proc of the command's own PID namespace
HIDE = "hide"  # an empty, read-only stand-in: a file reads as empty
#: The machine's directory to read, with whatever is written over it kept in
#: memory and gone when the command ends: package caches.
OVERLAY = "overlay"

#: Under the home directory, what is shown again (read-only) after it is
#: replaced: where people install interpreters and toolchains, so `python3`,
#: `uv`, `cargo` or `node` from there still run. Nothing here holds keys; a
#: secret file that sits inside one of them is in :data:`HOME_SECRETS`.
HOME_TOOLS = (
    ".local/bin", ".local/lib", ".local/share/uv", ".local/share/pnpm", ".local/share/mise",
    ".pyenv", ".rbenv", ".nvm", ".volta", ".bun", ".deno", ".elan", ".ghcup", ".opam",
    ".juliaup", ".dotnet", ".cargo/bin", ".rustup", ".sdkman", ".asdf", "go/bin", ".nix-profile",
    "miniconda3", "anaconda3", "miniforge3", ".gitconfig", ".config/git",
)

#: Under the home directory, package caches: shown as they are, and written
#: to in a throwaway layer, so an install still finds what was downloaded
#: before and nothing a command adds reaches the next run outside the
#: sandbox. Caches that hold tokens (`~/.cache/huggingface`) are not here.
HOME_CACHES = (
    ".cache/uv", ".cache/pip", ".cache/pypoetry", ".cache/pre-commit", ".cache/yarn",
    ".cache/go-build", ".npm/_cacache", ".cargo/registry", ".cargo/git", "go/pkg/mod",
    ".m2/repository", ".gradle/caches",
)

#: Hidden wherever they are, even inside the workspace or a toolchain shown
#: again: keys, tokens and AutoSE's own credentials. The home directory being
#: empty already hides these when they are under it; this list is the second
#: line, for a workspace that contains the home directory and for files kept
#: inside a toolchain directory.
HOME_SECRETS = (
    ".ssh", ".gnupg", ".aws", ".azure", ".config/gcloud", ".kube", ".docker", ".netrc",
    ".git-credentials", ".config/git/credentials", ".npmrc", ".pypirc", ".cargo/credentials",
    ".local/share/uv/credentials",
    ".cargo/credentials.toml",
    ".config/gh", ".config/hub", ".password-store", ".local/share/keyrings", ".vault-token",
    ".config/autose",
)

#: Under ``/run``, what is shown again: the resolver ``/etc/resolv.conf``
#: points to on systemd machines, so names still resolve.
RUN_KEEP = ("/run/systemd/resolve",)


@dataclass(frozen=True)
class SandboxSettings:
    """The person's choice, from their own config file and the environment."""

    mode: str = "auto"
    network: bool = True
    #: More paths to show read-only (a toolchain somewhere else in the home
    #: directory), and more to hide (a secrets directory outside it).
    expose: tuple[str, ...] = ()
    hide: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.mode not in MODES:
            raise ValueError(f"sandbox.mode must be one of {', '.join(MODES)}, got {self.mode!r}")


@dataclass(frozen=True)
class Mount:
    """One entry of the mount table: what *path* and everything below it is."""

    kind: str
    path: str


@dataclass(frozen=True)
class SandboxStatus:
    """Whether commands run sandboxed here, and if not, why."""

    active: bool
    backend: str = ""
    reason: str = ""
    settings: SandboxSettings = field(default_factory=SandboxSettings)


_settings = SandboxSettings()
_lock = threading.Lock()
#: Probe results, by whether the network is unshared: a working bwrap, or why not.
_probed: dict[bool, tuple[str | None, str]] = {}


def configure(settings: SandboxSettings) -> None:
    """Use *settings* from now on, for every command this process runs."""
    global _settings
    with _lock:
        _settings = settings


def current_settings() -> SandboxSettings:
    with _lock:
        return _settings


# -- the policy -------------------------------------------------------------------------


def _under(path: str, base: str) -> bool:
    """Whether *path* is *base* or below it, by whole components."""
    if base == "/":
        return path.startswith("/")
    return path == base or path.startswith(base.rstrip("/") + "/")


def mount_table(
    root: str,
    *,
    homes: Sequence[str] = (),
    tools: Sequence[str] = (),
    caches: Sequence[str] = (),
    run_keep: Sequence[str] = (),
    shown: Sequence[str] = (),
    pinned: Sequence[str] = (),
    protected: Sequence[str] = (),
    hidden: Sequence[str] = (),
) -> list[Mount]:
    """The mounts a sandboxed command sees, in the order they are made.

    Every argument is an absolute, normalised path that exists, chosen by
    :func:`_policy_inputs`; this function only orders them. A later mount
    covers an earlier one on its own path and below, so what a path is, is
    decided by the last entry whose path is it or one of its parents
    (:func:`resolve_mount`). The workspace *root* is the only read-write
    entry: every other one is read-only, empty, or the command's own.
    """
    table = [Mount(RO, "/")]
    table += [Mount(TMPFS, home) for home in homes if home != "/"]
    table += [Mount(RO, path) for path in tools]
    table += [Mount(OVERLAY, path) for path in caches]
    table.append(Mount(TMPFS, "/run"))
    table += [Mount(RO, path) for path in run_keep]
    # Fresh, empty ones: mount points, not files AutoSE writes.
    table += [Mount(TMPFS, "/tmp"), Mount(TMPFS, "/var/tmp")]  # noqa: S108
    table += [Mount(DEV, "/dev"), Mount(PROC, "/proc")]
    table += [Mount(RO, path) for path in shown]
    table.append(Mount(RW, root))
    # Writable as before, but mount points of their own, which a command can
    # neither rename nor remove: `mv .git x && mkdir .git` would otherwise
    # leave the read-only `config` and `hooks` behind in `x`, and the new
    # `.git` writable.
    table += [Mount(RW, path) for path in pinned if _under(path, root)]
    table += [Mount(RO, path) for path in protected]
    table += [Mount(HIDE, path) for path in hidden]
    return table


def resolve_mount(table: Sequence[Mount], path: str) -> Mount | None:
    """The mount that decides what *path* is: the last one at it or above it."""
    found = None
    for mount in table:
        if _under(path, mount.path):
            found = mount
    return found


def _real(path: str | Path) -> str:
    """*path* absolute, normalised and with its links followed: where it is."""
    return os.path.realpath(os.path.abspath(str(path)))


@dataclass(frozen=True)
class _Inputs:
    homes: list[str]
    tools: list[str]
    caches: list[str]
    run_keep: list[str]
    shown: list[str]
    pinned: list[str]
    protected: list[str]
    hidden: list[str]


def _policy_inputs(
    root: str, settings: SandboxSettings, *, exists: Callable[[str], bool] = os.path.exists
) -> _Inputs:
    """:func:`mount_table`'s arguments for the workspace at *root* (real), on this machine.

    Paths are followed to where they really are, so a link (a home directory
    under ``/var/home``, ``~/.ssh`` pointing elsewhere) cannot leave the real
    place shown. Toolchains are the exception: they are shown at the path
    the home directory names, where programs look for them.
    """
    homes: list[str] = []
    # `$HOME`, where programs look, and the account's own home directory,
    # where its keys are: a `HOME` pointed elsewhere must not leave that one
    # in view.
    for given in (os.environ.get("HOME", ""), _account_home()):
        if given and os.path.isabs(given):
            home = _real(given)
            if home != "/" and exists(home) and home not in homes:
                homes.append(home)
    tools = [
        path for home in homes for name in HOME_TOOLS if exists(path := os.path.join(home, name))
    ]
    caches = [
        path for home in homes for name in HOME_CACHES
        if exists(path := os.path.join(home, name)) and os.path.isdir(path)
    ]
    secrets = [os.path.join(home, name) for home in homes for name in HOME_SECRETS]
    # git's credential store also reads `$XDG_CONFIG_HOME/git/credentials`, which
    # can lie outside the home directory (and so outside its stand-in).
    xdg = os.environ.get("XDG_CONFIG_HOME", "")
    if xdg and os.path.isabs(xdg):
        secrets.append(os.path.join(xdg, "git", "credentials"))
    # And uv's (`uv auth login`), kept in its data directory, which a toolchain
    # entry above shows: wherever the variables uv reads put it.
    for variable, below in (("UV_CREDENTIALS_DIR", ""), ("UV_DATA_DIR", "credentials"),
                            ("XDG_DATA_HOME", "uv/credentials")):
        place = os.environ.get(variable, "")
        if place and os.path.isabs(place):
            secrets.append(os.path.join(place, below) if below else place)
    from ..user_config import user_config_dir  # a leaf module; imported late to stay one

    secrets.append(str(user_config_dir()))
    secrets += [os.path.expanduser(path) for path in settings.hide]
    # A secret that holds the workspace is the person's choice of workspace:
    # hiding it would hide the workspace too.
    hidden = sorted(
        {_real(path) for path in secrets if exists(path)} - {"/"}
    )
    return _Inputs(
        homes=homes,
        tools=tools,
        caches=caches,
        run_keep=[_real(path) for path in RUN_KEEP if exists(path)],
        shown=_repository_mounts(root, homes, exists) + [
            path for path in (_real(os.path.expanduser(given)) for given in settings.expose)
            if exists(path) and path != "/"
        ],
        pinned=[
            git for git in (os.path.join(root, ".git"),)
            if os.path.isdir(git) and not os.path.islink(git)
        ],
        # A linked worktree's or submodule's `.git` is a file naming its
        # git directory: read-only, or a command could point it at one it made.
        # A `.git` that is a link gets nothing: a mount under it would be
        # made through the link, and bubblewrap refuses to.
        protected=[
            path for name in (".git", ".git/config", ".git/hooks")
            if not os.path.islink(os.path.join(root, ".git"))
            and exists(path := os.path.join(root, name)) and not os.path.islink(path)
            and (name != ".git" or os.path.isfile(path))
        ],
        hidden=[path for path in hidden if not _under(root, path)],
    )


def table_for(root: Path, settings: SandboxSettings | None = None) -> list[Mount]:
    """The mount table a command in the workspace at *root* runs under."""
    real = _real(root)
    found = _policy_inputs(real, settings or current_settings())
    return mount_table(
        real,
        homes=found.homes,
        tools=found.tools,
        caches=found.caches,
        run_keep=found.run_keep,
        shown=found.shown,
        pinned=found.pinned,
        protected=found.protected,
        hidden=found.hidden,
    )


def _account_home() -> str:
    """The home directory the account database names, whatever ``$HOME`` says."""
    try:
        import pwd

        return pwd.getpwuid(os.getuid()).pw_dir
    except (ImportError, KeyError, AttributeError):
        return ""


def _repository_mounts(root: str, homes: Sequence[str], exists: Callable[[str], bool]) -> list[str]:
    """What git needs from outside the workspace, shown read-only.

    * The working tree of a repository above *root*, so git finds it. It lies
      outside the workspace, where no sandboxed command can write, so a command
      cannot point this anywhere. Not when it holds the home directory (a
      dotfiles repository): that would show the whole home directory again.
    * When *root* is a linked worktree or a submodule (its ``.git`` is a file
      naming ``…/.git/worktrees/<name>`` or ``…/.git/modules/<name>``), that
      ``.git`` directory. The file is in the workspace, so a command can point
      it at another repository's ``.git``; that shows the other repository's
      history read-only, and nothing else.
    """
    found: list[str] = []
    marker = os.path.join(root, ".git")
    if os.path.isfile(marker) and not os.path.islink(marker):
        try:
            line = Path(marker).read_text(encoding="utf-8", errors="replace").strip()
        except OSError:
            line = ""
        if line.startswith("gitdir:"):
            target = _real(os.path.join(root, line.removeprefix("gitdir:").strip()))
            parts = target.split("/")
            for index in range(len(parts) - 2, 0, -1):
                if parts[index] == ".git" and parts[index + 1] in ("worktrees", "modules"):
                    git_dir = "/".join(parts[: index + 1])
                    if exists(git_dir) and not _under(root, git_dir):
                        found.append(git_dir)
                    break
    parent = os.path.dirname(root)
    while parent and parent != "/":
        if exists(os.path.join(parent, ".git")):
            if not any(_under(home, parent) for home in homes):
                found.append(parent)
            break
        parent = os.path.dirname(parent)
    return found


# -- the backend ------------------------------------------------------------------------


def _bwrap() -> str | None:
    if not sys.platform.startswith("linux"):
        return None
    return shutil.which("bwrap")


def _flags(table: Sequence[Mount], *, overlay: bool = True) -> list[str]:
    """bubblewrap's options for *table*. Without *overlay* (a bubblewrap before
    0.10, which has no overlay options), a package cache is shown read-only:
    an install then reads what was downloaded before and cannot add to it."""
    flags: list[str] = []
    for mount in table:
        if mount.kind == RO:
            flags += ["--ro-bind", mount.path, mount.path]
        elif mount.kind == RW:
            flags += ["--bind", mount.path, mount.path]
        elif mount.kind == TMPFS:
            flags += ["--tmpfs", mount.path]
        elif mount.kind == OVERLAY and overlay:
            flags += ["--overlay-src", mount.path, "--tmp-overlay", mount.path]
        elif mount.kind == OVERLAY:
            flags += ["--ro-bind", mount.path, mount.path]
        elif mount.kind == DEV:
            flags += ["--dev", mount.path]
        elif mount.kind == PROC:
            flags += ["--proc", mount.path]
        elif mount.kind == HIDE:
            if os.path.isdir(mount.path) and not os.path.islink(mount.path):
                flags += ["--tmpfs", mount.path, "--remount-ro", mount.path]
            else:
                flags += ["--ro-bind", "/dev/null", mount.path]
    return flags


def _command_flags(network: bool, *, die_with_parent: bool = True) -> list[str]:
    # A PID namespace: the command sees and signals only its own processes.
    # No new session (`--new-session`): the command stays in the process
    # group AutoSE signals to stop it (DR-062); it has no controlling
    # terminal to abuse, since AutoSE starts it in a session of its own.
    #
    # `--die-with-parent` ends the sandbox when AutoSE ends, however it ends,
    # and with it everything inside once the command itself exits: bubblewrap
    # exits with the command, and takes the sandbox with it. A background
    # command goes without it, because DR-062 lets what it started outlive
    # it (`./start.sh` that starts a server and exits) until it is stopped;
    # closing the session, `atexit` and AutoSE's SIGTERM/SIGHUP handling
    # stop those, as they stop every background command.
    flags = ["--unshare-pid", "--unshare-ipc", "--unshare-uts", "--unshare-cgroup-try"]
    if die_with_parent:
        flags.append("--die-with-parent")
    if not network:
        flags.append("--unshare-net")
    return flags


#: Whether the bubblewrap found has the overlay options (0.10 and later), by its path.
_overlays: dict[str, bool] = {}


def _has_overlays(bwrap: str) -> bool:
    """Whether *bwrap* takes ``--tmp-overlay``: its help lists the option."""
    with _lock:
        if bwrap in _overlays:
            return _overlays[bwrap]
    try:
        shown = subprocess.run(  # noqa: S603 - a fixed argv
            [bwrap, "--help"], capture_output=True, text=True, timeout=10,
            stdin=subprocess.DEVNULL, env=child_environment(),
        )
        found = "--tmp-overlay" in (shown.stdout or "") + (shown.stderr or "")
    except (OSError, subprocess.SubprocessError):
        found = False
    with _lock:
        _overlays[bwrap] = found
    return found


def _probe(network: bool) -> tuple[str | None, str]:
    """A bwrap that can make this sandbox here, or why there is none."""
    with _lock:
        if network in _probed:
            return _probed[network]
    bwrap = _bwrap()
    if bwrap is None:
        why = (
            "bubblewrap (bwrap) is not installed"
            if sys.platform.startswith("linux")
            else f"there is no sandbox backend on {sys.platform}"
        )
        result: tuple[str | None, str] = (None, why)
    else:
        argv = [bwrap, "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
                *_command_flags(network), "--", "/bin/sh", "-c", ":"]
        try:
            done = subprocess.run(  # noqa: S603 - a fixed argv
                argv, capture_output=True, text=True, timeout=10, stdin=subprocess.DEVNULL,
                start_new_session=True, env=child_environment(),
            )
        except (OSError, subprocess.SubprocessError) as exc:
            result = (None, f"bwrap could not start ({exc})")
        else:
            if done.returncode == 0:
                result = (bwrap, "")
            else:
                said = (done.stderr or "").strip().splitlines()
                result = (None, f"bwrap cannot make a sandbox here ({said[-1] if said else done.returncode})")
    with _lock:
        _probed[network] = result
    return result


def status(settings: SandboxSettings | None = None) -> SandboxStatus:
    """Whether commands run in the sandbox with *settings* (the current ones)."""
    settings = settings or current_settings()
    if settings.mode == "off":
        return SandboxStatus(False, reason="sandbox.mode is off", settings=settings)
    bwrap, why = _probe(settings.network)
    if bwrap is None:
        return SandboxStatus(False, reason=why, settings=settings)
    return SandboxStatus(True, backend="bubblewrap", settings=settings)


def wrap(
    argv: Sequence[str], *, root: Path, cwd: Path | None = None, die_with_parent: bool = True
) -> list[str] | None:
    """*argv* run inside the sandbox for the workspace at *root*, or ``None``.

    ``None`` means: run it as it is. That is the answer when the sandbox is
    off or unavailable; :func:`refusal` says whether running it unconfined is
    allowed at all.
    """
    settings = current_settings()
    if settings.mode == "off":
        return None
    bwrap, _ = _probe(settings.network)
    if bwrap is None:
        return None
    return [
        bwrap, *_flags(table_for(root, settings), overlay=_has_overlays(bwrap)),
        *_command_flags(settings.network, die_with_parent=die_with_parent),
        "--chdir", _real(cwd or root), "--", *argv,
    ]


def shell(
    command: str, *, root: Path, cwd: Path | None = None, die_with_parent: bool = True
) -> list[str] | None:
    """A shell running *command* in the sandbox, as ``shell=True`` would run it."""
    return wrap(["/bin/sh", "-c", command], root=root, cwd=cwd, die_with_parent=die_with_parent)


def refusal() -> str | None:
    """Why no command may run now: ``require`` was asked for and there is no sandbox."""
    settings = current_settings()
    if settings.mode != "require":
        return None
    found = status(settings)
    if found.active:
        return None
    return (
        "Error: commands run only inside the sandbox here (sandbox.mode: require), "
        f"and there is none: {found.reason}. Nothing ran."
    )


def notice(settings: SandboxSettings | None = None) -> str | None:
    """What to say once at start-up when commands will not be sandboxed, or ``None``."""
    found = status(settings)
    if found.active:
        return None
    if found.settings.mode == "off":
        return (
            "Commands run without the sandbox (sandbox.mode: off): only the shell "
            "check stands between a command and the rest of this machine, so no "
            "standing allowance covers a command: each is put to you unless "
            "auto-approval is on."
        )
    if found.settings.mode == "require":
        return (
            f"No sandbox for commands: {found.reason}. sandbox.mode is require, so "
            "run_command will refuse every command."
        )
    return (
        f"No sandbox for commands: {found.reason}. They run under the shell check "
        "alone, which cannot recognise every command that reaches outside the "
        "workspace, so no standing allowance covers a command: each is put to "
        "you unless auto-approval is on. Install bubblewrap, or set "
        "sandbox.mode: require to refuse commands instead."
    )


def auto_approval_notice(settings: SandboxSettings | None = None) -> str | None:
    """What to say when auto-approval (``--yes``, ``approval.auto_approve``, or
    the dashboard's YOLO mode) runs commands unasked and there is no sandbox,
    or ``None``.

    Auto-approval is the person's explicit choice and stays as it is; they are
    told that a command the shell check does not recognise then reaches
    outside the workspace with nobody reading it (GHSA-29vr-ww96-qrqg)."""
    found = status(settings)
    if found.active or found.settings.mode == "require":
        return None
    return (
        "Auto-approval is on and commands do not run in a sandbox here: a command "
        "the shell check does not recognise can reach outside the workspace with "
        "nobody reading it first. Turn auto-approval off to be asked, or "
        "install bubblewrap."
    )
