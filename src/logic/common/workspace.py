"""Workspace root and path-boundary enforcement.

Every filesystem-touching tool resolves paths through a :class:`Workspace`, so
"can this call reach outside the directory the user pointed AutoSE at" is
answered in exactly one place rather than re-implemented per tool.
"""

from __future__ import annotations

import os
import unicodedata
from dataclasses import dataclass
from pathlib import Path

from ..errors import WorkspaceEscapeError

__all__ = ["SettingsFolder", "Workspace", "WORKSPACE_ESCAPE_MESSAGE"]

WORKSPACE_ESCAPE_MESSAGE = (
    "path escapes the workspace root; use a path relative to the workspace."
)


@dataclass(frozen=True)
class Workspace:
    """An absolute, resolved directory that bounds all filesystem tool access."""

    root: Path

    @classmethod
    def at(cls, path: str | Path | None = None) -> Workspace:
        """Resolve *path* (default: the current directory) into a workspace."""
        base = Path.cwd() if path is None else Path(path).expanduser()
        return cls(root=base.resolve())

    def resolve(self, path: str | Path) -> Path:
        """Resolve *path* against the root, refusing anything that escapes it.

        Symlinks are followed during resolution, so a link pointing outside the
        workspace is rejected on the strength of its target, not its location.
        """
        candidate = Path(path)
        if not candidate.is_absolute() and not (self.root / candidate).exists():
            # A small model often writes the workspace's own absolute path
            # without its leading "/" ("home/me/proj/app.py"). Read as
            # relative, that is a new nested copy of the whole path inside the
            # workspace; what was meant is the file in the workspace (DR-084).
            # Inside once ".." is collapsed, as the path is read (#68): that
            # path is used. Inside only as written, a ".." takes it back out,
            # and it is refused below, as before.
            rooted = Path("/") / candidate
            normed = Path(os.path.normpath(rooted))
            for path in (normed, rooted):
                if path == self.root or self.root in path.parents:
                    candidate = path
                    break
        # `os.path.realpath`, not `Path.resolve`: on 3.11 and 3.12 `resolve`
        # raises `RuntimeError` for a symlink loop, where `realpath` (and
        # `resolve` from 3.13 on) returns the path, which is then no file (#214).
        resolved = Path(os.path.realpath(
            candidate if candidate.is_absolute() else self.root / candidate
        ))
        try:
            resolved.relative_to(self.root)
        except ValueError as exc:
            raise WorkspaceEscapeError(WORKSPACE_ESCAPE_MESSAGE) from exc
        return resolved

    def in_settings(self, path: Path) -> bool:
        """Whether *path*, a resolved path, is in AutoSE's own settings folder
        (the user's config directory).

        That folder is inside the workspace when the workspace is the home
        directory or holds ``XDG_CONFIG_HOME``. What is in it decides what runs
        unasked (``allowances.json`` and the key that seals session rules,
        ``config.yaml``'s ``approval:``) and holds the stored keys
        (GHSA-j48c-cpmp-pwxc). The comparison also folds case and Unicode
        form, and matches the folder by device and inode, because `resolve`
        keeps a path's spelling and a case-insensitive disk (macOS) opens
        ``.Config/AutoSE`` as ``.config/autose``.
        """
        return SettingsFolder.find().holds(path)

    def settings_refusal(self, path: Path, *, reading: bool = False) -> str:
        """An error for reading or writing *path*, a resolved path, when it is
        in AutoSE's own settings folder (:meth:`in_settings`); else "".

        No tool writes there, and none reads it: a key read there seals
        session rules for any workspace (GHSA-j48c-cpmp-pwxc)."""
        if not self.in_settings(path):
            return ""
        verb = "read" if reading else "write"
        return (
            f"Error: {self.display(path)} is in AutoSE's own settings folder "
            f"({_settings_folder()}); the agent does not {verb} there. Say what "
            "you need from it and the person can look or make the change."
        )

    def git_refusal(self, path: Path) -> str:
        """An error for writing *path*, a resolved path, when it is in git's
        own folder: a ``.git`` part anywhere under the workspace (a nested
        repository's too), the folder the workspace's ``.git`` links to, or a
        worktree's ``.git`` file and the folder it names; else "".

        A repository's config names programs git runs (`core.fsmonitor`,
        `diff.external`, a textconv driver, hooks), and the git tools run
        without approval, so a file written there would run a command nobody
        approved."""
        if not self._in_git_folder(path):
            return ""
        return (
            f"Error: {self.display(path)} is in git's own folder; the agent does not "
            "write there, since git runs programs its config names. Say what you "
            "need and the person can make the change."
        )

    def _in_git_folder(self, path: Path) -> bool:
        try:
            relative = path.relative_to(self.root)
        except ValueError:
            return False
        if any(part.casefold() == ".git" for part in relative.parts):
            return True
        return any(path == folder or folder in path.parents for folder in self._git_folders())

    def _git_folders(self) -> list[Path]:
        """Where the workspace's ``.git`` leads: the folder it is or links to,
        or the one a ``gitdir:`` line in a ``.git`` file names."""
        dot = self.root / ".git"
        folders: list[Path] = []
        try:
            if dot.is_file():
                for line in dot.read_text(encoding="utf-8", errors="replace").splitlines():
                    if line.startswith("gitdir:"):
                        named = Path(line[len("gitdir:"):].strip())
                        folders.append((named if named.is_absolute() else self.root / named).resolve())
            elif dot.exists():
                folders.append(dot.resolve())
        except OSError:
            pass
        return folders

    def display(self, path: Path) -> str:
        """Render *path* relative to the root for model- and user-facing text."""
        try:
            return path.relative_to(self.root).as_posix()
        except ValueError:
            return str(path)

    def contains(self, path: str | Path) -> bool:
        """Return whether *path* resolves inside this workspace."""
        try:
            self.resolve(path)
        except WorkspaceEscapeError:
            return False
        return True

    def __str__(self) -> str:  # pragma: no cover - trivial
        return str(self.root)


@dataclass(frozen=True)
class SettingsFolder:
    """AutoSE's own settings folder, found once, for checking many paths
    (`search_files` checks every file it walks)."""

    path: Path | None
    folded: Path | None
    identity: tuple[int, int] | None

    @classmethod
    def find(cls) -> SettingsFolder:
        settings = _settings_folder()
        if settings is None:
            return cls(None, None, None)
        try:
            info = settings.stat()
            identity: tuple[int, int] | None = (info.st_dev, info.st_ino)
        except OSError:
            identity = None
        return cls(settings, _folded(settings), identity)

    def is_folder(self, path: Path) -> bool:
        """Whether *path* names the folder itself, by device and inode."""
        if self.identity is None:
            return False
        try:
            info = path.stat()
        except OSError:
            return False
        return (info.st_dev, info.st_ino) == self.identity

    def holds(self, path: Path) -> bool:
        """Whether *path*, a resolved path, is the folder or inside it."""
        if self.path is None or self.folded is None:
            return False
        if _within(path, self.path) or _within(_folded(path), self.folded):
            return True
        return any(self.is_folder(candidate) for candidate in (path, *path.parents))


def _settings_folder() -> Path | None:
    from ..user_config import user_config_dir

    try:
        return user_config_dir().expanduser().resolve()
    except (OSError, RuntimeError):
        return None


def _within(path: Path, folder: Path) -> bool:
    return path == folder or folder in path.parents


def _folded(path: Path) -> Path:
    return Path(unicodedata.normalize("NFC", str(path)).casefold())
