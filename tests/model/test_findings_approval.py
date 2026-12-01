"""Regression tests for the approval-gate divergences the Lean model found.

Each test asserts what the Decision Record says should happen; they fail today, so each is
`xfail(strict=True)`. The Lean witness is named in each docstring
(`spec/AutoSEModel/Approval/`). See `spec/findings/Approval.md`.
"""

from __future__ import annotations

from pathlib import Path

import pytest


def finding(n: str):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Approval-{n}")


@pytest.fixture
def isolated_home(tmp_path, monkeypatch):
    """A home directory of our own, with no config in it and no AUTOSE_* overrides."""
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    for name in ("AUTOSE_CONFIG", "AUTOSE_API_KEY", "AUTOSE_BASE_URL", "AUTOSE_MODEL"):
        monkeypatch.delenv(name, raising=False)
    return home


class _Session:
    """What `_Live` and `_ask` read from a session."""

    def __init__(self) -> None:
        self.allowances = ()
        self.session_id = "s1"
        self._stop = False

    @property
    def stop_requested(self) -> bool:
        return self._stop

    def request_stop(self, reason: str) -> None:
        self._stop = True


class _Config:
    def __init__(self, root: Path) -> None:
        self._root = root

    def resolve_workspace_root(self) -> Path:
        return self._root


