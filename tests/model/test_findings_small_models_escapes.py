"""Withheld regression tests: commands the DR-084 shell check lets reach outside the workspace.

Strict xfail until fixed. Lean: `AutoSE.SmallModels.Escapes.outside_paths_pass`.
Each asserts what DR-084 says ("it still refuses paths outside the workspace"); none uses a
subshell or an expanded variable.
"""

from __future__ import annotations

import pytest

from logic.common.tools.shell import refuse_escaping_command

#: Where the finding is reported (a private security advisory).
REPORT = "GHSA-29vr-ww96-qrqg"

COMMANDS = [
    "python3 -c \"print(open('/etc/hostname').read())\"",
    "cd ~/ && cat .bashrc",
    "sh <<'EOF'\ncat /etc/hostname\nEOF",
    "echo '<<X'\ncat /etc/hostname\nX",
]

#: Fixed by GHSA-h364-hrpq-qcrq: a segment the shell expands to `..` counts as `..`.
FIXED = ["cat .?/.?/.?/.?/.?/.?/.?/.?/etc/hostname"]


@pytest.mark.xfail(strict=True, reason=f"model finding, SmallModels-S1 ({REPORT})")
@pytest.mark.parametrize("command", COMMANDS)
def test_outside_path_is_refused(tmp_path, command):
    """DR-084.c7 — `AutoSE.SmallModels.Escapes.outside_paths_pass`."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command(command, root=root, cwd=root) is not None


@pytest.mark.parametrize("command", FIXED)
def test_a_pattern_that_climbs_to_the_root_is_refused(tmp_path, command):
    """DR-084.c16, fixed by GHSA-h364-hrpq-qcrq — `AutoSE.SmallModels.Shell.could_be_parent_refused`
    (one of GHSA-29vr-ww96-qrqg's cases)."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command(command, root=root, cwd=root) is not None
