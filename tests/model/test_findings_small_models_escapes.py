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
    "sh <<'EOF'\ncat /etc/hostname\nEOF",
    "echo '<<X'\ncat /etc/hostname\nX",
    "cat .?/.?/.?/.?/.?/.?/.?/.?/etc/hostname",
]


@pytest.mark.xfail(strict=True, reason=f"model finding, SmallModels-S1 ({REPORT})")
@pytest.mark.parametrize("command", COMMANDS)
def test_outside_path_is_refused(tmp_path, command):
    """DR-084.c7 — `AutoSE.SmallModels.Escapes.outside_paths_pass`."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command(command, root=root, cwd=root) is not None


def test_cd_home_with_a_slash_is_refused(tmp_path):
    """Item 2 of GHSA-29vr-ww96-qrqg, refused since GHSA-xh7p-7qm4-2rm3's review: every word is
    checked, a `cd`'s target too, so `~/` is a home path."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command("cd ~/ && cat .bashrc", root=root, cwd=root) is not None

