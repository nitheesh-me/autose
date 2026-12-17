"""Regression tests: commands the DR-084 shell check once let reach outside the workspace.

Fixed through a security advisory (published), and withheld from this branch until then.
Each asserts what DR-084 says ("it still refuses paths outside the workspace"); none uses a
subshell or an expanded variable.
"""

from __future__ import annotations

import pytest

from logic.common.tools.shell import refuse_escaping_command

#: Where the finding is reported (a security advisory, now published).
REPORT = "GHSA-29vr-ww96-qrqg"

COMMANDS = [
    "python3 -c \"print(open('/etc/hostname').read())\"",
    "cd ~/ && cat .bashrc",
    "sh <<'EOF'\ncat /etc/hostname\nEOF",
    "echo '<<X'\ncat /etc/hostname\nX",
    "cat .?/.?/.?/.?/.?/.?/.?/.?/etc/hostname",
]


@pytest.mark.parametrize("command", COMMANDS)
def test_outside_path_is_refused(tmp_path, command):
    """DR-084.c7 — fixed by GHSA-29vr-ww96-qrqg."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command(command, root=root, cwd=root) is not None
