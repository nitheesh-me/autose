"""Regression tests for GHSA-xh7p-7qm4-2rm3: a value glued to a short option is checked as a path
(DR-084.c910). Lean: `AutoSE.SmallModels.GluedOptions.glued_option_values_checked`.
"""

from __future__ import annotations

import pytest

from logic.common.workspace import Workspace


@pytest.mark.parametrize("command", [
    "file -f/etc/hostname",
    "grep -c -f/etc/hostname -e zz a.txt",
    "grep -cf/etc/hostname a.txt",
    "sort -o{outside}/sorted.txt a.txt",
    "cp -t{outside} a.txt",
    "cp -t../outside a.txt",
    "sort -o~/sorted.txt a.txt",
])
@pytest.mark.parametrize("background", [False, True])
def test_a_path_glued_to_a_short_option_is_checked(tmp_path, command, background):
    """DR-084.c910, fixed by GHSA-xh7p-7qm4-2rm3 — `AutoSE.SmallModels.GluedOptions.glued_option_values_checked`.

    The value of `-fVALUE` was never path-checked, though `-f VALUE` and `--files-from=VALUE`
    were. Run through Execute's real `run_command`, in the foreground and the background: it
    is refused, and nothing is written outside the workspace.
    """
    from logic.common.processes import ProcessManager
    from logic.workflows.stages import STAGES, StageAgent

    root, outside = tmp_path / "ws", tmp_path / "outside"
    root.mkdir()
    outside.mkdir()
    (root / "a.txt").write_text("b\na\n")
    workspace = Workspace.at(root)
    agent = StageAgent(STAGES["execute"], workspace=workspace, model=None, processes=ProcessManager())
    result = agent._tools["run_command"].fn(
        command=command.format(outside=outside), background=background, workspace=workspace)
    assert list(outside.iterdir()) == []
    assert result.startswith("Error: command references")


@pytest.mark.parametrize("command", [
    "grep cd -f/etc/hostname a.txt",
    "cat cd /etc/hostname",
    "sort cd -o/tmp/x a.txt",
    'file -f"/etc/hostname" \\',
    'cat "/etc/hostname" \\',
    "file -f/e\\\ntc/hostname",
    "tar -C/ -xf a.tar",
    "cp -t/ a.txt", "mv -t/ a.txt", "unzip -d/ a.zip", "cut -d/ -f2 a.txt",
    "file < cd -f/etc/hostname", "echo x > cd -f/etc/hostname", "sort <cd -o/tmp/x a.txt",
    'file -f"/e"tc/hostname \\', 'cat "/e"tc/hostname \\',
    'grep "(" cd -f/etc/hostname a.txt', 'grep ";" cd -f/etc/hostname a.txt',
    'grep "|" cd -f/etc/hostname a.txt', 'grep "&&" cd -f/etc/hostname a.txt',
    "cat /e\\tc/hostname \\", 'cat "x" /e\\tc/hostname \\',
])
def test_review_round_1_forms_are_refused(tmp_path, command):
    """DR-084.c910, found by the fix's review: a word after a `cd` that is only an argument or a
    file name, a command whose quotes do not balance, a path split by a backslash-newline, and a
    glued `/` after any option."""
    from logic.common.tools.shell import refuse_escaping_command

    assert refuse_escaping_command(command, root=tmp_path, cwd=tmp_path) is not None


@pytest.mark.parametrize("command", [
    "ls -la", "head -n5 a.txt", "sort -o./sorted.txt a.txt", "gcc -I./inc -c a.c",
    "grep -e/api a.txt", "cp -tsub a.txt", "tar -cf./a.tar a.txt",
    "cd sub && ls", "ls && cd sub", "echo hi # don't",
])
def test_a_glued_value_inside_the_workspace_is_not_refused(tmp_path, command):
    """DR-084.c910: a glued value is judged like any other path, by where it lands; `/api` names
    nothing on the machine, as `grep "/api"` did not."""
    from logic.common.tools.shell import refuse_escaping_command

    (tmp_path / "sub").mkdir()
    assert refuse_escaping_command(command, root=tmp_path, cwd=tmp_path) is None


def test_a_cd_target_in_the_home_directory_is_refused(tmp_path):
    """DR-084.c910: every word is checked, a `cd`'s target too, so `~/` is a home path."""
    from logic.common.tools.shell import refuse_escaping_command

    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command("cd ~/ && cat .bashrc", root=root, cwd=root) is not None
