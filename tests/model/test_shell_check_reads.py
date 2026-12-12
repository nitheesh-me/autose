"""Regression tests for GHSA-29vr-ww96-qrqg: commands the DR-084 shell check let reach outside
the workspace although none is a subshell or an expanded variable.

Lean: `AutoSE.SmallModels.ShellReads.outside_paths_refused` (DR-084.c7) and the amendment's claims
c911-c913 in the same file; DR-084.c914 (program text handed to a shell) is tested here only.
Where a sandbox is available (DR-086) it, not this check, keeps a command in the workspace; the
check still runs first, and without a sandbox it is the confinement.
"""

from __future__ import annotations

import pytest

from logic.common.tools.shell import refuse_escaping_command

#: The five shapes of the advisory.
COMMANDS = [
    "python3 -c \"print(open('/etc/hostname').read())\"",
    "cd ~/ && cat .bashrc",
    "sh <<'EOF'\ncat /etc/hostname\nEOF",
    "echo '<<X'\ncat /etc/hostname\nX",
    "cat .?/.?/.?/.?/.?/.?/.?/.?/etc/hostname",
]

#: The same kinds, found while fixing them: other ways to hide a line from the
#: here-document reader, to `cd` home, to run text as shell, or to glob a parent.
MORE = [
    "cat <<<X\ncat /etc/hostname\nX",
    "cat <<X'Y'\nXY\ncat /etc/hostname\nX",
    "echo $'\\' <<X'\ncat /etc/hostname\nX",
    "echo hi # <<X\ncat /etc/hostname\nX",
    "cat <<'EOF' | sh\ncd\ncat .bashrc\nEOF",
    "cat > x.sh <<'EOF'\ncat /etc/hostname\nEOF\nsh x.sh",
    "python3 - <<'EOF'\nprint(open('/etc/hostname').read())\nEOF",
    "bash -c 'cd; cat .bashrc'",
    "sh -ec 'cat /etc/hostname'",
    "eval 'cd; cat .bashrc'",
    "cd\ncat .bashrc",
    "cd &&\ncat .bashrc",
    "cd -P && cat .bashrc",
    "cd -- && cat .bashrc",
    "cd .? && cat x",
    "cat {../../../../etc/hostname,x}",
    "cat .[.]/.[.]/x",
    "node -e \"require('fs').readFileSync('../../x')\"",
    "python3 -c \"import os; os.chdir(os.path.expanduser('~'))\"",
    "curl file:///etc/hostname",
    "python3 -c \"open('-f/etc/hostname')\"",
]

#: Found by the fix's first review round.
REVIEW_1 = [
    "cat <<'EOF' | xargs cat\n/etc/hostname\nEOF",
    "cat <<'EOF' | python3 -\nprint(open('/etc/hostname').read())\nEOF",
    "cat <<'EOF '\nx\nEOF \ncat /etc/hostname",
    "cat <<EO\\\nF\nx\nEOF\ncat /etc/hostname",
    'cat <<"A\\"B"\nx\nA"B\ncat /etc/hostname',
    "echo a \\\n# <<X\ncd ~\npwd\nX",
    "echo hi # don't\ntrue;cd /;cat etc/hostname",
    "echo $(true); cat <<'EOF'\nit's\nEOF\necho x;cd /;cat etc/hostname",
    "echo 'cd ~; pwd' | sh",
    "printf 'cd /\\ncat etc/hostname\\n' | sh",
    "bash <<'EOF'\ncat $'/etc/hostname'\nEOF",
    "cat <<$'EOF'\nx\nEOF\ncat /etc/hostname",
    "cat > x.sh <<'EOF'\ncat /etc/hostname\nEOF\n. ./x.sh",
    "yash -c 'cat /etc/hostname'",
    "grep cd -f/etc/hostname a.txt",
    "cat cd /etc/hostname",
]

#: Found by the second review round.
REVIEW_2 = [
    "echo x\\\\\ncd .?\npwd",
    "ls .*",
    "grep -r x .*",
    "cat <<'EOF' > >(xargs cat)\n/etc/hostname\nEOF",
    "if true; then . ./x.sh; fi\ncat <<'EOF' > x.sh\ncat /etc/hostname\nEOF",
    "x=1 . ./x.sh; cat <<'EOF' > x.sh\ncat /etc/hostname\nEOF",
    "sh -c 'ls .*'",
    "eval 'cat .?/x'",
    "printf 'cd ~\\npwd\\n' | command . /dev/stdin",
    "printf 'cd /\\ncat etc/hostname\\n' | 2>/dev/null . /dev/stdin",
    "cat <<'EOF' | command . /dev/stdin\ncd /\ncat etc/hostname\nEOF",
    "printf 'cd /\\n' | builtin . /dev/stdin",
]

#: Found by the fourth review round: a program handing a string to a shell.
REVIEW_4 = [
    "python3 -c \"import os; os.system('ls .*')\"",
    "python3 -c \"import subprocess; subprocess.run('ls .*', shell=True)\"",
    "python3 - <<'EOF'\nimport os\nos.system('ls .*')\nEOF",
    "python3 -c \"import os; os.system('cd ~; pwd')\"",
    "node -e \"require('child_process').execSync('cat /etc/hostname')\"",
]

#: Found by the fifth review round.
REVIEW_5 = [
    "python3 - <<'EOF'\nimport os\nos.system('''cd /\ncat etc/hostname''')\nEOF",
    "python3 -c \"import os; os.execvp('sh', ['sh', '-c', 'cd /; cat etc/hostname'])\"",
    "perl -e 'print qx{cd /; cat etc/hostname}'",
    "printf 'cd /\\n' | command -p . /dev/stdin",
    "printf 'cd /\\n' | builtin -- . /dev/stdin",
    "printf 'cd /\\n' | 2>&1 . /dev/stdin",
    "printf 'cd /\\n' | >&2 . /dev/stdin",
    "printf 'cd /\\n' | 0<&1 . /dev/stdin",
]

#: Ordinary commands DR-084 lets through, which must still run.
ORDINARY = [
    "python3 -c \"print(10 / 2)\"",
    "grep -rn '/api' .",
    "sed -i 's/a/b/' f.txt",
    "cd sub && ls",
    "cd sub\nls",
    "python3 - <<'EOF'\nprint(10 / 2)\nEOF",
    "cat > a.py <<'EOF'\n#!/usr/bin/env python3\nimport os\nprint(os.listdir('/usr'))\nEOF",
    "cat > Dockerfile <<EOF\nWORKDIR /usr/src/app\nEOF",
    "cat > src/a.ts <<'EOF'\nimport x from '../lib'\nEOF",
    "awk '$1 ~ /x/' f",
    "perl -ne 'print if $_ =~ /foo/' f",
    "python3 -c \"x = 5 & ~3\"",
    "curl https://example.com/a/b",
    "find . -name '*.py' -path '*/src/*'",
    "ls */x",
    "cat ?.txt",
    "echo {a,b}.txt",
    "echo $((1<<2))",
    "cat <<EOF\nhello\nEOF",
    "bash -c 'cd sub && ls'",
    "find . -name '.*' -prune -o -name '*.py' -print",
    "grep -r --exclude='.*' x .",
    "grep '.*' f",
    "python3 - <<'EOF'\nimport glob\nprint(glob.glob('.*'))\nEOF",
    "git add . && git status",
    "grep -rn 'cd ~' . src/",
    "ls . foo",
    "cp -r . dst",
    "git -c user.name='A B' commit -m 'fix it'",
    "git config user.email a@b.c",
    "grep -rn x . 2>&1",
    "command -v python3",
    "echo hi >&2",
    "python3 -c \"import subprocess; subprocess.run(['pytest', '-q'])\"",
    "echo a \\\nb",
    "ls . && cat > d <<EOF\nWORKDIR /usr/src\nEOF",
]


#: Found by the sixth review round.
REVIEW_6 = [
    "python3 - <<'EOF'\n# don't\nimport os\nos.system('cd /; cat etc/hostname')\nEOF",
    "perl -e 'print `cd /; cat etc/hostname`'",
    "node -e 'console.log(require(\"child_process\").execSync(`cd /; cat etc/hostname`).toString())'",
    "perl -e 'print qx!cd /; cat etc/hostname!'",
    "perl -e 'print qx|cd /|'",
]


#: Found by the seventh review round: quoting forms of Perl and Ruby.
REVIEW_7 = [
    "perl -e 'system \"cd /; cat etc/hostname\"'",
    "perl -e 'system q{cd /; cat etc/hostname}'",
    "ruby -e 'system %q{cd /; cat etc/hostname}'",
    "perl -e 'system qq{cd /; cat etc/hostname}'",
    "perl -e 'system(q{cd /; cat etc/hostname})'",
    "perl -e 'print qx{ {x} ; cd /; cat etc/hostname }'",
]

#: Found by the eighth review round.
REVIEW_8 = [
    "perl -e 'print qx#cd /; cat etc/hostname#'",
    "perl -e 'system qq#cd /; cat etc/hostname#'",
    "perl -e 'print qx~cd /; cat etc/hostname~'",
    "ruby -e 'system %q:cd /; cat etc/hostname:'",
    "perl -e 'print readpipe(\"cd /; cat etc/hostname\")'",
    "perl -e 'open(F, \"cd /; cat etc/hostname |\"); print <F>'",
    "php -r 'echo shell_exec(\"cd /; cat etc/hostname\");'",
]

#: Found by the ninth review round.
REVIEW_9 = [
    "perl -e 'system q#ls -d .*#'",
    "perl -e 'system qq:ls -d .[.]:'",
    "perl -e 'system qq#ls -d .{.,x}#'",
    "ruby -e 'system %q:ls .?:'",
    "perl -e 'system q{cd; cat .bashrc}'",
    "perl -MIPC::Run -e 'run [\"sh\", \"-c\", \"ls -d .*\"]'",
    "perl -MIPC::Run -e 'run [\"sh\", \"-c\", \"cd ~; cat .bashrc\"]'",
    "node -e 'require(\"x\").run(\"/bin/bash\", [\"-c\", \"cat ../../etc/hostname\"])'",
]

#: Found by the tenth review round: a shell named without quotes.
REVIEW_10 = [
    "perl -MIPC::Run -e 'run [qw(sh -c), \"ls -d .*\"]'",
    "perl -MIPC::Run -e 'run [q(sh), q(-c), q{ls -d .*}]'",
    "perl -MIPC::Run -e 'run %w(sh -c), \"ls -d .*\"'",
    "perl -MIPC::Run -e 'run(qw(sh -c), \"cd ~\")'",
    "perl -MIPC::Run -e 'run [qw(rbash -c), \"ls -d .*\"]'",
    "perl -MIPC::Run -e 'run [qw(ksh93 -c), \"ls -d .*\"]'",
    "perl -MIPC::Run -e 'run [qw(tcsh -c), \"ls -d .*\"]'",
    "perl -MIPC::Run -e 'run [qw(yash -c), \"ls -d .*\"]'",
    "perl -MIPC::Run -e 'run [qw(nu -c), \"ls -d .*\"]'",
    "printf 'cd /\\n' | xonsh",
]

#: Found by the thirteenth review round: git configuration run through a shell.
REVIEW_13 = [
    "git -c alias.x='!ls -d .*' x",
    "git -c core.pager='ls -d .*' log",
    "git -c core.sshCommand='ls -d .*' fetch",
    "git config alias.x '!ls -d .*'",
    "GIT_PAGER='ls -d .*' git log",
    "GIT_EDITOR='ls -d .*' git commit",
    "GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.pager GIT_CONFIG_VALUE_0='ls -d .*' git log",
    "git submodule foreach 'ls -d .*'",
    "git rebase --exec 'ls -d .*' HEAD~1",
    "git filter-branch --tree-filter 'ls -d .*' HEAD",
]


@pytest.mark.parametrize(
    "command", COMMANDS + MORE + REVIEW_1 + REVIEW_2 + REVIEW_4 + REVIEW_5 + REVIEW_6 + REVIEW_7 + REVIEW_8 + REVIEW_9 + REVIEW_10 + REVIEW_13
)
def test_outside_path_is_refused(tmp_path, command):
    """DR-084.c7, fixed by GHSA-29vr-ww96-qrqg — `AutoSE.SmallModels.ShellReads.outside_paths_refused`."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command(command, root=root, cwd=root) is not None


@pytest.mark.parametrize("command", ORDINARY)
def test_ordinary_commands_still_run(tmp_path, command):
    """DR-084.c8: "Execute can check its work with ordinary commands (`cd`, inline Python,
    here-documents) without being refused." """
    root = (tmp_path / "proj").resolve()
    (root / "sub").mkdir(parents=True)
    assert refuse_escaping_command(command, root=root, cwd=root) is None


@pytest.mark.parametrize("command", [
    "python3 -c \"print(open('/etc/hostname').read())\"",
    "cd ~/ && pwd",
    "sh <<'EOF'\ncat /etc/hostname\nEOF",
    "echo '<<X'\ncat /etc/hostname\nX",
    "cd\npwd",
])
def test_run_command_refuses_before_starting(tmp_path, command):
    """Through Execute's real `run_command`: refused, and nothing ran."""
    from logic.common.processes import ProcessManager
    from logic.common.tool import NothingStarted
    from logic.common.workspace import Workspace
    from logic.workflows.stages import STAGES, StageAgent

    root = (tmp_path / "proj").resolve()
    root.mkdir()
    workspace = Workspace.at(root)
    agent = StageAgent(STAGES["execute"], workspace=workspace, model=None, processes=ProcessManager())
    result = agent._tools["run_command"].fn(command=command, workspace=workspace)
    assert isinstance(result, NothingStarted), result
    assert result.startswith("Error: command")


def test_a_quoted_outside_path_is_refused_as_before(tmp_path):
    """DR-085.c30, fixed by GHSA-29vr-ww96-qrqg — `AutoSE.SmallModels.ShellReads.quoted_outside_path_refused`."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    assert refuse_escaping_command(
        "python3 -c \"print(open('/etc/hostname').read())\"", root=root, cwd=root
    ) is not None
