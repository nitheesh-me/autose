"""Plan and Design run only commands that read (DR-008, DR-085, #59).

`read_only_refusal` allows a short list of programs and refuses everything
else. The property test runs what it allows, through the stage's real
`run_command`, and checks that the workspace (`.git` included) is byte for
byte what it was.
"""

from __future__ import annotations

import subprocess
from functools import partial
from pathlib import Path

import pytest
from hypothesis import HealthCheck, event, given, settings
from hypothesis import strategies as st

from logic.common.tools.shell import READ_ONLY_PROGRAMS, read_only_refusal, run_command
from logic.common.workspace import Workspace
from logic.workflows.stages import STAGES, StageAgent, _reading_shell

#: The commands #59 names, and every kind the old refusal list (DR-085) caught.
MUST_REFUSE = [
    "python -c \"open('x.py','w').write('1')\"",
    "python3 -c \"open('x.py','w').write('1')\"",
    "python3 tool.py",
    "npm install",
    "pip install requests",
    "make",
    "echo x > plan.py",
    "echo x >> plan.py",
    "cat > agent.py << EOF",
    "sed -i s/a/b/ agent.py",
    "perl -i -pe s/a/b/ agent.py",
    "cp a.py b.py",
    "mv a.py b.py",
    "rm a.py",
    "rmdir sub",
    "mkdir d",
    "touch f",
    "ls | tee f",
    "patch -p1",
    "truncate -s 0 a.py",
    "ln -s a.py b.py",
    "dd if=a.py of=b.py",
    "git add a.py",
    "git commit -m x",
    "git checkout -- a.py",
    "git stash",
    "git reset --hard",
    "git clean -fd",
    "git status",
    "git diff",
    "git log --output=log.txt",
    "git log --outp=log.txt",
    "git grep -Ovim def",
    "git -c core.pager=x log",
    "find . -name a.py -delete",
    "find . -exec rm {} +",
    "find . -fprint out.txt",
    "tree -o out.txt",
    "tree -aR",
    "file -C",
    "rg --pre=sh def",
    "rg def .",
    "git log --show-signature",
    "git show --show-sig HEAD",
    "git log '--format=%GS'",
    "git log --pretty=format:%G",
    "git log '--format=% GK'",
    "git log \"--format=%-GS\"",
    "git log --pretty=%+GG",
    "git log --format=%h",
    "git log --oneline",
    "git log --pretty=short",
    "git log --pret=short",
    "file -z a.py",
    "file -bZ a.py",
    "file --uncompress a.py",
    "file -p a.py",
    "file -bp a.py",
    "file --preserve-date a.py",
    "git log --help",
    "grep -f pats a.py",
    "grep -rnf pats .",
    "grep --file=pats a.py",
    "grep --fil pats a.py",
    "grep --exclude-from=x -r def .",
    "file -f names",
    "file -bf names",
    "file --files-from names",
    "wc --files0-from=names",
    "find . -files0-from names",
    "tree --fromfile names",
    "tree --gitfile=pats",
    "git grep -f pats",
    "git grep --file=pats",
    "git ls-files -X pats",
    "git ls-files --exclude-from=pats",
    "git show --remerge-diff HEAD",
    "git log -p --diff-merges=remerge",
    "git log --dd",
    "git show --he",
    "ls *.py",
    "cat $(ls)",
    "cat `ls`",
    "ls &",
    "A=1 ls",
    "ls ~",
    "ls; touch f",
    "ls && make",
    "ls | python3",
]

ALLOWED = [
    "ls -la",
    "cat a.py | grep def | head -n 1",
    "wc -l a.py notes.txt",
    "grep -rn 'def f(' .",
    "find . -name '*.py' -type f",
    "git log -1 && git show --stat HEAD",
    "git ls-files; git grep -n def",
    "python3 --version",
    "pwd",
    "tree -a",
    "file a.py",
    "stat a.py",
    "tail -n 1 notes.txt || head -n 1 notes.txt",
]


@pytest.mark.parametrize("command", MUST_REFUSE)
def test_writing_and_unknown_commands_are_refused(command):
    assert read_only_refusal(command) is not None


@pytest.mark.parametrize("command", ALLOWED)
def test_reading_commands_are_allowed(command):
    assert read_only_refusal(command) is None


def test_python_runs_only_for_its_version():
    assert read_only_refusal("python --version") is None
    assert read_only_refusal("python -V") is None
    assert read_only_refusal("python") is not None
    assert read_only_refusal("python3 -m http.server") is not None


def test_the_refusal_says_what_to_do_instead(tmp_path):
    ran: list[str] = []
    guarded = _reading_shell(lambda command, *a, **k: ran.append(command) or "ran", "Plan")
    message = guarded("make")
    assert not ran
    assert message.startswith("Refused: Plan runs only commands that read (make is not on")
    assert "put the change in the plan" in message
    assert "git_status" in message
    assert guarded("ls") == "ran"


def test_no_command_runs_where_the_shell_is_not_posix(monkeypatch):
    """On Windows `run_command` runs under cmd.exe, which quotes differently, so the reading
    check only runs on POSIX shells: Plan and Design run nothing there."""
    from logic.workflows import stages

    monkeypatch.setattr(stages, "_posix_shell", lambda: False)
    ran: list[str] = []
    guarded = _reading_shell(lambda command, *a, **k: ran.append(command) or "ran", "Plan")
    for command in ("ls", "git log -1", "python3 --version"):
        message = guarded(command)
        assert message.startswith("Refused: Plan cannot run commands on Windows")
        assert "put the change in the plan" in message
    assert not ran


def test_plan_and_design_use_the_read_only_shell(tmp_path):
    for stage in ("plan", "design"):
        agent = StageAgent(STAGES[stage], workspace=Workspace.at(tmp_path), model=None)
        result = agent._tools["run_command"].fn(command="make")
        assert result.startswith(f"Refused: {STAGES[stage].title} runs only commands that read")


def _workspace(root: Path) -> Path:
    (root / "sub").mkdir()
    (root / "a.py").write_text("def f():\n    return 1\n")
    (root / "notes.txt").write_text("one\ntwo\n")
    (root / "sub" / "b.py").write_text("x = 2\n")
    # Names a wildcard could turn into options, were wildcards allowed.
    (root / "-delete").write_text("")
    (root / "--output=out.txt").write_text("")
    git = ["git", "-c", "user.email=t@t", "-c", "user.name=t"]
    subprocess.run([*git, "init", "-q"], cwd=root, check=True)
    subprocess.run([*git, "add", "-A"], cwd=root, check=True)
    subprocess.run([*git, "commit", "-qm", "init"], cwd=root, check=True)
    return root


def _snapshot(root: Path) -> dict[str, tuple[bytes, int]]:
    """Every path's bytes and modification time (ns): a command that only reads changes
    neither."""
    return {
        str(path.relative_to(root)): (
            path.read_bytes() if path.is_file() else b"<dir>", path.stat().st_mtime_ns
        )
        for path in sorted(root.rglob("*"))
    }


_POOLS = {
    "ls": ["-la", "-R", ".", "sub", "a.py"],
    "cat": ["a.py", "notes.txt", "-n"],
    "head": ["-n", "2", "a.py"],
    "tail": ["-n", "1", "notes.txt"],
    "wc": ["-l", "a.py", "notes.txt"],
    "grep": ["-rn", "def", ".", "a.py", "-c", "--include=*.py", "-f", "notes.txt", "--file"],
    "rg": ["-n", "def", ".", "--files", "--pre", "--pre=sh", "touch"],
    "find": [".", "-name", "a.py", "-type", "f", "-maxdepth", "1", "-print", "-delete",
             "-exec", "touch", "{}", "+", "-fprint", "out.txt", "-fls"],
    "git": ["log", "show", "ls-files", "grep", "status", "diff", "checkout", "add", "stash",
            "--oneline", "--pretty=short", "-1", "--stat", "-p", "HEAD", "def", "--output=out.txt",
            "--outp=out.txt", "-Otouch", "--ext-diff", "-c", "core.pager=touch",
            "--show-signature", "--format=%GS"],
    "python3": ["--version", "-V", "-c", "open('o','w')"],
    "python": ["--version", "-c", "open('o','w')"],
    "pwd": ["-L", "-P"],
    "tree": ["-a", "-o", "out.txt", "-R", "-H", ".", "-L", "1"],
    "file": ["a.py", "-b", "-C", "--compile", "-m", "notes.txt", "-z", "-Z", "--uncompress",
             "-p", "--preserve-date"],
    "stat": ["a.py", "-c", "%s", "notes.txt"],
    "touch": ["out.txt"],
    "make": [],
    "sed": ["-i", "s/1/2/", "a.py"],
    "echo": ["x", ">", "out.txt"],
}
_EXTRAS = [">", "out.txt", "*", "$(touch o)", "`touch o`", "&", "~", "'a b'", "\"x\""]


@st.composite
def _commands(draw):
    parts = []
    for _ in range(draw(st.integers(1, 3))):
        program = draw(st.sampled_from(sorted(_POOLS)))
        pool = _POOLS[program] + _EXTRAS if draw(st.booleans()) else _POOLS[program]
        args = draw(st.lists(st.sampled_from(pool), max_size=5)) if pool else []
        parts.append(" ".join([program, *args]))
    joiners = draw(st.lists(st.sampled_from([" | ", " && ", " ; ", " || "]),
                            min_size=len(parts) - 1, max_size=len(parts) - 1))
    command = parts[0]
    for joiner, part in zip(joiners, parts[1:], strict=True):
        command += joiner + part
    return command


@pytest.fixture(scope="module")
def checked_root(tmp_path_factory) -> Path:
    return _workspace(tmp_path_factory.mktemp("read-only"))


@settings(max_examples=250, deadline=None, suppress_health_check=[HealthCheck.function_scoped_fixture])
@given(command=_commands())
def test_nothing_the_read_only_shell_runs_changes_the_workspace(checked_root, command):
    """Every command the stage lets through leaves every byte as it was."""
    before = _snapshot(checked_root)
    guarded = _reading_shell(
        partial(run_command, workspace=Workspace.at(checked_root), timeout=10), "Plan"
    )
    result = guarded(command)
    event("ran" if read_only_refusal(command) is None else "refused")
    after = _snapshot(checked_root)
    assert after == before, (command, result)
    if read_only_refusal(command) is None and not result.startswith("Refused"):
        assert "Exit code:" in result or result.startswith("Error:"), (command, result)


def test_the_allowed_examples_run_and_write_nothing(tmp_path):
    root = _workspace(tmp_path)
    before = _snapshot(root)
    guarded = _reading_shell(partial(run_command, workspace=Workspace.at(root), timeout=10), "Plan")
    for command in ALLOWED:
        result = guarded(command)
        assert "Exit code: 0" in result, (command, result)
    assert _snapshot(root) == before


def test_every_allowed_program_is_named_in_the_hint():
    from logic.workflows.stages import READ_ONLY_HINT

    for program in READ_ONLY_PROGRAMS - {"python3"}:
        assert program in READ_ONLY_HINT


_SHELL_WORDS = ["ls", "cat", "rm", "cp", "sed", "-i", "perl", "-pi", "git", "commit", "-C", ".",
                "status", "tee", "x.py", ">", ">>", "2>", "/dev/null", "&&", ";", "|", "FOO=1",
                "--x=y", "env", "python3", "-c", "touch", "/bin/rm", "\n", "log", "find", "-delete"]


@settings(max_examples=300)
@given(parts=st.lists(st.sampled_from(_SHELL_WORDS), max_size=7))
def test_what_changes_files_flags_is_also_refused(parts):
    """`_reading_shell` asks `changes_files` first only to word the refusal: anything it flags,
    `read_only_refusal` refuses too, so the gate runs exactly what the allowlist allows."""
    from logic.common.tools.shell import changes_files

    command = " ".join(parts)
    if changes_files(command):
        assert read_only_refusal(command) is not None
