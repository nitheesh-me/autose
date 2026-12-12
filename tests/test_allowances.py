"""What "allow for this session" covers (DR-048, amended 2026-12-12).

A standing yes for a command covers that exact command, compared after
``normalise``; a command the shell expands something in is only once.
"""

from __future__ import annotations

import pytest

from logic.common.allowances import (
    Allowance,
    allowance_for_rule,
    normalise,
    offer_for,
    standing_for,
)
from logic.common.approval import ApprovalRequest


def _command(text: str):
    return offer_for(ApprovalRequest("run_command", {"command": text}))


def _covered(allowed: str, command: str) -> bool:
    """Whether the standing yes a card for *allowed* gives covers *command*."""
    allowance = _command(allowed).allowance
    assert allowance is not None, allowed
    return standing_for(ApprovalRequest("run_command", {"command": command}), (allowance,)) is not None


# -- DR-048.c11: the approved command, and nothing else ---------------------------


@pytest.mark.parametrize(
    ("command", "pattern"),
    [
        ("pytest -q tests/test_x.py", "pytest -q tests/test_x.py"),
        ("  git   status\t--short  ", "git status --short"),
        ("echo 'a   b'   c", "echo 'a   b' c"),
        ('grep "x  y" f', 'grep "x  y" f'),
        ("ls # keep  these  spaces", "ls # keep  these  spaces"),
        ("pip install -r requirements.txt 2>&1 | tail -5", "pip install -r requirements.txt 2>&1 | tail -5"),
        ("cd app && python gen_docs.py", "cd app && python gen_docs.py"),
        ("npm run dev &", "npm run dev &"),
        ("rm -rf build", "rm -rf build"),
        ("pytest -q\necho   done\n", "pytest -q\necho   done"),
        ("echo '$HOME *'", "echo '$HOME *'"),
    ],
)
def test_a_command_is_allowed_as_written(command, pattern):
    """DR-048.c11 — `AutoSE.Approval.allowance_admits_only_approved`."""
    offer = _command(command)
    assert offer.allowance is not None
    assert offer.allowance.pattern == pattern
    assert offer.allowance.label == f"exactly {pattern}"


def test_normalise_collapses_only_blanks_outside_quotes_on_one_line():
    assert normalise(" a \t b ") == "a b"
    assert normalise("a 'b  c'  d") == "a 'b  c' d"
    assert normalise("a\n  b") == "a\n  b"
    assert normalise("a\r") == "a\r"


@pytest.mark.parametrize(
    ("allowed", "command"),
    [
        ("pytest", "pytest -q"),
        ("pytest -q", "pytest"),
        ("git status", "git status --short"),
        ("git status", "git push"),
        ("python -m pytest", "python -m pytest -x"),
        ("pip install -r requirements.txt", "pip install -r requirements.txt 2>&1 | tail -5"),
        ("pip install -r requirements.txt", "pip install fastapi"),
        ("npm run dev", "npm run dev &"),
        ("npm run dev", "nohup npm run dev &"),
        ("npm run dev &", "npm run dev"),
        ("cd app && python gen_docs.py", "python gen_docs.py"),
        ("python gen_docs.py", "cd app && python gen_docs.py"),
        ("pip install x && pytest -q", "pytest -q && pip install x"),
        ("echo 'a b'", "echo 'a  b'"),
        ("echo 'a b'", "echo a b"),
    ],
)
def test_an_allowance_covers_no_other_command(allowed, command):
    """Leading words, output shaping (DR-050), chain parts (DR-052) and `&` (DR-062) no longer
    widen an allowance: each is part of the exact text."""
    assert not _covered(allowed, command)


def test_an_allowance_covers_the_same_command_with_other_spacing():
    assert _covered("pytest -q tests/", "  pytest  -q\ttests/ ")
    assert _covered("cd app && make", "cd app  &&  make")
    allowance = _command("git status").allowance
    assert not allowance.covers(ApprovalRequest("fetch_url", {"url": "https://git.status"}))


# -- DR-048.c12: commands that expand something are only once ----------------------


@pytest.mark.parametrize(
    "command",
    [
        "echo $HOME", "cat $PWD/x", "ls $1", "cat ${PWD}/x", "echo $(whoami)", "echo `id`",
        "ls *.py", "ls ?", "ls [ab]", "cat {a,b}", "cat ~/x", "cd ~", "cat a\\ b", "! true",
        "diff <(ls) x", "tee >(cat) x", 'cat "$HOME"', 'echo "`id`"', 'echo "a\\"b"',
        "trap 'rm -rf .' EXIT; ls *", "echo $'\\x2e'",
    ],
)
def test_a_command_that_expands_something_is_only_once(command):
    """DR-048.c12 — `AutoSE.Approval.expansion_is_only_once`."""
    offer = _command(command)
    assert offer.allowance is None
    assert offer.reason.startswith("it expands ")
    assert "can change from one run to the next" in offer.reason


@pytest.mark.parametrize(
    "command",
    ["echo '$HOME'", "echo '*'", "echo 'a{b,c}'", "ls # $HOME *", "echo a,b", "git log -1 HEAD^",
     "echo 50%", "ls a]b", "echo a}b"],
)
def test_literal_text_keeps_its_offer(command):
    """Single-quoted text and comments expand nothing; `]`, `}`, `^`, `%` alone expand nothing."""
    assert _command(command).allowance is not None


def test_an_unclosed_quote_is_only_once():
    assert _command("echo 'a").reason == "a quote in it is not closed"
    assert _command('echo "a').allowance is None


def test_the_once_reason_names_what_expands():
    assert _command("ls *.py").reason.startswith("it expands * (a file-name pattern)")
    assert _command("cat $HOME/x").reason.startswith(
        "it expands $ (a variable or a command's output)"
    )
    assert _command("cat <(ls)").reason.startswith("it expands <(…)")


@pytest.mark.parametrize(
    "command",
    [
        "cat <<EOF\n# $(touch m1)\nEOF",
        "cat <<EOF\nit's $(touch m2) '\nEOF",
        "cat <<'EOF'\nplain\nEOF",
        "cat <<< hello",
        "(( 0 #$(touch m3) ))",
        "(( x = 1 ))",
    ],
)
def test_a_here_document_or_arithmetic_is_only_once(command):
    """DR-048.c12, review of 9231cdb: a here-document's body expands `$(…)`, and `#` in `((`
    is no comment, so neither is read as quotes and comments; both are only once."""
    offer = _command(command)
    assert offer.allowance is None
    assert offer.reason.startswith(("it expands << (a here-document", "it expands (( (arithmetic"))
    held = (Allowance("run_command", command), Allowance("run_command", normalise(command)))
    assert standing_for(ApprovalRequest("run_command", {"command": command}), held) is None


def test_a_here_document_runs_nothing_unasked(tmp_path, monkeypatch):
    """End to end: even holding an allowance for the exact text, a command whose here-document
    runs `touch` is put to the person and makes no file."""
    import io

    from rich.console import Console

    from logic.common.execution import ToolExecutor
    from logic.common.tool import clone_tools
    from logic.common.tools import catalog_subset
    from logic.common.workspace import Workspace
    from logic.inference.types import ToolCall
    from tui.approval import TerminalApprovalGate

    asked: list[str] = []

    def nobody(*_args, **_kwargs):
        asked.append("asked")
        raise EOFError

    monkeypatch.setattr("builtins.input", nobody)
    command = "cat <<EOF\n# $(touch m1)\nEOF"
    gate = TerminalApprovalGate(Console(file=io.StringIO()))
    gate.adopt([Allowance("run_command", command)])
    executor = ToolExecutor(
        clone_tools(catalog_subset("run_command")), workspace=Workspace.at(tmp_path), approval_gate=gate
    )
    result = executor.execute(
        ToolCall(id="c", name="run_command", arguments={"command": command}, raw_arguments="{}")
    )
    assert asked and not result.executed
    assert not (tmp_path / "m1").exists()


# -- DR-048.c11: an allowance holds no directory ---------------------------------------


@pytest.mark.parametrize("cwd", ["build", "./", "..", " .", "src/app"])
def test_a_call_in_another_directory_gets_no_standing_yes(cwd):
    """Review of 9231cdb: allowing `find . -delete` in `build` must not allow it in the root.
    An allowance holds the command's text only, so a call with another `cwd` is only once."""
    request = ApprovalRequest("run_command", {"command": "find . -delete", "cwd": cwd})
    offer = offer_for(request)
    assert offer.allowance is None
    assert "another directory" in offer.reason
    assert standing_for(request, (Allowance("run_command", "find . -delete"),)) is None


@pytest.mark.parametrize("cwd", [None, "", "."])
def test_a_call_in_the_workspace_root_keeps_its_offer(cwd):
    arguments = {"command": "find . -name x"} if cwd is None else {"command": "find . -name x", "cwd": cwd}
    request = ApprovalRequest("run_command", arguments)
    allowance = offer_for(request).allowance
    assert allowance == Allowance("run_command", "find . -name x")
    assert standing_for(request, (allowance,)) is allowance


# -- Unchanged: pages by host, other tools as a whole --------------------------------


def test_a_page_fetch_is_allowed_by_host():
    allowance = offer_for(
        ApprovalRequest("fetch_url", {"url": "https://Docs.Python.org/3/library/"})
    ).allowance
    assert allowance is not None and allowance.label == "pages on docs.python.org"
    assert allowance.covers(ApprovalRequest("fetch_url", {"url": "https://docs.python.org/x"}))
    assert not allowance.covers(ApprovalRequest("fetch_url", {"url": "https://evil.example/"}))
    assert offer_for(ApprovalRequest("fetch_url", {"url": "file:///etc/passwd"})).allowance is None


def test_other_tools_are_allowed_as_a_whole():
    allowance = offer_for(ApprovalRequest("web_search", {"query": "x"})).allowance
    assert allowance is not None and allowance.label == "web searches"
    assert allowance.to_dict()["id"] == "web_search:"


# -- DR-048.c13: rules written by hand are the exact command -------------------------


def test_a_rule_written_by_hand_is_the_exact_command():
    """DR-048.c13 — `AutoSE.Approval.rule_is_the_exact_command`."""
    rule = allowance_for_rule("run_command", "  pip  install -r requirements.txt ")
    assert rule == Allowance("run_command", "pip install -r requirements.txt")
    assert rule.label == "exactly pip install -r requirements.txt"
    assert allowance_for_rule("run_command", "rm").pattern == "rm"
    # Stripped as `normalise` strips: a `\r` is part of the command, not dropped (review of
    # 9231cdb: "Keep for this workspace" saved `rm -rf build` for `rm -rf build\r`).
    assert allowance_for_rule("run_command", "rm -rf build\r").pattern == "rm -rf build\r"
    assert allowance_for_rule("run_command", "rm -rf build\r") == _command("rm -rf build\r").allowance
    assert allowance_for_rule("run_command", "pip install x && pytest").pattern == (
        "pip install x && pytest"
    )
    assert allowance_for_rule("fetch_url", "https://docs.python.org/3/").pattern == "docs.python.org"
    assert allowance_for_rule("web_search", "").label == "web searches"
    for tool, pattern, why in [
        ("run_command", "rm *", "one call at a time: it expands \\*"),
        ("run_command", "cat $HOME/x", "one call at a time"),
        ("run_command", "", "name the command"),
        ("fetch_url", "not a host", "name a host"),
        ("delete_everything", "", "cannot be allowed"),
    ]:
        with pytest.raises(ValueError, match=why):
            allowance_for_rule(tool, pattern)


def test_a_rule_for_a_program_no_longer_covers_its_other_commands():
    """DR-048.c14: a rule `pytest` (as saved before) means exactly `pytest`."""
    rule = allowance_for_rule("run_command", "pytest")
    assert rule.covers(ApprovalRequest("run_command", {"command": "pytest"}))
    assert not rule.covers(ApprovalRequest("run_command", {"command": "pytest -q"}))
    assert not rule.covers(ApprovalRequest("run_command", {"command": "pytest; rm -rf ."}))


# -- GHSA-6r79-m84v-487c: every bypass the reviews found -----------------------------


@pytest.mark.parametrize(
    ("allowed", "command"),
    [
        # The advisory (`! true` itself is only once now: `!` is in the shell's list).
        ("true", "! rm -rf ."),
        ("coproc true", "coproc rm -rf src"),
        ("gh repo view", "gh repo delete x --yes"),
        ("git submodule status", "git submodule foreach rm -rf ."),
        ("mv a b", "mv src/main.py /dev/null"),
        ("sed -n 1p f", "sed -i s/a/b/ f"),
        ("git diff", "git diff --output=src/main.py"),
        # Review round 1: abbreviations and options that run a program.
        ("sort a.txt", "sort --out=f a.txt"),
        ("git grep x", "git grep --open-files='touch m' x"),
        ("git fetch", "git fetch --upload-pack='touch m' ."),
        ("git ls-remote", "git ls-remote --upload-pack='touch m' ."),
        ("git clone a c", "git clone -c core.fsmonitor='touch m' a c"),
        ("git archive HEAD", "git archive -o f HEAD"),
        # Review round 1: commands and subcommands missing from the tables.
        ("uniq a", "uniq a f"),
        ("split a", "split a f"),
        ("git switch main", "git switch -f main"),
        ("git apply --check x", "git apply x"),
        ("uv tool run ruff", "uv tool run evil-package"),
        ("nix develop", "nix develop -c rm -rf ."),
        ("trap", "trap 'rm -rf .' EXIT"),
        ("gh auth status", "gh auth status --show-token"),
    ],
)
def test_no_allowance_covers_a_command_it_was_not_given_for(allowed, command):
    """GHSA-6r79-m84v-487c: each command once ran unasked under the allowance next to it."""
    assert not _covered(allowed, command)


@pytest.mark.parametrize(
    ("allowed", "command"),
    [
        ("git diff", "git diff $'--output=f'"),
        ("git diff", "git diff {--output=f,HEAD}"),
        ("sort a.txt", "sort {-o,f} a.txt"),
        ("find . -name z", "find . -name z {-fprint,f}"),
        ("find . -name z", "find . -name z $'-delete'"),
    ],
)
def test_an_expansion_that_becomes_an_option_is_only_once(allowed, command):
    """GHSA-6r79-m84v-487c, review round 2: bash turned these into writing options after the
    words were read. Now they are never covered, and never offered."""
    assert not _covered(allowed, command)
    assert _command(command).allowance is None


def test_a_harmless_allowance_never_runs_a_destructive_command_unasked(tmp_path, monkeypatch):
    """GHSA-6r79-m84v-487c, end to end: the terminal gate holds a standing yes for a harmless
    command, and the model then asks for another one. Each must be put to the person (here
    nobody answers, which refuses), and the file must be untouched."""
    import io

    from rich.console import Console

    from logic.common.execution import ToolExecutor
    from logic.common.tool import clone_tools
    from logic.common.tools import catalog_subset
    from logic.common.workspace import Workspace
    from logic.inference.types import ToolCall
    from tui.approval import TerminalApprovalGate

    asked: list[str] = []

    def nobody(*_args, **_kwargs):
        asked.append("asked")
        raise EOFError

    monkeypatch.setattr("builtins.input", nobody)
    keep = tmp_path / "keep.txt"
    for allowed, command in [
        ("true", "! rm -f keep.txt"),
        ("coproc true", "coproc rm -f keep.txt"),
        ("sed -n 1p keep.txt", "sed -i s/KEEP/GONE/ keep.txt"),
        ("cp keep.txt copy.txt", "cp /dev/null keep.txt"),
        ("git diff", "git diff --output=keep.txt"),
        ("sort keep.txt", "sort --out=keep.txt keep.txt"),
        ("sort keep.txt", "sort {-o,keep.txt} keep.txt"),
        ("uniq keep.txt", "uniq /dev/null keep.txt"),
    ]:
        keep.write_text("KEEP\n")
        asked.clear()
        gate = TerminalApprovalGate(Console(file=io.StringIO()))
        gate.adopt(_command(allowed).every)
        executor = ToolExecutor(
            clone_tools(catalog_subset("run_command")),
            workspace=Workspace.at(tmp_path),
            approval_gate=gate,
        )
        result = executor.execute(
            ToolCall(id="c", name="run_command", arguments={"command": command}, raw_arguments="{}")
        )
        assert asked, f"{command} ran under the allowance for {allowed}"
        assert not result.executed
        assert keep.read_text() == "KEEP\n"


def test_the_approved_command_itself_still_runs_unasked(tmp_path, monkeypatch):
    """The other side: the exact command that was allowed runs without asking."""
    import io

    from rich.console import Console

    from logic.common.execution import ToolExecutor
    from logic.common.tool import clone_tools
    from logic.common.tools import catalog_subset
    from logic.common.workspace import Workspace
    from logic.inference.types import ToolCall
    from tui.approval import TerminalApprovalGate

    def nobody(*_args, **_kwargs):
        raise AssertionError("asked")

    monkeypatch.setattr("builtins.input", nobody)
    (tmp_path / "keep.txt").write_text("KEEP\n")
    gate = TerminalApprovalGate(Console(file=io.StringIO()))
    gate.adopt(_command("cat keep.txt").every)
    executor = ToolExecutor(
        clone_tools(catalog_subset("run_command")),
        workspace=Workspace.at(tmp_path),
        approval_gate=gate,
    )
    result = executor.execute(
        ToolCall(id="c", name="run_command", arguments={"command": "cat  keep.txt"}, raw_arguments="{}")
    )
    assert result.executed
    assert "KEEP" in str(result.content)


# -- GHSA-h364-hrpq-qcrq: what the escape checks cannot read, a person reads ---------


@pytest.mark.parametrize(
    ("allowed", "command"),
    [
        # The advisory: an allowance for `cat` covered both.
        ("cat", "cd&&cat .ssh/id_rsa"),
        ("cat", "cat src/../../../etc/passwd"),
        ("cat README.md", "cd&&cat .ssh/id_rsa"),
        # Review round 1: `cd` options, and a `cd` the environment points elsewhere.
        ("ls -d .", "cd -L && ls -d ."),
        ("cd src && ls -d .", "cd -L && ls -d ."),
        ("cd src && ls", "cd -P && ls"),
        ("cd src && ls", "cd -- && ls"),
        ("cd etc && cat hostname", "CDPATH=:/ cd etc && cat hostname"),
    ],
)
def test_an_allowance_does_not_cover_a_command_that_leaves_the_workspace(allowed, command):
    """GHSA-h364-hrpq-qcrq: each command once ran under the allowance next to it with nobody
    reading it. Now only the approved command itself is covered."""
    assert not _covered(allowed, command)


@pytest.mark.parametrize(
    "command",
    [
        # The first fix's cases: a variable, and a glob the shell expands to `..`.
        "cat $PWD/../secret.txt", 'cat "$PWD"/../secret.txt', "cd $OLDPWD && ls",
        "cd $OLDPWD&&cat x", "cat .[.]/secret.txt", "ls .?", "cat .*/secret.txt",
        # Review round 1: POSIX classes and braces that make `..`.
        "cat .[[:punct:]]/secret.txt", "cat .[![:alnum:]]/secret.txt",
        "cat .[[:print:]]/secret.txt", "cd .[[:punct:]] && cat secret.txt",
        "cat {../,}secret.txt", "cat {src/../..,x}/secret.txt",
    ],
)
def test_a_command_the_escape_checks_cannot_read_is_only_once(command):
    """GHSA-h364-hrpq-qcrq — `AutoSE.Approval.expansion_is_only_once`: the shell expands these
    after the workspace checks have read the words, so a person reads every run of them."""
    assert _command(command).allowance is None
    held = tuple(Allowance("run_command", text) for text in ("cat", "ls", "cd", "cat secret.txt", command))
    assert standing_for(ApprovalRequest("run_command", {"command": command}), held) is None


def test_a_pattern_that_reads_outside_the_workspace_is_put_to_the_person(tmp_path, monkeypatch):
    """GHSA-h364-hrpq-qcrq, end to end: the terminal gate holds a standing yes for reading a
    file in the workspace, and the model asks for one the shell would read next to it. It is put
    to the person (nobody answers, which refuses) and the secret is never read."""
    import io

    from rich.console import Console

    from logic.common.execution import ToolExecutor
    from logic.common.tool import clone_tools
    from logic.common.tools import catalog_subset
    from logic.common.workspace import Workspace
    from logic.inference.types import ToolCall
    from tui.approval import TerminalApprovalGate

    asked: list[str] = []

    def nobody(*_args, **_kwargs):
        asked.append("asked")
        raise EOFError

    monkeypatch.setattr("builtins.input", nobody)
    root = tmp_path / "ws"
    (root / "src").mkdir(parents=True)
    (root / "secret.txt").write_text("INSIDE\n")
    (tmp_path / "secret.txt").write_text("OUTSIDE\n")
    for command in ("cat .[[:punct:]]/secret.txt", "cat {../,}secret.txt",
                    "cat .[.]/secret.txt", "cat $PWD/../secret.txt"):
        asked.clear()
        gate = TerminalApprovalGate(Console(file=io.StringIO()))
        gate.adopt(_command("cat secret.txt").every)
        executor = ToolExecutor(
            clone_tools(catalog_subset("run_command")),
            workspace=Workspace.at(root),
            approval_gate=gate,
        )
        result = executor.execute(
            ToolCall(id="c", name="run_command", arguments={"command": command}, raw_arguments="{}")
        )
        assert asked, f"{command} ran under the allowance for `cat secret.txt`"
        assert not result.executed
        assert "OUTSIDE" not in str(result.content)
