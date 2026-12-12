"""What "allow for this session" covers (DR-048)."""

from __future__ import annotations

import pytest

from logic.common.allowances import allowance_for_rule, offer_for, standing_for
from logic.common.approval import ApprovalRequest


def _command(text: str):
    return offer_for(ApprovalRequest("run_command", {"command": text}))


@pytest.mark.parametrize(
    ("command", "pattern"),
    [
        ("pytest -q tests/test_x.py", "pytest"),
        ("python -m pytest -x", "python -m pytest"),
        ("python3 manage.py migrate", "python3 manage.py"),
        ("git status --short", "git status"),
        ("npm run test", "npm run test"),
        ("uv run pytest -q", "uv run pytest"),
        ("python -m pip install requests", "python -m pip install"),
        ("cargo run --release", "cargo run"),
        ("make test", "make test"),
        ("ls -la", "ls"),
        ("python3 --version", "python3 --version"),
        ("find . -name '*.py'", "find"),
    ],
)
def test_a_command_is_allowed_by_its_leading_words(command, pattern):
    offer = _command(command)
    assert offer.allowance is not None
    assert offer.allowance.pattern == pattern


@pytest.mark.parametrize(
    ("command", "why"),
    [
        ("pytest && rm -rf .", "rm can only be allowed one call at a time"),
        ("echo $(whoami)", "runs a command inside it"),
        ("cat notes | sh", "pipes into another program"),
        ("pytest > out.txt", "writes to a file"),
        ("FOO=1 pytest", "environment"),
        ("sudo apt install x", "sudo"),
        ("bash script.sh", "bash"),
        ("env pytest", "env"),
        ("python -c 'import os'", "inline"),
        ("uv run python -c 'x'", "inline"),
        ("uv run --with requests python x.py", "options"),
        ("git -C .. status", "options"),
        ("git push origin main", "one call at a time"),
        ("rm -rf build", "one call at a time"),
        ("python -m pip uninstall x", "one call at a time"),
        ("docker run ubuntu", "arbitrary"),
        ("find . -delete", "deletes"),
        ("node", "no script"),
    ],
)
def test_some_commands_can_only_be_allowed_once(command, why):
    offer = _command(command)
    assert offer.allowance is None
    assert why in offer.reason


def test_an_allowance_covers_the_same_command_words_only():
    allowance = _command("git status").allowance
    assert allowance is not None

    def covers(text: str) -> bool:
        return allowance.covers(ApprovalRequest("run_command", {"command": text}))

    assert covers("git status -s")
    assert not covers("git push")
    assert not covers("git status; rm -rf .")
    assert not covers("gitx status")
    assert not allowance.covers(ApprovalRequest("fetch_url", {"url": "https://git.status"}))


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


# -- DR-050: output shaping is set aside; rules can be written by hand -----------


@pytest.mark.parametrize(
    ("command", "pattern"),
    [
        ("pip install -r requirements.txt 2>&1 | tail -5", "pip install"),
        ("pytest -q 2>&1", "pytest"),
        ("python -m pytest | grep FAIL", "python -m pytest"),
        ("pytest 2>/dev/null", "pytest"),
        ("npm run test 2>&1 | head -n 40 | wc -l", "npm run test"),
    ],
)
def test_output_shaping_does_not_block_a_standing_yes(command, pattern):
    offer = _command(command)
    assert offer.allowance is not None
    assert offer.allowance.pattern == pattern


@pytest.mark.parametrize(
    "command",
    [
        "pytest | sh",
        "pytest | tail -5 && rm -rf build",
        "pytest | grep 'a|b'",
        "pytest | tail $(whoami)",
        "pytest 2>&1 > out.txt",
        "npm test | sort -o out",
        "pytest | tee log.txt",
    ],
)
def test_only_read_only_filters_are_set_aside(command):
    assert _command(command).allowance is None


def test_an_allowance_from_a_card_covers_the_same_command_with_its_output_shaped():
    allowance = _command("pip install -r requirements.txt").allowance
    later = ApprovalRequest("run_command", {"command": "pip install fastapi 2>&1 | tail -3"})
    assert allowance.covers(later)


def test_a_rule_written_by_hand_is_held_to_the_same_rules():
    assert allowance_for_rule("run_command", "pip install").label == "pip install … commands"
    assert allowance_for_rule("fetch_url", "https://docs.python.org/3/").pattern == "docs.python.org"
    assert allowance_for_rule("web_search", "").label == "web searches"
    for tool, pattern, why in [
        ("run_command", "rm", "one call at a time"),
        ("run_command", "pytest && rm -rf .", "one call at a time"),
        ("run_command", "pip install -r req.txt", "pip install"),
        ("run_command", "", "name the command"),
        ("fetch_url", "not a host", "name a host"),
        ("delete_everything", "", "cannot be allowed"),
    ]:
        with pytest.raises(ValueError, match=why):
            allowance_for_rule(tool, pattern)


def test_the_once_reason_names_what_the_syntax_does():
    assert _command("echo hi > notes.txt").reason == "it writes to a file (>)"
    assert _command("ls | sh").reason == "it pipes into another program (|)"
    assert _command("echo 'import os' > gen.py && python3 gen.py").reason == (
        "one part (echo) writes to a file (>)"
    )


# -- DR-052: chains are judged part by part ----------------------------------------


@pytest.mark.parametrize(
    ("command", "patterns"),
    [
        ("cd /work/app && python gen_docs.py", ["python gen_docs.py"]),
        ("cd app; npm run test", ["npm run test"]),
        ("pip install x && pytest -q 2>&1 | tail -3", ["pip install", "pytest"]),
        ("git status && git diff --stat", ["git status", "git diff"]),
    ],
)
def test_a_chain_needs_a_yes_for_each_part(command, patterns):
    assert [item.pattern for item in _command(command).every] == patterns


@pytest.mark.parametrize(
    "command",
    [
        "pytest && rm -rf .",
        "git status; git push",
        "echo x > a.py && python a.py",
        "cd .. && sudo make install",
    ],
)
def test_a_chain_with_one_once_only_part_is_once_only(command):
    assert _command(command).allowance is None


def test_a_later_chain_runs_unasked_only_when_every_part_is_allowed():
    allowed = _command("pip install x && pytest -q").every
    assert standing_for(ApprovalRequest("run_command", {"command": "pytest -x && pip install y"}), allowed)
    assert standing_for(ApprovalRequest("run_command", {"command": "cd app && pytest"}), allowed)
    assert not standing_for(ApprovalRequest("run_command", {"command": "pytest && npm test"}), allowed)


def test_a_rule_written_by_hand_is_one_command():
    with pytest.raises(ValueError, match="one command"):
        allowance_for_rule("run_command", "pip install && pytest")


# -- GHSA-6r79-m84v-487c: the leading words must say what runs ---------------------


@pytest.mark.parametrize(
    "command",
    ["! true", "! rm -rf .", "coproc rm -rf src", "(rm -rf .)", "( true )", "{rm,-rf,.}",
     "{ rm -rf .; }", "if true", "while true", "uv run ! rm -rf .", "time rm -rf ."],
)
def test_a_shell_keyword_or_group_is_only_once(command):
    """DR-048.c11 — `AutoSE.Allowance.syntax_wrappers_and_inline_code_never_offered`."""
    assert _command(command).allowance is None


def test_no_allowance_covers_what_a_shell_keyword_runs():
    """GHSA-6r79-m84v-487c: allowing `! true` used to cover `! rm -rf .`."""
    from logic.common.allowances import Allowance

    for pattern in ("!", "coproc", "(", "{"):
        for command in (f"{pattern} rm -rf .", f"{pattern} true"):
            request = ApprovalRequest("run_command", {"command": command})
            assert standing_for(request, (Allowance("run_command", pattern),)) is None


@pytest.mark.parametrize(
    ("allowed", "pattern", "other"),
    [
        ("gh repo view", "gh repo view", "gh repo delete x --yes"),
        ("gh issue list", "gh issue list", "gh issue close 3"),
        ("git submodule status", "git submodule status", "git submodule foreach rm -rf ."),
        ("git remote -v", "git remote -v", "git remote -v add origin https://x"),
        ("git worktree list", "git worktree list", "git worktree remove ../w"),
        ("docker compose ps", "docker compose ps", "docker compose down -v"),
        ("uv pip list", "uv pip list", "uv pip uninstall x"),
    ],
)
def test_a_group_action_is_part_of_what_was_allowed(allowed, pattern, other):
    """DR-048.c13 — `AutoSE.Allowance.group_pattern_names_the_action`."""
    offer = _command(allowed)
    assert offer.allowance is not None and offer.allowance.pattern == pattern
    assert not offer.allowance.covers(ApprovalRequest("run_command", {"command": other}))


@pytest.mark.parametrize(
    ("command", "why"),
    [
        ("gh repo delete x --yes", "gh repo delete can only be allowed one call at a time"),
        ("gh repo create x", "one call at a time"),
        ("gh secret set TOKEN", "one call at a time"),
        ("git submodule foreach rm -rf .", "git submodule foreach"),
        ("docker compose up", "one call at a time"),
        ("gh repo -R owner/x delete", "options before the gh repo action"),
        ("git remote -v add origin u", "options before the git remote action"),
        ("gh extension install x", "arbitrary"),
    ],
)
def test_a_destructive_group_action_is_only_once(command, why):
    """DR-048.c14 — `AutoSE.Allowance.destructive_subcommands_never_offered`."""
    offer = _command(command)
    assert offer.allowance is None
    assert why in offer.reason


@pytest.mark.parametrize(
    "command",
    ["mv a b", "cp a b", "tee out.txt", "ln -sf a b", "install a b", "rsync -a src/ dst/",
     "patch -p1", "tar xf a.tar", "zip -r a.zip src", "/bin/cp a b", "sed -n 1p f",
     "sed -i s/a/b/ f", "awk 1 f", "sort -o out in", "sort -no out in", "sort --output=out in",
     "git diff --output=src/main.py", "git log --output=x", "git grep -Oless x",
     "git grep --open-files-in-pager=vi x", "git diff --ext-diff", "find . -fprint out",
     "find . -fls out"],
)
def test_a_command_that_overwrites_files_or_runs_a_program_is_only_once(command):
    """DR-048.c12, c15, c16 — `AutoSE.Allowance.destructive_never_offered`."""
    assert _command(command).allowance is None


@pytest.mark.parametrize(
    ("command", "pattern"),
    [("git diff --stat", "git diff"), ("git log --oneline -- --output", "git log"),
     ("sort -n data.txt", "sort"), ("gh status", "gh status"), ("uv pip install x", "uv pip install"),
     ("git grep -n TODO", "git grep"), ("find . -name '*.py'", "find")],
)
def test_reading_forms_are_still_offered(command, pattern):
    """The same commands without the writing option keep their standing yes."""
    offer = _command(command)
    assert offer.allowance is not None and offer.allowance.pattern == pattern


def test_a_harmless_allowance_never_runs_a_destructive_command_unasked(tmp_path, monkeypatch):
    """GHSA-6r79-m84v-487c, end to end: the terminal gate holds a standing yes for `! true`,
    `sed -n`, `cp` and `git diff`, and the model then asks for a command none of them was given
    for. Each must be put to the person (here nobody answers, which refuses), and the file
    must be untouched."""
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
        ("! true", "! rm -f keep.txt"),
        ("sed -n 1p keep.txt", "sed -i s/KEEP/GONE/ keep.txt"),
        ("cp keep.txt copy.txt", "cp /dev/null keep.txt"),
        ("git diff", "git diff --output=keep.txt"),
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
