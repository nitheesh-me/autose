"""Differential tests: the Lean model of DR-084 and DR-083 (`AutoSE.SmallModels`) against the
Python it mirrors. See `spec/AutoSEModel/SmallModels/`."""

from __future__ import annotations

import inspect
import os
import shlex
import types
import zlib
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import HealthCheck, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from .conftest import mirrors  # noqa: E402

SRC = Path(__file__).resolve().parents[2] / "src"

from logic.common import agent as agent_module  # noqa: E402
from logic.common import processes as processes_module  # noqa: E402
from logic.common.tools import shell  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.errors import MalformedToolCallError, WorkspaceEscapeError  # noqa: E402
from logic.inference.ollama_chat import OllamaChatModel, _NativeAccumulator  # noqa: E402
from logic.inference.openai_compatible import (  # noqa: E402
    OpenAICompatibleChatModel,
    _RepetitionCheck,
    _stop_if_repeating,
    _StreamAccumulator,
)
from logic.inference.registry import available_providers  # noqa: E402
from logic.inference.types import ToolCall  # noqa: E402
from logic.workflows import prompts  # noqa: E402
from logic.workflows.stages import STAGES  # noqa: E402

SETTINGS = settings(max_examples=300, deadline=None,
                    suppress_health_check=[HealthCheck.function_scoped_fixture])

#: Every top-level name `Path("/", first).exists()` is true for, plus `.` and `..`.
MACHINE = sorted(set(os.listdir("/")) | {".", ".."})


def _kind(message: str | None) -> str:
    if message is None:
        return "none"
    for needle, kind in (("home directory", "home"), ("absolute path", "absolute"),
                         ("parent path", "parent"), ("changes to a directory", "cd")):
        if needle in message:
            return kind
    raise AssertionError(message)


def _parts(path: Path) -> list[str]:
    return list(path.parts[1:])


# -- the shell check ---------------------------------------------------------------

OPERATORS = [";", "&&", "|", "||", "&", "(", ")", "<", ">", ">>"]


def _word_pool(root: Path) -> list[str]:
    return ["cat", "cd", "ls", "python3", "-c", "~", "~/x", "~/", "/etc/passwd", "/nonexistent/x",
            "/dev/null", "/dev/tcp/x", "..", "../x", "a/../..", "a/..", "sub", "sub/..", "-", "-P",
            "--file=/etc/x", "OUT=../y", "x=", "---a=/etc", "$HOME", "${HOME}/x",
            "print(10 / 2)", "/", "//", "/e*", "/./etc", "./a", "2>/dev/null", "'/api'",
            "-f/etc/passwd", "-cf/etc/x", "-o../x", "-t~/x", "-la", "-n5", "-f./a", "-I/nonexistent",
            "-f..", "--o/etc", "-/etc", "-é/etc", "-d/", "-F//", "-t/x", "-C/", "grep", "<", ">", "yash",
            ".", "sh", "bash", "-c", "-ec", "eval", "source",
            "cd; cat x", "cd ~/", "cat /etc/passwd", "open('/etc/passwd')", "a ~ b", "'~'",
            "~/x y", ".?", ".?/.?/etc", ".*", "*", "?.", ".[.]", "{..,a}", "{a,b}/x", "{/etc,x}",
            "file:///etc/passwd", "a:/etc/x", "x = 5 & ~3", "-P", "--", "\n",
            str(root / "a.txt"), str(root) + "/../x", str(root), str(root.parent), "cd"]


def _kind_of(message: str | None) -> str:
    if message is not None and "nested too deeply" in message:
        return "nested"
    if message is not None and "brace alternatives" in message:
        return "braces"
    return _kind(message)


def _recording(call):
    """Run *call* with `_shell_words` and `_HOME_VAR` recorded: the oracles the model takes."""
    table: dict[str, list[str]] = {}
    homes: set[str] = set()
    real_words, real_home = shell._shell_words, shell._HOME_VAR

    class Home:
        def search(self, text):
            found = real_home.search(text)
            if found:
                homes.add(text)
            return found

    def words(text):
        table[text] = real_words(text)
        return table[text]

    real_handed = shell._refuse_handed_strings
    shell._shell_words, shell._HOME_VAR = words, Home()
    # The hand-off heuristic (DR-084.c914) reads program text, which the model does not:
    # it is out of the model's scope and tested on its own.
    shell._refuse_handed_strings = lambda *args, **kwargs: None
    try:
        result = call()
    finally:
        shell._shell_words, shell._HOME_VAR = real_words, real_home
        shell._refuse_handed_strings = real_handed
    return result, [[text, ws] for text, ws in table.items()], sorted(homes)


def _check_command(model, command, root, cwd, rooted):
    if rooted:
        want, table, homes = _recording(
            lambda: shell.refuse_escaping_command(command, root=root, cwd=cwd))
        lean_root, lean_base = _parts(root), _parts(cwd)
    else:
        want, table, homes = _recording(lambda: shell.refuse_escaping_command(command))
        lean_root, lean_base = None, []
    got = model("small_refuse_command", command=command, words_of=table, home_in=homes,
                machine=MACHINE, root=lean_root, base=lean_base)
    assert got == _kind_of(want), (command, table)


@mirrors("logic.common.tools.shell.refuse_escaping_command")
@mirrors("logic.common.tools.shell._refuse_command")
@mirrors("logic.common.tools.shell._refuse_word")
@mirrors("logic.common.tools.shell._candidates")
@mirrors("logic.common.tools.shell._glued_value")
@mirrors("logic.common.tools.shell._runs_a_shell")
@mirrors("logic.common.tools.shell._unmask")
@mirrors("logic.common.tools.shell._lands_inside")
@mirrors("logic.common.tools.shell._resolve")
@mirrors("logic.common.tools.shell._refuse_inner_text")
@mirrors("logic.common.tools.shell._cd_target")
@mirrors("logic.common.tools.shell._as_parents")
@mirrors("logic.common.tools.shell._brace_alternatives")
@mirrors("logic.common.tools.shell._scripts_run_by_a_shell")
@mirrors("logic.common.tools.shell._is_shell")
@SETTINGS
@given(data=st.data(), rooted=st.booleans(), in_sub=st.booleans())
def test_refuse_escaping_command(model, tmp_path, data, rooted, in_sub):
    root = (tmp_path / "ws").resolve()
    (root / "sub").mkdir(parents=True, exist_ok=True)
    pool = _word_pool(root)
    items = data.draw(st.lists(st.one_of(st.sampled_from(pool), st.sampled_from(OPERATORS)),
                               min_size=1, max_size=6))
    command = " ".join(w if w in OPERATORS else shlex.quote(w) for w in items)
    cwd = (root / "sub") if in_sub else root
    _check_command(model, command, root, cwd, rooted)


@mirrors("logic.common.tools.shell.refuse_escaping_command")
@SETTINGS
@given(words=st.lists(st.sampled_from([
    "cat", "cd", "ls", "-c", "~", "/etc/passwd", "..", "a/..", "sub", "-P", "$HOME", "x=1",
    "print(10 / 2)", "-f/etc/x", ".?", ".?/x", "{..,a}", "{a,b}", "-", "--"]), max_size=6),
    home_var=st.booleans())
def test_refuse_over_words(model, tmp_path, words, home_var):
    """The words-level check (`refuse`) against `_refuse_command`'s two loops."""
    root = (tmp_path / "ws").resolve()
    (root / "sub").mkdir(parents=True, exist_ok=True)
    real_words, real_home = shell._shell_words, shell._HOME_VAR

    class Home:
        def search(self, text):
            return home_var

    shell._shell_words, shell._HOME_VAR = (lambda text: list(words)), Home()
    try:
        want = shell._refuse_command("x", root, root, 4)
    finally:
        shell._shell_words, shell._HOME_VAR = real_words, real_home
    got = model("small_refuse", words=words, home_var=home_var, machine=MACHINE,
                root=_parts(root), base=_parts(root))
    assert got == _kind_of(want), words


LINES = st.lists(st.sampled_from([
    "cat <<EOF", "cat <<-EOF", "python3 - <<'EOF'", 'sh << "END"', "echo '<<X'", "cat <<<word",
    "x=$((1<<2))", "EOF", "  EOF  ", "\tEOF", "END", "X", "XY", "word", "2", "cat /etc/passwd",
    "print(1)", "print(open('/etc/passwd'))", "a <<A <<B", "A", "B", "<<", "<<-", "<<'Q", "Q'",
    "cat <<X'Y'", "echo $'\\' <<X'", "echo hi # <<X", "cat <<'E' | sh", "E", "cd", "cd sub",
    "cat > a.sh <<E", "sh a.sh", "bash -c 'cd; ls'", "eval 'cat /etc/passwd'", 'echo "<<X"',
    "cat ../x", "ls .?/x", "node -e \"require('../x')\"", "x \\", "tee f <<E",
    "cat <<'E '", "E ", "cat <<E\\", 'cat <<"A\\"B"', 'A"B', "echo a \\", "# <<X",
    "echo hi # don't", "echo 'cd ~; pwd' | sh", "cat <<'E' | xargs cat", ". ./x.sh",
    "cat <<$'E'", "find . -name '.*'", "grep cd /etc/passwd", "x;cd /;cat etc/passwd",
    "echo x\\\\", "ls .*", "ls '.*'", "cat <<'E' > >(xargs cat)", "if true; then . ./x.sh; fi",
    "x=1 . ./x.sh", "sh -c 'ls .*'", "print(glob.glob('.*'))", "python3 - <<'E'",
    "printf 'cd ~' | command . /dev/stdin", "2>/dev/null . /dev/stdin", "grep -rn x .", "grep -rn x . src/", "ls . foo", "2>&1 . /dev/stdin", "command -p . x", ">&2 . x",
    "echo hi >&2", "git -c a.b='x y' log", "git config a.b", "GIT_PAGER='x y' git log", "/usr/bin/git log"]), max_size=8)


@mirrors("logic.common.tools.shell._mask_quoted_globs")
@SETTINGS
@given(text=st.text(alphabet="a.*?[{'\"\\ /", max_size=12))
def test_mask_quoted_globs(model, text):
    assert model("small_mask_globs", text=text) == shell._mask_quoted_globs(text)


@mirrors("logic.common.tools.shell._split_heredocs")
@mirrors("logic.common.tools.shell._delimiter")
@mirrors("logic.common.tools.shell._heredoc_program")
@mirrors("logic.common.tools.shell._strip_heredocs")
@SETTINGS
@given(lines=LINES)
def test_split_heredocs(model, lines):
    command = "\n".join(lines)
    (text, bodies), table, _ = _recording(lambda: shell._split_heredocs(command))
    got = model("small_split_heredocs", command=command, words_of=table)
    assert got == {"text": text, "bodies": [list(b) for b in bodies]}, command


@mirrors("logic.common.tools.shell.refuse_escaping_command")
@SETTINGS
@given(lines=LINES, rooted=st.booleans())
def test_refuse_command_with_heredocs(model, tmp_path, lines, rooted):
    root = (tmp_path / "ws").resolve()
    (root / "sub").mkdir(parents=True, exist_ok=True)
    _check_command(model, "\n".join(lines), root, root, rooted)


# -- Workspace.resolve -------------------------------------------------------------

@mirrors("logic.common.workspace.Workspace.resolve")
@SETTINGS
@given(data=st.data(), absolute=st.booleans())
def test_workspace_resolve(model, tmp_path, data, absolute):
    root = (tmp_path / "ws").resolve()
    (root / "sub").mkdir(parents=True, exist_ok=True)
    (root / "a.py").write_text("x")
    prefix = data.draw(st.sampled_from([[], _parts(root), _parts(root)[:-1],
                                        _parts(root)[:-1] + ["x", ".."] + _parts(root)[-1:]]))
    tail = data.draw(st.lists(st.sampled_from(["a.py", "sub", "..", ".", "x", ""]), max_size=4))
    path = ("/" if absolute else "") + "/".join(prefix + tail)
    exists = (root / path).exists() if not path.startswith("/") else True
    try:
        want: list[str] | None = _parts(Workspace(root).resolve(path))
    except WorkspaceEscapeError:
        want = None
    got = model("small_ws_resolve", root=_parts(root), exists=exists, path=path)
    assert got == want, path


# -- the repetition stop -----------------------------------------------------------

CHUNKS = st.lists(st.one_of(
    st.text(alphabet="abcdefghij klmnop\n", min_size=1, max_size=400),
    st.integers(min_value=1, max_value=40).map(lambda n: "x1 = 1\n" * n),
    st.integers(min_value=50, max_value=400).map(lambda n: "".join(chr(97 + (i * 7919) % 26)
                                                                   for i in range(n)))),
    max_size=30)


#: Both readers' accumulators, and how each wraps one chunk of reply text (#69).
READERS = {
    "sse": (_StreamAccumulator, lambda text: {"choices": [{"delta": {"content": text}}]}),
    "ollama": (_NativeAccumulator, lambda text: {"message": {"content": text}, "done": False}),
}


@mirrors("logic.inference.openai_compatible._RepetitionCheck.repeating")
@mirrors("logic.inference.openai_compatible._stop_if_repeating")
@mirrors("logic.inference.openai_compatible.OpenAICompatibleChatModel.stream")
@mirrors("logic.inference.ollama_chat.OllamaChatModel.stream")
@pytest.mark.parametrize("reader", sorted(READERS))
@SETTINGS
@given(chunks=CHUNKS)
def test_repeating(model, reader, chunks):
    make, wrap = READERS[reader]
    acc = make()
    want = None
    steps = []
    written = ""
    for index, chunk in enumerate(chunks):
        acc.absorb(wrap(chunk))
        written += chunk
        recent = written[-1500:].encode("utf-8", "replace")
        below = len(zlib.compress(recent, 6)) < 0.12 * len(recent)
        steps.append([len(chunk), below])
        if want is None:
            try:
                _stop_if_repeating(acc)
            except MalformedToolCallError:
                want = index
    got = model("small_stops_at", steps=steps)
    # Python stops at the first index; the model reports the same first index.
    assert got == want


# -- numbers in errors ---------------------------------------------------------------

RESULTS = st.lists(st.builds(
    lambda head, number, tail: f"{head}{number}{tail}",
    st.sampled_from(["Error: no process p", "error x", "Refused: call ", "ok p", "  Not run ",
                     "Output line ", "ERROR "]),
    st.sampled_from(["", "1", "12", "473", "474", "007", "3 4"]),
    st.sampled_from(["", " here", "-x", "/y", " and p9"])), min_size=1, max_size=6)


@mirrors("logic.common.agent.BaseAgent._is_new_evidence")
@mirrors("logic.common.agent._is_error_result")
@SETTINGS
@given(results=RESULTS)
def test_new_evidence(model, results):
    seen: set[str] = set()
    call = types.SimpleNamespace(name="process_output")
    want = [agent_module.BaseAgent._is_new_evidence(None, call, r, seen) for r in results]
    assert model("small_new_evidence", tool="process_output", results=results) == want


# -- facts -------------------------------------------------------------------------------

def _flat(text: str) -> str:
    return " ".join(text.split())


def compute_facts() -> dict:
    run_src = inspect.getsource(shell.run_command)
    launch_src = inspect.getsource(processes_module.BackgroundProcess.launch)
    processes_src = inspect.getsource(processes_module)
    execute, plan = _flat(prompts.EXECUTE_PROMPT), _flat(prompts.PLAN_PROMPT)
    staged_src = (SRC / "logic/workflows/staged.py").read_text(encoding="utf-8")
    return {
        "provider_models": [[p.name, p.chat_model.__name__]
                            for p in available_providers().values()],
        "stream_checks": [[cls.__name__, "_stop_if_repeating(" in inspect.getsource(cls.stream)]
                          for cls in (OpenAICompatibleChatModel, OllamaChatModel)],
        "shared_check": {
            "sse_accumulator": issubclass(_StreamAccumulator, _RepetitionCheck),
            "native_accumulator": issubclass(_NativeAccumulator, _RepetitionCheck),
            "sse_keeps_shared_repeating": "repeating" not in vars(_StreamAccumulator),
            "native_keeps_shared_repeating": "repeating" not in vars(_NativeAccumulator),
        },
        "native_args": {
            "written_parts_reads_raw_arguments":
                "call.raw_arguments" in inspect.getsource(_NativeAccumulator._written_parts),
            "object_arguments_dumped_as_json":
                "raw_arguments=json.dumps(raw" in _flat(inspect.getsource(ToolCall.from_payload)),
        },
        "child": {
            "run_stdin_devnull": "stdin=subprocess.DEVNULL" in run_src,
            "run_errors_replace": 'errors="replace"' in run_src,
            "background_stdin_devnull": "stdin=subprocess.DEVNULL" in launch_src,
            "background_errors_replace": 'errors="replace"' in processes_src,
        },
        "dr083": {
            "execute_nothing_checks": "Nothing checks your work after you" in execute,
            "execute_against_request":
                "check it against the original request, not only the plan" in execute,
            "execute_run_and_fix": "run what you changed and fix what fails" in execute,
            "execute_no_scratch":
                "Leave no test data or scratch files behind in the user's files" in execute,
            "execute_says_later_verify": "later stage will verify" in execute,
            "execute_findings_paragraph": "finding sent back to you" in execute,
            "plan_missing_file":
                "does not exist yet is part of the plan, not a reason to stop" in plan,
            "init_requires_validate": "has no validation stage to gate on" in staged_src,
            "validate_registered": "validate" in STAGES,
            "verdict_module": (SRC / "logic/workflows/verdict.py").is_file(),
        },
    }


@mirrors("logic.inference.ollama_chat.OllamaChatModel.stream")
@mirrors("logic.inference.ollama_chat._NativeAccumulator._written_parts")
@mirrors("logic.common.tools.shell.run_command")
def test_facts_match_source(model):
    facts = model("small_facts")
    assert facts == compute_facts()


def test_constructor_takes_stages_without_validate():
    """DR-083.c4: `StagedWorkflow` accepts a stage list with no Validate."""
    from logic.workflows.staged import StagedWorkflow
    StagedWorkflow("craft", ["plan", "execute"])
    StagedWorkflow("forge", ["design", "plan", "execute"])
