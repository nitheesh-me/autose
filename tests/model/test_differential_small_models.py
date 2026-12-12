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
            str(root / "a.txt"), str(root) + "/../x", str(root), str(root.parent), "cd",
            ".[.]", ".[.]/x", "sub/.?", ".*", "*", "?.", ".{.,}/x", "sub/{..,x}/..", "a.{py,txt}"]


@mirrors("logic.common.tools.shell.refuse_escaping_command")
@mirrors("logic.common.tools.shell._refuse_word")
@mirrors("logic.common.tools.shell._candidates")
@mirrors("logic.common.tools.shell._lands_inside")
@mirrors("logic.common.tools.shell._resolve")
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
    if rooted:
        want = shell.refuse_escaping_command(command, root=root, cwd=cwd)
        lean_root, lean_base = _parts(root), _parts(cwd)
    else:
        want = shell.refuse_escaping_command(command)
        lean_root, lean_base = None, []
    words = shell._words(command)
    home_var = bool(shell._HOME_VAR.search(shell._strip_heredocs(command)))
    segments = {part for word in words for value in (word, word.split("=", 1)[-1])
                for part in value.split("/")}
    parent_like = sorted(part for part in segments if shell._could_be_parent(part))
    got = model("small_refuse", words=words, home_var=home_var, machine=MACHINE,
                root=lean_root, base=lean_base, parent_like=parent_like)
    assert got == _kind(want), (command, words)


LINES = st.lists(st.sampled_from([
    "cat <<EOF", "cat <<-EOF", "python3 - <<'EOF'", 'sh << "END"', "echo '<<X'", "cat <<<word",
    "x=$((1<<2))", "EOF", "  EOF  ", "END", "X", "word", "2", "cat /etc/passwd", "print(1)",
    "a <<A <<B", "A", "B", "<<", "<<-", "<<'Q", "Q'"]), max_size=8)


@mirrors("logic.common.tools.shell._strip_heredocs")
@SETTINGS
@given(lines=LINES)
def test_strip_heredocs(model, lines):
    want = shell._strip_heredocs("\n".join(lines))
    got = model("small_strip_heredocs", lines=lines)
    assert "\n".join(got) == want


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
