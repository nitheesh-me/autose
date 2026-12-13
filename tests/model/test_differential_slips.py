"""Differential tests for the DR-085 mirrors (`AutoSE.Tools.Slips`).

Each test runs the Python on generated inputs and the Lean model on the same inputs (in the
abstract form the model takes) and compares. The fact table is recomputed from the source.
"""

from __future__ import annotations

import functools
import json
import re
import subprocess
import types
import unicodedata
from pathlib import Path
from unittest import mock

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import HealthCheck, example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common import agent as agent_module  # noqa: E402
from logic.common.changes import track_changes  # noqa: E402
from logic.common.events import RecordingEventSink  # noqa: E402
from logic.common.processes import ProcessManager  # noqa: E402
from logic.common.tools import (  # noqa: E402  # noqa: E402
    background,
    catalog_subset,
    editing,
    filesystem,
    invisible,
    shell,
    syntax,
)
from logic.common.tools.background import process_output  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.requirements import RequirementsFormatError, parse_requirements  # noqa: E402
from logic.workflows import stages as stages_module  # noqa: E402
from logic.workflows.staged import asks_for_no_changes  # noqa: E402
from tests.model.conftest import mirrors  # noqa: E402
from tests.support.fakes import ScriptedChatModel, answer, calls, tool_call  # noqa: E402

SRC = Path(__file__).resolve().parents[2] / "src"
SETTINGS = settings(max_examples=150, deadline=None,
                    suppress_health_check=[HealthCheck.function_scoped_fixture])


# -- DR-085.1: the wait ---------------------------------------------------------


@mirrors("logic.common.tools.background._wait_seconds")
@SETTINGS
@given(wait=st.one_of(st.none(), st.integers(min_value=-1000, max_value=5000)))
def test_wait_seconds(model, wait):
    assert model("slips_wait_seconds", wait=wait) == int(background._wait_seconds(wait))


class _Process:
    def __init__(self, running: bool, lines: int, shown: int) -> None:
        self.id, self.command, self.started_at = "p1", "run.py", 0.0
        self.running, self.alive, self.exit_code = running, running, None if running else 0
        self.status = "running" if running else "exited"
        self.line_count, self.shown_lines = lines, shown
        self.waited = False

    def tail(self, count: int) -> list[str]:
        return [f"line {i}" for i in range(self.line_count)][-count:]

    def wait(self, seconds: float) -> bool:
        self.waited = True
        return False


@mirrors("logic.common.tools.background._wait_for_news")
@mirrors("logic.common.tools.background.process_output")
@SETTINGS
@given(running=st.booleans(), lines=st.integers(0, 5), shown=st.integers(0, 5))
def test_look(model, tmp_path, running, lines, shown):
    process = _Process(running, lines, shown)
    manager = types.SimpleNamespace(get=lambda _id: process)
    with mock.patch.object(background, "_WAIT_STEP_SECONDS", 0.001):
        out = process_output("p1", wait=0.002, workspace=Workspace(tmp_path), processes=manager)
    lean = model("slips_look", running=running, lines=lines, shown=shown)
    assert lean == {"waits": process.waited, "shown": process.shown_lines,
                    "still": background.STILL_WORKING in out}


# -- DR-085.2: the patient-wait budget, through the real agent loop -------------


class _Stage(agent_module.BaseAgent):
    name = "test-stage"

    def system_prompt(self) -> str:
        return "You are a test stage."


@pytest.mark.parametrize("running", [True, False])
@mirrors("logic.common.agent.BaseAgent._iterate")
def test_patient_waits_then_stall(model, tmp_path, running):
    """Identical looks at one process: where the guard ends the call, in Python and in Lean."""
    manager = ProcessManager()
    command = "sleep 30" if running else "sleep 4"
    started = shell.run_command(command, background=True, workspace=Workspace(tmp_path),
                                processes=manager)
    pid = re.search(r"as process (\w+)", started).group(1)
    if not running:
        manager.get(pid).wait(10)
    look = calls(tool_call("process_output", process_id=pid))
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel([look] * 40 + [answer("done")] * 3),
        tools=catalog_subset("process_output"),
        workspace=Workspace(tmp_path), events=events,
        tool_overrides={"process_output": functools.partial(
            process_output, processes=manager, wait=0)},
        max_tool_rounds=None,
    )
    try:
        agent.run("wait for it")
    finally:
        manager.stop_all()
    looks = [e for e in events.of_type("tool_called") if e.data.get("tool") == "process_output"]
    stalled = events.of_type("agent_stalled")
    assert stalled
    lean = model("slips_ends_at", looks=[[7, running]] * 40)
    assert len(looks) == lean


# -- DR-085.4: a command's own timeout -------------------------------------------


@mirrors("logic.common.tools.shell.own_timeout")
@mirrors("logic.common.tools.shell.run_command")
@SETTINGS
@given(limit=st.one_of(st.just(-1), st.integers(1, 900)),
       asked=st.one_of(st.none(), st.integers(0, 2000)))
def test_effective_limit(model, tmp_path, limit, asked):
    seen = {}

    def fake(*args, **kwargs):
        seen["timeout"] = kwargs.get("timeout")
        return subprocess.CompletedProcess(args, 0, "", "")

    command = "true" if asked is None else f"timeout {asked} true"
    with mock.patch.object(shell.subprocess, "run", fake):
        shell.run_command(command, timeout=limit, workspace=Workspace(tmp_path),
                          processes=ProcessManager())
    lean = model("slips_effective_limit", limit=None if limit == -1 else limit, asked=asked)
    assert lean == seen["timeout"]


# -- DR-085.5: what counts as a changed file -------------------------------------


#: A large file's content in `test_recorded`: past the 2 MiB snapshot cap, so before #162
#: `_file_digest` could not tell it; `big2` differs from `big` only in its last byte.
_BIG = {"big": b"a" * (3 * 1024 * 1024), "big2": b"a" * (3 * 1024 * 1024 - 1) + b"b"}


@mirrors("logic.common.changes.track_changes")
@mirrors("logic.common.changes._file_digest")
@SETTINGS
@given(result=st.sampled_from(["Wrote 1 line(s) to a.py", "Error: file not found: a.py",
                               "Edited 1 block(s) in a.py", "Error:", "error: x", ""]),
       before=st.sampled_from([None, "a", "b", "dir", "big", "big2"]),
       after=st.sampled_from(["a", "b", "big", "big2"]))
@example(result="Wrote 1 line(s) to a.py", before="big", after="big")
def test_recorded(model, tmp_path, result, before, after):
    """`before`: what a.py holds before the call (`None` absent, `dir` a directory, which
    cannot be read, `big`/`big2` 3 MiB); the handler then writes `after`, unless a.py is a
    directory."""
    import shutil

    def content(name):
        return _BIG.get(name, name.encode())

    target = tmp_path / "a.py"
    if target.is_dir():
        shutil.rmtree(target)
    target.unlink(missing_ok=True)
    if before == "dir":
        target.mkdir()
    elif before is not None:
        target.write_bytes(content(before))

    def handler(path="", **k):
        if before != "dir":
            target.write_bytes(content(after))
        return result

    seen: list[str] = []
    agent = _Stage(model=ScriptedChatModel([]), tools=catalog_subset("write_file"),
                   workspace=Workspace(tmp_path))
    agent.instrument("write_file", lambda _: handler)
    track_changes(agent, None, on_change=seen.append)
    agent._tools["write_file"].fn(path="a.py", content="x")

    def state(name):
        if name == "dir":
            return None
        if name is None:
            return "absent"
        return {"x": name, "big": name in _BIG}

    lean = model("slips_recorded", result=result, before=state(before),
                 after=state("dir" if before == "dir" else after))
    assert lean == bool(seen)


# -- DR-085.6: the syntax warning ------------------------------------------------


@mirrors("logic.common.tools.syntax.python_problem")
@mirrors("logic.common.tools.filesystem.write_file")
@SETTINGS
@given(suffix=st.sampled_from([".py", ".txt", ".pyi", ""]), parses=st.booleans(),
       append=st.booleans(), exists=st.booleans())
def test_write_warning(model, tmp_path, suffix, parses, append, exists):
    name = f"f{suffix}"
    target = tmp_path / name
    target.unlink(missing_ok=True)
    if exists:
        target.write_text("x = 1\n")
    text = "y = 2\n" if parses else "def f(\n"
    out = filesystem.write_file(name, text, append=append, workspace=Workspace(tmp_path))
    checked = model("slips_write_checked", append=append, exists=exists)
    warned = checked and model("slips_warns", suffix=suffix, parses=parses)
    assert ("no longer parses as Python" in out) == warned
    assert bool(syntax.python_problem(Path(name), text)) == model(
        "slips_warns", suffix=suffix, parses=parses)


#: The three texts `compile` gives up on, one per exception `python_problem` catches: a lone
#: surrogate (`UnicodeEncodeError`, a `ValueError`; JSON carries one in a tool argument), a run
#: of unary minus (the parser's stack overflows: `MemoryError`) and a long chain of `+` (the
#: compiler's recursion limit: `RecursionError`).
GAVE_UP = {ValueError: "x = '\ud800'\n", MemoryError: "-" * 200_000 + "1",
           RecursionError: "1" + "+1" * 100_000}

#: Texts for each way `compile` can end: it parses; a `SyntaxError` with a line, and one with
#: none (a null byte, on every supported version); and the three it gives up on.
COMPILE_TEXTS = ["y = 2\n", "def f(\n", "x = 1\n\n)\n", "x = 1\n\0", "\ufeffx = 1\n",
                 *GAVE_UP.values()]


@pytest.mark.parametrize("kind", list(GAVE_UP))
def test_gave_up_texts_raise_each_caught_exception(kind):
    """Coverage counts the `except` arm taken once any of its three types is caught; this
    pins each type to its text, so every one of them reaches the arm."""
    with pytest.raises(kind):
        compile(GAVE_UP[kind], "f.py", "exec", dont_inherit=True)


def _compiled(text: str) -> dict:
    """The oracle the model takes: what `compile` itself does with *text*."""
    try:
        compile(text, "f.py", "exec", dont_inherit=True)
    except SyntaxError as exc:
        return {"compiled": "syntax_error", "line": exc.lineno or 0}
    except (ValueError, MemoryError, RecursionError):
        return {"compiled": "gave_up"}
    return {"compiled": "parses"}


@mirrors("logic.common.tools.syntax.python_problem")
@settings(max_examples=60, deadline=None)
@given(suffix=st.sampled_from([".py", ".txt", ".pyi", ""]), text=st.sampled_from(COMPILE_TEXTS))
@example(suffix=".py", text="x = 1\n\0")
@example(suffix=".py", text=GAVE_UP[ValueError])
@example(suffix=".py", text=GAVE_UP[MemoryError])
@example(suffix=".py", text=GAVE_UP[RecursionError])
def test_python_problem_paths(model, suffix, text):
    oracle = _compiled(text)
    out = syntax.python_problem(Path(f"f{suffix}"), text)
    line = model("slips_problem", suffix=suffix, **oracle)
    if line is None:
        assert out == ""
    else:
        where = f" at line {line}" if line else ""
        assert out.startswith(f". Warning: f{suffix} no longer parses as Python (SyntaxError{where}: ")


# -- DR-085.7 and 16: edits as JSON text -----------------------------------------

PREFIXES = {
    "arr": json.dumps([{"old_str": "a", "new_str": "b"}]),
    "obj": json.dumps({"old_str": "a", "new_str": "b"}),
    "invalid": '[{"old_str": "a\\q", "new_str": "b"}]',
}


@mirrors("logic.common.tools.editing._decoded")
@mirrors("logic.common.tools.editing._undecodable")
@SETTINGS
@given(prefix=st.sampled_from(sorted(PREFIXES)),
       tail=st.text(alphabet=" \n\t]}x,", max_size=4))
def test_decoded(model, prefix, tail):
    text = PREFIXES[prefix] + tail
    decoded = isinstance(editing._decoded(text), list)
    assert model("slips_decodes", prefix=prefix, tail=tail) == decoded
    if not decoded:
        located = "at character" in editing._undecodable(text)
        assert model("slips_located", prefix=prefix, tail=tail) == located


# -- DR-085.8: a plan line without its bracket -----------------------------------

STATUSES = ["Not Started", "Implemented", "In Progress", "Blocked", "Verified"]


@mirrors("logic.requirements.parse_requirements")
@SETTINGS
@given(allowed=st.lists(st.sampled_from(STATUSES), min_size=1, max_size=3, unique=True))
def test_bare_status(model, allowed):
    text = "## REQUIREMENTS STATUS\n- R1 — parse dates\n"
    try:
        (item,) = parse_requirements(text, allowed_statuses=allowed)
        got = item.status
    except RequirementsFormatError:
        got = None
    assert model("slips_bare_status", allowed=allowed) == got


# -- DR-085.9: the no-change nudge -----------------------------------------------

VOCAB = ["do", "not", "don't", "dont", "never", "without", "change", "changes", "changing",
         "modify", "edit", "edits", "editor", "touch", "alter", "write", "writes", "make",
         "making", "doing", "modifications", "any", "the", "my", "a", "file", "files", "code",
         "anything", "to", "in", "under", "/", "'", "outside", "but", "no", "style", "fix", "please", "and",
         "just", "at", "want", "with", "are", "harness/", "income", ".", ",", "?", "-", "\n", "*", "`", '"', "…", "for", "now",
         "until", "needed", "is", "like", "should", "be", "made", "sure", "source", "directly", "on",
         # `str.isalnum` is Unicode: these are words to Python.
         "changeé", "édit", "日本", "٣"]

#: Whole phrases, so that most examples come near a match and the word after it varies.
PHRASES = ["do not change any files", "don't modify the code", "never touch anything",
           "without changing the code", "do not make any changes", "don't make edits",
           "without making any modifications", "make no changes", "no file changes",
           "changes to the code", "to any files", "at all", "no code changes needed",
           "don't make any code changes"]


@mirrors("logic.workflows.staged.asks_for_no_changes")
@mirrors("logic.workflows.staged._asks_at")
@mirrors("logic.workflows.staged._ends")
@mirrors("logic.workflows.staged._plain_ends")
@mirrors("logic.workflows.staged._object_ends")
@mirrors("logic.workflows.staged._changes_end")
@mirrors("logic.workflows.staged._is_change_verb")
@mirrors("logic.workflows.staged._skip")
@mirrors("logic.workflows.staged._is_word")
@mirrors("logic.workflows.staged._is_mark")
@mirrors("logic.workflows.staged._after_made")
@SETTINGS
@given(words=st.lists(st.sampled_from(VOCAB + PHRASES), max_size=8).map(
    lambda parts: [w for p in parts for w in p.split(" ")]))
def test_asks_no_changes(model, words):
    text = " ".join(words)
    from logic.workflows.staged import _words
    assert model("slips_asks_no_changes", words=_words(text)) == asks_for_no_changes(text)


# -- DR-085.10: invisible characters ---------------------------------------------

CHARS = ["a", "\n", " ", "‎", "​", "⁠", "﻿", "­", " ", " ",
         " ", "　", " ", " ", " ", "é",
         "\u205f", "\u1680", "\u2028", "\t"]


@mirrors("logic.common.tools.invisible._is_invisible")
@mirrors("logic.common.tools.invisible.invisible_note")
@SETTINGS
@given(text=st.lists(st.sampled_from(CHARS), max_size=12).map("".join))
def test_named(model, text):
    note = invisible.invisible_note(text)
    lean = model("slips_named",
                 text=[[ord(c), unicodedata.category(c)] for c in text])
    assert lean == note.count("U+")


@mirrors("logic.common.tools.invisible._escape")
@SETTINGS
@given(cp=st.integers(min_value=0, max_value=0x10FFFF).filter(lambda n: not 0xD800 <= n < 0xE000))
@example(cp=0x7F)
@example(cp=0x1F600)
def test_escape(model, cp):
    assert model("slips_escape", cp=cp) == invisible._escape(chr(cp))


_NOTE = re.compile(r"The first is on line (\d+), right after (.*)\. A pattern .*"
                   r"e\.g\. (\\u[0-9a-f]+)\? in a regex\.\]$", re.S)


@mirrors("logic.common.tools.invisible.invisible_note")
@SETTINGS
@given(text=st.lists(st.sampled_from(CHARS + ["b"] * 4), max_size=40).map("".join),
       first_line=st.integers(min_value=1, max_value=500))
@example(text="", first_line=1)
@example(text="abcdefghijklmnop\u00a0", first_line=3)
@example(text="\u200b\u00a0\u00a0\u200b", first_line=1)
def test_note_facts(model, text, first_line):
    import ast
    note = invisible.invisible_note(text, first_line)
    lean = model("slips_note_facts", first_line=first_line,
                 text=[[ord(c), unicodedata.category(c)] for c in text])
    if not note:
        assert lean is None
        return
    found = _NOTE.search(note)
    assert found, note
    before = ast.literal_eval(found.group(2))
    assert lean == {"kinds": note.count("U+"), "line": int(found.group(1)),
                    "before": [ord(c) for c in before], "escape": found.group(3)}


# -- DR-085.11: a tool typed as a command ----------------------------------------


@mirrors("logic.common.tools.shell._tool_typed_as_command")
@SETTINGS
@given(words=st.lists(st.sampled_from(["stop_process", "process_output", "read_file", "p1",
                                       "ls", "run_command", "git_log"]), max_size=3),
       code=st.sampled_from([0, 1, 127]))
def test_tool_typed(model, words, code):
    py = shell._tool_typed_as_command(" ".join(words)) if code == 127 else None
    assert model("slips_tool_typed", words=words, code=code) == py


# -- DR-085.12: a misremembered workspace path -----------------------------------


@mirrors("logic.common.tools.shell._misremembered_root")
@SETTINGS
@given(cwd=st.lists(st.sampled_from(["a", "b", "ws"]), min_size=1, max_size=3),
       background=st.booleans())
def test_runs_in(model, tmp_path_factory, cwd, background):
    base = tmp_path_factory.mktemp("base")
    root = base / "a" / "ws"
    root.mkdir(parents=True)
    path = base.joinpath(*cwd)
    manager = ProcessManager()
    try:
        out = shell.run_command("pwd", cwd=str(path), background=background,
                                workspace=Workspace(root), processes=manager)
        if background and not out.startswith("Error") and "ended within" not in out:
            manager.get("p1").wait(5)
            out += "\n" + "\n".join(manager.get("p1").tail(5))
    finally:
        manager.stop_all()
    inside = Workspace(root).contains(str(path))
    lean = model("slips_runs_in", inside=inside, background=background,
                 cwd=list(path.parts[1:]), root=list(root.parts[1:]))
    if lean["runs"] == "refused":
        assert out.startswith("Error")
    elif lean["runs"] == "root":
        assert str(root) in out
        assert ("Ran in the workspace root" in out) == lean["said"]
    else:
        assert not out.startswith("Error") or "not found" in out


# -- DR-085.13: writes refused in Plan and Design --------------------------------

SHELL_WORDS = ["ls", "cat", "rm", "cp", "sed", "-i", "perl", "-pi", "git", "commit", "-C", ".",
               "status", "tee", "x.py", ">", ">>", "2>", "/dev/null", "&&", ";", "|", "FOO=1",
               "--x=y", "env", "python3", "-c", "touch", "/bin/rm", "\n"]


@mirrors("logic.common.tools.shell.changes_files")
@SETTINGS
@given(parts=st.lists(st.sampled_from(SHELL_WORDS), max_size=7))
def test_changes_files(model, parts):
    command = " ".join(parts)
    words = shell._words(command)
    assert model("slips_changes_files", words=words) == shell.changes_files(command)


@mirrors("logic.workflows.stages._reading_shell")
@pytest.mark.parametrize("stage", ["Plan", "Design"])
def test_reading_refusal(model, stage):
    guarded = stages_module._reading_shell(lambda command="", **k: "ran", stage)
    assert guarded("rm x") == model("slips_reading_refusal", stage=stage, found="rm")
    assert guarded("ls") == "ran"


# -- DR-085.18: near names -------------------------------------------------------

NAMES = ["a", "b", "agent.py", "llm.py", "chat.py", "harness", "llm", "fab"]


@mirrors("logic.common.tools.filesystem.not_found")
@SETTINGS
@given(entries=st.lists(st.lists(st.sampled_from(NAMES), min_size=1, max_size=3), max_size=6),
       given_=st.lists(st.sampled_from(NAMES), min_size=1, max_size=3))
def test_suggestions(model, tmp_path_factory, entries, given_):
    root = tmp_path_factory.mktemp("ws")
    for parts in entries:
        *dirs, last = parts
        try:
            folder = root.joinpath(*dirs)
            folder.mkdir(parents=True, exist_ok=True)
            target = folder / last
            if last.endswith(".py"):
                if not target.is_dir():
                    target.touch()
            elif not target.exists():
                target.mkdir()
        except (FileExistsError, NotADirectoryError):
            continue
    given_text = "/".join(given_)
    out = filesystem.not_found("file", given_text, Workspace(root))
    match = re.search(r"Did you mean (.*)\?$", out)
    py = [s.split("/") for s in match.group(1).split(", ")] if match else []
    files = [list(p.relative_to(root).parts) for p in root.rglob("*") if p.is_file()]
    dirs = [list(p.relative_to(root).parts) for p in root.rglob("*") if p.is_dir()]
    lean = model("slips_suggestions", files=files, dirs=dirs, walk=sorted([[]] + dirs),
                 given=given_)
    assert lean == py


# -- The fact table --------------------------------------------------------------


def test_fact_table(model):
    facts = model("slips_facts")
    assert set(facts["tool_names"]) == set(shell.TOOL_NAMES_NOT_COMMANDS)
    assert set(facts["harmless_devices"]) == set(shell._HARMLESS_DEVICES)
    assert set(facts["reads_only"]) == {n for n, s in stages_module.STAGES.items() if s.reads_only}
    assert set(facts["writing_programs"]) == set(shell._WRITING_PROGRAMS)
    assert set(facts["writing_git"]) == set(shell._WRITING_GIT)
    assert set(facts["redirects"]) == set(shell._REDIRECTS)
    assert set(facts["command_breaks"]) == set(shell._COMMAND_BREAKS)
    assert facts["still_working"] == background.STILL_WORKING
    assert facts["wait_default"] == background.WAIT_DEFAULT_SECONDS
    assert facts["wait_max"] == background.WAIT_MAX_SECONDS
    assert facts["max_patient"] == agent_module._MAX_PATIENT_WAITS
    assert facts["max_stalled"] == agent_module._MAX_STALLED_ROUNDS
    assert facts["max_timeout"] == shell.COMMAND_MAX_TIMEOUT_SECONDS
    src = (SRC / "logic/common/tools/background.py").read_text(encoding="utf-8")
    assert facts["quiet_note"].split(" Some commands")[1].replace(" ", "") in src.replace(
        " ", "").replace('"\n', "").replace('"', "").replace("\n", "")
    assert shell.run_command.__module__ and facts["timed_out"].startswith("Error: command timed")
    with mock.patch.object(shell.subprocess, "run",
                           side_effect=subprocess.TimeoutExpired("x", 120)):
        out = shell.run_command("true", workspace=Workspace(SRC), processes=ProcessManager())
    assert out == facts["timed_out"]
    from logic.common.tools import _RUN_COMMAND
    assert _RUN_COMMAND.description.endswith(facts["description_end"])
    text = "\n".join(p.read_text(encoding="utf-8") for p in (SRC / "logic").rglob("*.py"))
    assert ("no longer defined" in text) == facts["removed_function_warning"]
    from logic.workflows import prompts
    assert ("Your reply is the design note; it is not a file." in prompts.DESIGN_PROMPT
            ) == facts["design_prompt_not_a_file"]
    from logic.workflows import staged
    for key, table in (("negations", staged._NEGATIONS), ("verb_stems", staged._CHANGE_VERBS),
                       ("make_verbs", staged._MAKE_VERBS), ("determiners", staged._DETERMINERS),
                       ("objects", staged._OBJECTS), ("change_nouns", staged._CHANGE_NOUNS),
                       ("goes_on", staged._GOES_ON),
                       ("leads_in", staged._LEADS_IN)):
        assert facts[key] == list(table), key
    assert facts["narrowers"] == list(staged._NARROWERS)
    assert facts["not_ends"] == list(staged._NOT_ENDS)
    assert facts["made"] == list(staged._MADE)
    assert facts["modals"] == list(staged._MODALS)
    assert facts["kinds"] == list(staged._KINDS)
    assert facts["then_end"] == list(staged._THEN_END)
    # A mark is a word of its own to `_words`, and `_is_mark` says so.
    for mark in (".", ",", "*", "`", '"', "…", "(", "-", "—", ">", "\U0001f64f"):
        assert staged._words(f"x {mark} y") == ["x", mark, "y"], mark
        assert staged._is_mark(mark), mark
    assert staged._words("x \n\n y") == ["x", "\n", "y"] and staged._is_mark("\n")
    assert not any(map(staged._is_mark, ("/", "'", "no", "_x", "é")))
