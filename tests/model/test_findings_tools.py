"""Regression tests for the tool-layer divergences the Lean model found (`spec/findings/Tools.md`).

Each test asserts what the Decision Record says. They fail today, so each is marked
`xfail(strict=True)`: a fix turns it into an unexpected pass, which fails the suite until the
marker is removed. The matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import ast
import subprocess
from pathlib import Path

import pytest

from logic.common.agent import BaseAgent
from logic.common.approval import AutoApproveGate
from logic.common.events import RecordingEventSink
from logic.common.execution import ToolExecutor
from logic.common.tool_output import BoundedToolOutput
from logic.common.tools import catalog_subset
from logic.common.tools.git import git_diff, git_log, git_status
from logic.common.workspace import Workspace
from logic.inference.types import ToolCall
from logic.workflows.stages import STAGES, validate_scratch_guard
from tests.support.fakes import (
    RecordingApprovalGate,
    ScriptedChatModel,
    answer,
    calls,
    tool_call,
)

SRC = Path(__file__).resolve().parents[2] / "src"


#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#57', 2: 'nitheesh-me/autose#58', 3: 'nitheesh-me/autose#59', 4: 'nitheesh-me/autose#59', 7: 'nitheesh-me/autose#71', 8: 'nitheesh-me/autose#72', 9: 'nitheesh-me/autose#73', 10: 'nitheesh-me/autose#74', 11: 'nitheesh-me/autose#119', 12: 'nitheesh-me/autose#120', 13: 'nitheesh-me/autose#121'}
# Tools-5 and Tools-6 are reported privately.


def finding(n: int):
    return pytest.mark.xfail(strict=True, raises=AssertionError, reason=f"model finding, Tools-{n} ({REPORTS.get(n, 'not filed')})")


def test_preview_keeps_head_and_tail_under_a_small_cap():
    """DR-011.c2 and c6, fixed by nitheesh-me/autose#57 (decision #170) —
    `AutoSE.Tools.Output.preview_has_both_ends`, `limit_at_least_floor`.

    A configured cap of 100 is raised to 300: a 300-character result comes back whole, and a
    longer one is previewed within 300 characters with both ends and the notice. Before, the cap
    was used as given and the preview was the notice alone, longer than the cap."""
    bounded = BoundedToolOutput(max_chars=100)
    assert bounded.max_chars == 300
    assert bounded.apply("run_command", {}, "@" * 300) == ("@" * 300, None)
    out, _ = bounded.apply("run_command", {}, "@" * 1000)
    assert out.startswith("@") and out.endswith("@")
    assert "[Output truncated: 1000 chars total;" in out
    assert len(out) == 300


def test_a_notice_that_leaves_no_room_still_keeps_both_ends():
    """DR-011.c2 (#57): above the floor a preview is the limit long, as before; a notice
    longer than the limit (a path no built-in tool's artifact has) still keeps the first and
    the last character of the result."""

    class _Store:
        def __init__(self, location):
            self.location = location

        def save(self, tool_name, arguments, result):
            return self.location

    result = "a" + "-" * 998 + "z"
    out, _ = BoundedToolOutput(_Store(".autose/tool-output/x.txt"), max_chars=500).apply("t", {}, result)
    assert len(out) == 500 and out.startswith("a") and out.endswith("z")
    long_path = ".autose/tool-output/" + "n" * 400 + ".txt"
    out, location = BoundedToolOutput(_Store(long_path), max_chars=300).apply("t", {}, result)
    assert location == long_path and long_path in out
    assert out.startswith("a") and out.endswith("z")



class _Stage(BaseAgent):
    name = "test-stage"

    def system_prompt(self) -> str:
        return "You are a test stage."


def test_a_denied_command_does_not_clear_the_failed_write_record(tmp_path):
    """DR-070.c5, fixed by nitheesh-me/autose#58 — `AutoSE.Tools.FailedWrite.record_cleared_only_by_what_can_change_files`."""
    (tmp_path / "t.py").write_text("a\n")
    bad = calls(tool_call("edit_file", path="t.py", edits=[{"old_str": "zzz", "new_str": "y"}]))
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel([bad, calls(tool_call("run_command", command="echo hi")), bad,
                                 answer("done")]),
        tools=catalog_subset("edit_file", "run_command"),
        workspace=Workspace.at(tmp_path), events=events,
        approval_gate=RecordingApprovalGate(default=False),
    )
    agent.run("go")
    runs = sum(1 for e in events.of_type("tool_called") if e.data.get("tool") == "edit_file")
    assert runs == 1  # the second send is refused: nothing ran, no write succeeded


def _run_in_stage(stage: str, root: Path, command: str) -> None:
    executor = ToolExecutor(catalog_subset(*STAGES[stage].tool_names),
                            workspace=Workspace(root), approval_gate=AutoApproveGate(authorized_by="test"))
    executor.execute(ToolCall(id="c", name="run_command", arguments={"command": command}))


def _run_in_stage_agent(stage: str, root: Path, command: str) -> str:
    """The stage's real `run_command`, with its read-only gate (#59)."""
    from logic.workflows.stages import StageAgent

    agent = StageAgent(STAGES[stage], workspace=Workspace(root), model=None)
    return agent._tools["run_command"].fn(command=command)


@pytest.mark.parametrize("command", ["echo x > notes.md",
                                     "python3 -c \"open('notes.md','w').write('x')\"",
                                     "touch notes.md"])
def test_design_stage_writes_nothing(tmp_path, command):
    """DR-008.c3, fixed by nitheesh-me/autose#59 — `AutoSE.Tools.ReadOnly.design_stage_writes_nothing`."""
    result = _run_in_stage_agent("design", tmp_path, command)
    assert result.startswith("Refused: Design")
    assert not (tmp_path / "notes.md").exists()


@pytest.mark.parametrize("command", ["echo x > app.py",
                                     "python3 -c \"open('app.py','w').write('x')\"",
                                     "make", "npm install", "pip install x"])
def test_plan_stage_is_read_only(tmp_path, command):
    """DR-008.c4, fixed by nitheesh-me/autose#59 — `AutoSE.Tools.ReadOnly.planning_stage_read_only`."""
    result = _run_in_stage_agent("plan", tmp_path, command)
    assert result.startswith("Refused: Plan")
    assert not (tmp_path / "app.py").exists()


def test_validate_stage_writes_only_scratch():
    """DR-008.c6, fixed by nitheesh-me/autose#16 (DR amended) —
    `AutoSE.Tools.Stages.validate_writes_only_scratch`."""
    tools = STAGES["validate"].tool_names
    assert "edit_file" not in tools
    assert [t for t in tools if t in ("write_file", "edit_file")] == ["write_file"]
    assert STAGES["validate"].guard is validate_scratch_guard


def _nested_repository(tmp_path):
    """A repository `repo` whose top-level `secret.txt` has staged and unstaged changes, and the
    workspace `repo/ws` with an unstaged change of its own."""
    repo = tmp_path / "repo"
    (repo / "ws").mkdir(parents=True)
    git = ["git", "-c", "user.email=a@b", "-c", "user.name=a"]
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
    (repo / "secret.txt").write_text("secret\n")
    (repo / "ws" / "a.txt").write_text("a\n")
    subprocess.run(["git", "add", "."], cwd=repo, check=True)
    subprocess.run([*git, "commit", "-qm", "init"], cwd=repo, check=True)
    (repo / "secret.txt").write_text("changed\n")
    subprocess.run(["git", "add", "secret.txt"], cwd=repo, check=True)
    (repo / "secret.txt").write_text("changed again\n")
    (repo / "ws" / "a.txt").write_text("a\nb\n")
    return repo


@pytest.mark.parametrize("call", [
    lambda ws: git_diff(":/secret.txt", workspace=ws),
    lambda ws: git_diff(":(top)secret.txt", staged=True, workspace=ws),
    lambda ws: git_diff(":(top,icase)SECRET.TXT", workspace=ws),
    lambda ws: git_log(5, ":(top)secret.txt", workspace=ws),
    lambda ws: git_diff(workspace=ws),
    lambda ws: git_diff(staged=True, workspace=ws),
    lambda ws: git_status(workspace=ws),
], ids=["magic-top", "magic-top-staged", "magic-icase", "log-magic", "no-path", "no-path-staged",
        "status"])
def test_git_pathspec_cannot_name_a_file_outside_the_workspace(tmp_path, call):
    """DR-025.c3, fixed by GHSA-mxxf-jqv8-5x32 — `AutoSE.Tools.Git.pathspec_stays_inside`.

    Pathspec magic is read literally, and a call without a path stays in the workspace when it
    is a directory inside a larger repository.
    """
    repo = _nested_repository(tmp_path)
    result = call(Workspace(repo / "ws"))
    # Nothing of `secret.txt` comes back: not its diff, not its commit, not its status line.
    assert "changed" not in result
    assert "  init" not in result
    assert "M  secret.txt" not in result


def test_git_in_a_nested_workspace_still_shows_its_own_files(tmp_path):
    """The workspace's own change is still shown, and at a repository's top nothing changes."""
    repo = _nested_repository(tmp_path)
    ws = Workspace(repo / "ws")
    assert "+b" in git_diff(workspace=ws)
    assert "+b" in git_diff("a.txt", workspace=ws)
    assert "ws/a.txt" in git_status(workspace=ws)
    assert "init" in git_log(workspace=ws)
    top = Workspace(repo)
    assert "secret.txt" in git_status(workspace=top)
    assert "+changed again" in git_diff(workspace=top)


def _unstripped_sites() -> list[str]:
    found = []
    for path in sorted(SRC.rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and ast.unparse(node.func) in (
                    "subprocess.run", "subprocess.Popen"):
                if not any(k.arg == "env" for k in node.keywords) and \
                        "taskkill" not in ast.unparse(node):
                    found.append(f"{path.name}:{node.lineno}")
            elif isinstance(node, ast.Attribute) and ast.unparse(node) == "webbrowser.open":
                found.append(f"{path.name}:{node.lineno}")
    return found




def test_a_lookalike_space_gets_a_note():
    """DR-085.c20, fixed by nitheesh-me/autose#71 — `AutoSE.Tools.Slips.lookalike_spaces_noted`."""
    from logic.common.tools.invisible import invisible_note

    assert invisible_note("price: 100") != ""  # U+2009 THIN SPACE looks like a space
    assert "U+2009" in invisible_note("a b‎​⁠﻿")


def test_an_append_is_not_checked(tmp_path):
    """DR-085.c13, fixed by nitheesh-me/autose#72 — `AutoSE.Tools.Slips.appends_unchecked`."""
    from logic.common.tools.filesystem import write_file

    first = write_file("agent.py", "def answer(\n", append=True, workspace=Workspace(tmp_path))
    assert "no longer parses" not in first


def test_unparseable_edits_text_says_where_it_breaks(tmp_path):
    """DR-085.c15, fixed by nitheesh-me/autose#73 — `AutoSE.Tools.Slips.undecoded_text_located`."""
    from logic.common.tools.editing import edit_file

    (tmp_path / "x.py").write_text("a = 1\n")
    out = edit_file("x.py", '[{"old_str": "a = 1", "new_str": "a = 2"}] then',
                    workspace=Workspace(tmp_path))
    assert out.startswith("Error") and "at character" in out


def test_a_moved_background_command_says_so(tmp_path):
    """DR-085.c22, fixed by nitheesh-me/autose#74 — `AutoSE.Tools.Slips.misremembered_root_said`."""
    from logic.common.processes import ProcessManager
    from logic.common.tools.shell import run_command

    root = tmp_path / "runs" / "ws"
    root.mkdir(parents=True)
    manager = ProcessManager()
    try:
        out = run_command("sleep 3", cwd=str(tmp_path / "other" / "ws"), background=True,
                          workspace=Workspace(root), processes=manager)
    finally:
        manager.stop_all()
    assert "Started in the background" in out
    assert "Ran in the workspace root" in out



def test_every_kind_of_invisible_character_is_named():
    """DR-085.c20 (#71): a note names every kind, past three too, and each non-ASCII space."""
    from logic.common.tools.invisible import invisible_note

    note = invisible_note("a\u200e\u200b\u2060\ufeff\u2003\u205f\u00a0b")
    for code in ("200E", "200B", "2060", "FEFF", "2003", "205F", "00A0"):
        assert f"U+{code}" in note
    assert invisible_note("a b\tc\n") == ""


def test_error_output_gets_the_note_too(tmp_path):
    """DR-085.c20 (#71): a look-alike space in a command's error output is noted, at its line."""
    from logic.common.tools.shell import run_command

    out = run_command("printf 'one\\n' && printf 'price:\\342\\200\\211100\\n' >&2",
                      workspace=Workspace(tmp_path))
    assert "U+2009" in out
    shown = out[: out.index("\n\n[Note:")]
    line = next(n for n, text in enumerate(shown.splitlines(), 1) if "\u2009" in text)
    assert f"on line {line}," in out



def test_a_background_command_s_first_output_gets_the_note(tmp_path):
    """DR-085.c20 (#71): the first output a background start shows is noted too."""
    from logic.common.processes import ProcessManager
    from logic.common.tools.shell import run_command

    manager = ProcessManager()
    try:
        out = run_command("printf 'price:\\342\\200\\211100\\n'", background=True,
                          workspace=Workspace(tmp_path), processes=manager)
    finally:
        manager.stop_all()
    assert "Started in the background" in out and "U+2009" in out


def test_a_space_the_output_starts_with_is_kept_and_noted(tmp_path):
    """DR-085.c20 (#71): a no-break space at the very start is not trimmed away unnoted."""
    from logic.common.tools.shell import run_command

    out = run_command("printf '\\302\\240x\\n'", workspace=Workspace(tmp_path))
    assert out.startswith("\u00a0x") and "U+00A0" in out and "on line 1," in out

def test_every_part_of_a_file_written_in_parts_is_unchecked(tmp_path):
    """DR-085.c13 (#72): the first and later parts are appended unchecked; a whole write is checked."""
    from logic.common.tools.filesystem import write_file

    ws = Workspace(tmp_path)
    first = write_file("agent.py", "def answer(\n", append=True, workspace=ws)
    second = write_file("agent.py", "    return 42\n", append=True, workspace=ws)
    assert first.startswith("Appended 1 line(s) to agent.py (1 in total)")
    assert "no longer parses" not in second
    assert (tmp_path / "agent.py").read_text() == "def answer(\n    return 42\n"
    assert "no longer parses" in write_file("other.py", "def f(\n", workspace=ws)


def test_text_after_the_edits_array_is_located(tmp_path):
    """DR-085.c15 (#73): the error names where the extra text starts and quotes it."""
    from logic.common.tools.editing import edit_file

    (tmp_path / "x.py").write_text("a = 1\n")
    text = '[{"old_str": "a = 1", "new_str": "a = 2"}] then'
    out = edit_file("x.py", text, workspace=Workspace(tmp_path))
    assert f"at character {text.index('then')}, after the JSON, comes 'then'" in out
    assert "Leave out what comes after the JSON." in out
    assert (tmp_path / "x.py").read_text() == "a = 1\n"
    broken = edit_file("x.py", '[{"old_str": "a\\q"}]', workspace=Workspace(tmp_path))
    assert "at character" in broken and "not escaped" in broken

class _Execute(_Stage):
    name = "execute"
    requires_changes = True


def test_a_denied_write_is_not_counted_as_a_change(tmp_path):
    """CODE.requires-changes, fixed by nitheesh-me/autose#119 — `AutoSE.Tools.FailedWrite.change_needs_a_write_that_ran`.

    With edits gated (`ApprovalPolicy.including_edits()`), Execute's only write is denied. The
    stage changed no file, so before it answers it is told to make the changes, as many times
    as a stage that never wrote (`_MAX_NO_CHANGE_NUDGES`).
    """
    from logic.common.agent import _MAX_NO_CHANGE_NUDGES
    from logic.common.approval import ApprovalPolicy

    events = RecordingEventSink()
    agent = _Execute(
        model=ScriptedChatModel([calls(tool_call("write_file", path="a.py", content="x = 1\n"))]
                                + [answer("done")] * (_MAX_NO_CHANGE_NUDGES + 1)),
        tools=catalog_subset("write_file"), workspace=Workspace.at(tmp_path), events=events,
        approval_gate=RecordingApprovalGate(default=False),
        approval_policy=ApprovalPolicy.including_edits(),
    )
    agent.run("go")
    assert not (tmp_path / "a.py").exists()
    assert [e.message for e in events.of_type("agent_nudged")] == [
        "asked to make the changes; none were made"] * _MAX_NO_CHANGE_NUDGES


def test_denied_writes_are_progress_only_when_new(tmp_path):
    """CODE.requires-changes, fixed by nitheesh-me/autose#119 (review of the fix).

    A denial names only the path, so eight different writes to `a.py`, each declined, read
    the same. Each is a new call, so none is taken for a stage learning nothing new; the
    same declined write sent again is.
    """
    from logic.common.approval import ApprovalPolicy

    def run(contents):
        events = RecordingEventSink()
        agent = _Execute(
            model=ScriptedChatModel([calls(tool_call("write_file", path="a.py", content=c))
                                     for c in contents] + [answer("done")] * 8),
            tools=catalog_subset("write_file"), workspace=Workspace.at(tmp_path), events=events,
            approval_gate=RecordingApprovalGate(default=False),
            approval_policy=ApprovalPolicy.including_edits())
        agent.run("go")
        return events.of_type("agent_stalled")

    assert run([f"x = {i}\n" for i in range(8)]) == []
    assert run(["x = 0\n"] * 8)


def test_a_denied_write_gets_no_revert_note(tmp_path):
    """CODE.requires-changes, fixed by nitheesh-me/autose#119 — `AutoSE.Tools.FailedWrite.change_needs_a_write_that_ran`.

    The same stage writes `a.py` as `x = 1`, then `x = 2` (both approved), then `x = 1`
    again, which the person denies. The file is still `x = 2`, so the denial is all the model
    is told: no note that it went back to content it wrote before.
    """
    from logic.common.approval import ApprovalDecision, ApprovalPolicy

    class ThirdDenied:
        def __init__(self):
            self.asked = 0

        def request(self, request):
            self.asked += 1
            return ApprovalDecision(approved=self.asked < 3, reason="scripted test decision")

    def write(text):
        return calls(tool_call("write_file", path="a.py", content=text))

    model = ScriptedChatModel([write("x = 1\n"), write("x = 2\n"), write("x = 1\n"),
                               answer("done")])
    agent = _Execute(model=model, tools=catalog_subset("write_file"),
                     workspace=Workspace.at(tmp_path), events=RecordingEventSink(),
                     approval_gate=ThirdDenied(),
                     approval_policy=ApprovalPolicy.including_edits())
    agent.run("go")
    denied = [m["content"] for m in model.requests[3]["messages"] if m.get("role") == "tool"][-1]
    assert denied.startswith("Denied:")
    assert "already wrote earlier" not in denied
    assert (tmp_path / "a.py").read_text() == "x = 2\n"


def test_a_failed_write_is_not_refused_after_a_background_command_changed_its_file(tmp_path):
    """DR-070.c8, fixed by nitheesh-me/autose#120 — `AutoSE.Tools.FailedWrite.refusal_states_checked_facts`.

    A background command (DR-062) is started, then an edit fails. While the model writes its
    next reply the command rewrites the file, so the same edit would now succeed. The resend
    used to be refused with "No file has changed since"; it now runs, and succeeds.
    """
    import os
    from functools import partial

    from logic.common.processes import ProcessManager
    from logic.common.tools.shell import run_command

    if not hasattr(os, "mkfifo"):
        pytest.skip("needs a named pipe")
    (tmp_path / "t.py").write_text("a = 0\n")
    os.mkfifo(tmp_path / "go")
    manager = ProcessManager()

    class Model(ScriptedChatModel):
        def _next(self, *args, **kwargs):
            if len(self.requests) == 2:  # the background command finishes meanwhile
                (tmp_path / "go").write_text("x\n")
                manager.processes()[0].wait(timeout=10)
            return super()._next(*args, **kwargs)

    edit = calls(tool_call("edit_file", path="t.py", edits=[{"old_str": "a = 1", "new_str": "a = 2"}]))
    background = calls(tool_call("run_command", command="read x < go; printf 'a = 1\\n' > t.py",
                                 background=True))
    model = Model([background, edit, edit, answer("done")])
    agent = _Stage(model=model, tools=catalog_subset("edit_file", "run_command"),
                   workspace=Workspace.at(tmp_path), events=RecordingEventSink(),
                   approval_gate=AutoApproveGate(authorized_by="test"),
                   tool_overrides={"run_command": partial(run_command, processes=manager)})
    try:
        agent.run("go")
    finally:
        manager.stop_all()
    resent = [m["content"] for m in model.requests[3]["messages"] if m.get("role") == "tool"][-1]
    assert "No file has changed since" not in resent
    assert (tmp_path / "t.py").read_text() == "a = 2\n"


def test_a_file_rewritten_during_the_failing_write_is_not_taken_for_what_it_failed_against(tmp_path):
    """DR-070.c9, fixed by nitheesh-me/autose#120 (review of the fix) — `AutoSE.Tools.FailedWrite.resend_refused_only_while_file_same`.

    The file is read before the write runs. A background command that rewrites it while the
    failing edit runs leaves it holding something else than what the edit failed against, so
    the same edit sent again runs.
    """
    from logic.common.tools.editing import edit_file

    (tmp_path / "t.py").write_text("a = 0\n")

    def racing(*args, **kwargs):
        out = edit_file(*args, **kwargs)
        (tmp_path / "t.py").write_text("a = 1\n")  # a background command, mid-call
        return out

    edit = calls(tool_call("edit_file", path="t.py", edits=[{"old_str": "a = 1", "new_str": "a = 2"}]))
    events = RecordingEventSink()
    agent = _Stage(model=ScriptedChatModel([edit, edit, answer("done")]),
                   tools=catalog_subset("edit_file"), workspace=Workspace.at(tmp_path),
                   events=events, approval_gate=AutoApproveGate(authorized_by="test"),
                   tool_overrides={"edit_file": racing})
    agent.run("go")
    runs = sum(1 for e in events.of_type("tool_called") if e.data.get("tool") == "edit_file")
    assert runs == 2
    assert (tmp_path / "t.py").read_text() == "a = 1\n"  # the racing handler wrote it back


def test_a_write_to_a_named_pipe_does_not_hang(tmp_path):
    """#120 review: the file is read before every write, and reading a named pipe with no
    writer blocks. A write to one returns its error, as it did before."""
    import os
    import threading

    if not hasattr(os, "mkfifo"):
        pytest.skip("needs a named pipe")
    os.mkfifo(tmp_path / "t.py")
    model = ScriptedChatModel([calls(tool_call("write_file", path="t.py", content="x\n")),
                               answer("done")])
    agent = _Stage(model=model, tools=catalog_subset("write_file"),
                   workspace=Workspace.at(tmp_path), events=RecordingEventSink(),
                   approval_gate=AutoApproveGate(authorized_by="test"))
    worker = threading.Thread(target=agent.run, args=("go",), daemon=True)
    worker.start()
    worker.join(timeout=10)
    if worker.is_alive():  # unblock the read, so the thread can end
        with open(tmp_path / "t.py", "w"):
            pass
        worker.join(timeout=10)
        pytest.fail("the write to a named pipe hung")
    result = [m["content"] for m in model.requests[1]["messages"] if m.get("role") == "tool"]
    assert result and result[-1].startswith("Error")


@pytest.mark.parametrize("command", [{"command": "echo hi", "cwd": "nope"},
                                     {"command": "cat /etc/hostname"}])
def test_a_command_refused_by_its_own_checks_does_not_clear_the_failed_write_record(tmp_path, command):
    """DR-070.c5, fixed by nitheesh-me/autose#121 — `AutoSE.Tools.FailedWrite.record_cleared_only_by_what_can_change_files`.

    `run_command` refuses a missing `cwd` and a path outside the workspace before running
    anything. The record stands, and the same failing edit is refused, not run again.
    """
    (tmp_path / "t.py").write_text("a\n")
    bad = calls(tool_call("edit_file", path="t.py", edits=[{"old_str": "zzz", "new_str": "y"}]))
    events = RecordingEventSink()
    agent = _Stage(
        model=ScriptedChatModel([bad, calls(tool_call("run_command", **command)), bad,
                                 answer("done")]),
        tools=catalog_subset("edit_file", "run_command"),
        workspace=Workspace.at(tmp_path), events=events,
        approval_gate=AutoApproveGate(authorized_by="test"),
    )
    agent.run("go")
    runs = sum(1 for e in events.of_type("tool_called") if e.data.get("tool") == "edit_file")
    assert runs == 1


def test_every_child_gets_the_stripped_environment():
    """DR-073.c1 / DR-073.c3, fixed by GHSA-h38m-xqhp-7jx9 — `AutoSE.Tools.Env.every_site_stripped`
    (the old witness: `browser_inherits_before`)."""
    assert _unstripped_sites() == []


def test_nothing_in_src_opens_a_browser_in_process():
    """Any use of `webbrowser` in `src/` (`webbrowser.open`, `from webbrowser import open`,
    `webbrowser.get().open`, `importlib.import_module("webbrowser")`) would start the browser with AutoSE's whole environment. The only
    mention is the child's command line in `gui.cli._open_browser`."""
    found = []
    for path in sorted(SRC.rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if _names_webbrowser(node):
                found.append(f"{path.name}:{node.lineno}")
    assert found == []


def _names_webbrowser(node: ast.AST) -> bool:
    """An import of `webbrowser`, a use of the name, or the string `"webbrowser"` (as a dynamic
    import by that literal name would hold; a name assembled from pieces, or at run time, is
    beyond a source check)."""
    if isinstance(node, ast.Import):
        return any(a.name == "webbrowser" for a in node.names)
    if isinstance(node, ast.ImportFrom):
        return node.module == "webbrowser"
    if isinstance(node, ast.Name):
        return node.id == "webbrowser"
    # A dynamic import by the literal name (`importlib.import_module`, `__import__`, an alias,
    # `getattr`) holds the string "webbrowser" itself.
    return isinstance(node, ast.Constant) and node.value == "webbrowser"


def test_the_browser_does_not_get_autose_settings(tmp_path, monkeypatch):
    """The real opener, with `$BROWSER` a script that writes its environment to a file: the
    URL arrives, `AUTOSE_API_KEY` does not. A `webbrowser.py` in the current directory (the
    workspace) is not imported by the child."""
    import os
    import stat

    from gui.cli import _open_browser

    marker = tmp_path / "env.txt"
    planted = tmp_path / "planted.txt"
    script = tmp_path / "browser.sh"
    script.write_text(f'#!/bin/sh\nenv > "{marker}"\necho "$1" >> "{marker}"\n')
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    (tmp_path / "webbrowser.py").write_text(
        f"open(r'{planted}', 'w').write('imported')\n")
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("BROWSER", f"{script} %s")
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-browser-000")
    monkeypatch.setenv("AUTOSE_MODEL", "m")
    if os.name != "posix":
        pytest.skip("a shell script as the browser")
    _open_browser("http://localhost:8765/?token=t0k")
    text = marker.read_text()
    assert "http://localhost:8765/?token=t0k" in text
    assert "AUTOSE_" not in text
    assert "sk-test-browser-000" not in text
    assert not planted.exists()


def test_git_in_a_workspace_that_is_no_repository(tmp_path):
    """With nothing to inspect, each tool still answers with the not-a-repository text."""
    from logic.common.tools.git import _NOT_A_REPOSITORY

    ws = Workspace(tmp_path)
    assert git_status(workspace=ws) == _NOT_A_REPOSITORY
    assert git_diff(workspace=ws) == _NOT_A_REPOSITORY
    assert git_log(workspace=ws) == _NOT_A_REPOSITORY


def test_git_scope_holds_when_git_cannot_say_where_the_workspace_is(tmp_path, monkeypatch):
    """GHSA-mxxf-jqv8-5x32, review: `_scope` fails closed. If `rev-parse --show-prefix` fails,
    a path-less call is limited to the workspace all the same."""
    from logic.common.tools import git as git_tools

    calls = []

    def fake(root, *arguments):
        calls.append(arguments)
        if arguments[:2] == ("rev-parse", "--show-prefix"):
            return (False, "Error: git timed out after 10 seconds.")
        return (True, "")

    monkeypatch.setattr(git_tools, "run_git", fake)
    git_tools.git_diff(workspace=Workspace(tmp_path))
    git_tools.git_status(workspace=Workspace(tmp_path))
    assert calls[1][-2:] == ("--", ".")
    assert calls[3][-2:] == ("--", ".")
