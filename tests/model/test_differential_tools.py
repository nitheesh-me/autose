"""The Lean model of the tool layer (`spec/AutoSEModel/Tools/`) agrees with the Python.

Pure mirrors are compared on Hypothesis-drawn inputs. The fact tables the model holds (stage
registries, approval sets, child-process sites, call sites) are recomputed here from the running
Python and from the source text, so a change on either side fails a test.

Not differential-tested, and why: `Output.save` and `Output.ensureIgnored` take the disk as an
oracle (whether a directory could be made, what is already there), which a test cannot set up
without reproducing the oracle; `Stages.executes` is checked against the real executor below
only for unknown names; `Git.gitTarget` is git's behaviour, not AutoSE's.
"""

from __future__ import annotations

import ast
import codecs
import os
import re
import subprocess
from functools import partial
from pathlib import Path
from unittest import mock

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common import repository  # noqa: E402
from logic.common.agent import BaseAgent, _is_error_result  # noqa: E402
from logic.common.approval import (  # noqa: E402
    APPROVAL_REQUIRED_TOOLS,
    EDIT_APPROVAL_TOOLS,
    ApprovalDecision,
    ApprovalPolicy,
)
from logic.common.environment import child_environment  # noqa: E402
from logic.common.events import RecordingEventSink  # noqa: E402
from logic.common.execution import ToolExecutor  # noqa: E402
from logic.common.processes import ProcessManager, _unbuffered_environment  # noqa: E402
from logic.common.tool_output import BoundedToolOutput, FileToolOutputStore  # noqa: E402
from logic.common.tools import (  # noqa: E402
    BACKGROUND_TOOL_NAMES,
    BUILTIN_TOOLS,
    GIT_TOOL_NAMES,
    READ_ONLY_TOOL_NAMES,
    catalog_subset,
    filesystem,
)
from logic.common.tools import git as git_tools  # noqa: E402
from logic.common.tools.background import process_output, stop_process  # noqa: E402
from logic.common.tools.editing import edit_file  # noqa: E402
from logic.common.tools.shell import run_command  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.inference.types import ToolCall  # noqa: E402
from logic.workflows.staged import _remove_scratch  # noqa: E402
from logic.workflows.stages import STAGES  # noqa: E402
from tests.support.fakes import (  # noqa: E402
    ScriptedChatModel,
    answer,
    calls,
    tool_call,
)

from .conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=300, deadline=None)
SRC = Path(__file__).resolve().parents[2] / "src"

# -- edit_file ----------------------------------------------------------------

TEXT = st.text(alphabet="ab\r\n", max_size=10)
PIECE = st.text(alphabet="ab\r\n", max_size=3)
ENTRY = st.one_of(
    st.tuples(PIECE, PIECE),
    st.sampled_from(["not_object", "not_strings"]),
)
EDITS = st.one_of(
    st.lists(ENTRY, min_size=0, max_size=4),
    st.sampled_from(["missing", "not_array", "undecodable"]),
)


def _py_entry(e):
    if e == "not_object":
        return "x"
    if e == "not_strings":
        return {"old_str": 1, "new_str": "a"}
    return {"old_str": e[0], "new_str": e[1]}


def _classify(message: str) -> dict:
    index = re.search(r"edits\[(\d+)\]", message)
    i = int(index.group(1)) if index else None
    if message.startswith("Error: 'edits' is required"):
        return {"kind": "missing_edits"}
    if "'edits' must be an array" in message:
        return {"kind": "not_array"}
    if "'edits' was sent as text" in message:
        return {"kind": "undecodable"}
    if "must contain at least one" in message:
        return {"kind": "empty_batch"}
    m = re.search(r"at most (\d+) replacements; got (\d+)", message)
    if m:
        return {"kind": "too_many", "limit": int(m.group(1)), "got": int(m.group(2))}
    if "must be an object" in message:
        return {"kind": "not_object", "index": i}
    if "requires string" in message:
        return {"kind": "not_strings", "index": i}
    if "cannot be empty" in message:
        return {"kind": "empty_old", "index": i}
    if "was not found" in message:
        return {"kind": "not_found", "index": i}
    if "appears more than once" in message:  # str.count said 1: the matches overlap
        return {"kind": "ambiguous", "index": i, "count": 1}
    m = re.search(r"appears (\d+) times", message)
    if m:
        return {"kind": "ambiguous", "index": i, "count": int(m.group(1))}
    m = re.search(r"edits\[(\d+)\] and edits\[(\d+)\] target overlapping", message)
    if m:
        return {"kind": "overlap", "index": int(m.group(1)), "other": int(m.group(2))}
    if "changes nothing" in message or "changes anything" in message:
        return {"kind": "no_change", "single": i, "present": "already in" in message}
    raise AssertionError(f"unclassified: {message}")


@mirrors("logic.common.tools.editing.edit_file")
@mirrors("logic.common.tools.editing._plan_replacement")
@mirrors("logic.common.tools.editing._validate_batch_shape")
@mirrors("logic.common.tools.editing._is_consistently_crlf")
@mirrors("logic.common.tools.editing._write_once")
@mirrors("logic.common.tools.editing._text_of")
@mirrors("logic.common.tools.editing._no_change_message")
@mirrors("logic.common.tools.editing._undecodable")
@SETTINGS
@given(text=TEXT, bom=st.booleans(), edits=EDITS, cap=st.sampled_from([None, 1, 2, 20]))
# Three edits that do not overlap, and one that changes nothing, in CRLF text.
@example(text="aab\r\nbba\r\nabb\r\n", bom=False, cap=None,
         edits=[("aab", "x"), ("bba", "y"), ("abb", "z"), ("a", "a")])
def test_edit_file(model, tmp_path_factory, text, bom, edits, cap):
    root = tmp_path_factory.mktemp("ws")
    target = root / "f.txt"
    raw = (codecs.BOM_UTF8 if bom else b"") + text.encode()
    target.write_bytes(raw)
    if edits == "missing":
        py_edits = None
    elif edits == "not_array":
        py_edits = "abc"
    elif edits == "undecodable":
        py_edits = '[{"old_str": "a\\q", "new_str": "b"}]'
    else:
        py_edits = [_py_entry(e) for e in edits]
    result = edit_file("f.txt", py_edits, workspace=Workspace(root),
                       max_edits_per_call=-1 if cap is None else cap)
    lean_edits = edits if isinstance(edits, str) else [
        e if isinstance(e, str) else [e[0], e[1]] for e in edits]
    lean = model("tools_edit_file", bom=bom, text=text, cap=cap, edits=lean_edits)
    if result.startswith("Edited"):
        assert "error" not in lean, (result, lean)
        assert target.read_bytes() == (codecs.BOM_UTF8 if lean["bom"] else b"") + \
            lean["text"].encode()
        assert result.startswith(f"Edited {lean['blocks']} block(s)")
        assert [int(x) for x in re.findall(r"edits\[(\d+)\]", result)] == lean["skipped"]
    else:
        assert target.read_bytes() == raw
        assert "error" in lean, (result, lean)
        got = _classify(result)
        want = lean["error"]
        if got["kind"] == "no_change":
            assert want["kind"] == "no_change"
            assert result == model("tools_no_change_message", skipped=want["skipped"],
                                   path="f.txt", present=want["present"])
            assert got["present"] == want["present"]
            if got["single"] is not None:
                assert want["skipped"] == [got["single"]]
            else:
                assert len(want["skipped"]) > 1
        else:
            assert got == want


TARGETS = {
    "escape": "../outside.txt",
    "refused": ".git/config",
    "settings": "cfg/autose/config.yaml",
    "missing": "absent.txt",
    "not_file": "folder",
    "not_utf8": "latin.txt",
}


@mirrors("logic.common.tools.editing.edit_file")
@pytest.mark.parametrize("target", sorted(TARGETS))
def test_edit_file_target(model, tmp_path, monkeypatch, target):
    """The checks `edit_file` makes on the path before it reads the edits: outside the
    workspace, in git's folder or AutoSE's settings folder, absent, not a file, not UTF-8."""
    root = tmp_path / "ws"
    (root / ".git").mkdir(parents=True)
    (root / ".git" / "config").write_text("a", encoding="utf-8")
    (root / "cfg" / "autose").mkdir(parents=True)
    (root / "cfg" / "autose" / "config.yaml").write_text("a", encoding="utf-8")
    (root / "folder").mkdir()
    (root / "latin.txt").write_bytes(b"caf\xe9")
    monkeypatch.setenv("XDG_CONFIG_HOME", str(root / "cfg"))
    result = edit_file(TARGETS[target], [{"old_str": "a", "new_str": "b"}],
                       workspace=Workspace.at(root))
    assert result.startswith("Error")
    kinds = {"escape": "escape", "refused": "refused", "settings": "refused",
             "missing": "missing", "not_file": "not_file", "not_utf8": "not_utf8"}
    lean = model("tools_edit_file", bom=False, text="a", cap=None, edits=[["a", "b"]],
                 target=kinds[target])
    want = {"escape": "escape", "refused": "refused", "missing": "file_not_found",
            "not_file": "not_file", "not_utf8": "not_utf8"}[kinds[target]]
    assert lean == {"error": {"kind": want}}
    if target == "settings":
        assert "settings folder" in result
    elif target == "refused":
        assert ".git" in result


# -- bounded output -------------------------------------------------------------


class _Store:
    def __init__(self, location):
        self.location = location

    def save(self, tool_name, arguments, result):
        return self.location


@mirrors("logic.common.tool_output.BoundedToolOutput.apply")
@mirrors("logic.common.tool_output.BoundedToolOutput._preview")
@mirrors("logic.common.tool_output.NullToolOutputStore.save")
@SETTINGS
@given(max_chars=st.integers(1, 400), result=st.text(alphabet="ab\né—", max_size=500),
       location=st.one_of(st.none(), st.sampled_from([".autose/tool-output/t-1.txt", "x",
                                                      # a notice longer than the floor (#57)
                                                      ".autose/tool-output/" + "n" * 400])))
def test_preview(model, max_chars, result, location):
    out, loc = BoundedToolOutput(_Store(location), max_chars=max_chars).apply("t", {}, result)
    lean = model("tools_preview", max_chars=max_chars, result=result, location=location)
    assert lean["out"] == out
    assert lean["location"] == loc


@mirrors("logic.common.tool_output.BoundedToolOutput.__init__")
@mirrors("logic.common.tool_output.BoundedToolOutput.clamped")
@SETTINGS
@given(max_chars=st.integers(0, 1000), held=st.integers(0, 1000))
def test_floor_cap(model, max_chars, held):
    """`AutoSE.Tools.Output.floorCap` (DR-011.c6, DR-021.c8, #57): the limit used, configured
    and when a window narrows it."""
    assert BoundedToolOutput(max_chars=max_chars).max_chars == model("tools_floor_cap", max_chars=max_chars)
    narrowed = BoundedToolOutput(max_chars=held).clamped(max_chars).max_chars
    assert narrowed == min(model("tools_floor_cap", max_chars=held),
                           model("tools_floor_cap", max_chars=max_chars))
    assert BoundedToolOutput(max_chars=-1).max_chars is None


@mirrors("logic.common.tool_output.FileToolOutputStore._artifact_name")
@SETTINGS
@given(tool=st.text(alphabet="aZ09_.-/ é!", max_size=8))
def test_safe_name(model, tool):
    name = FileToolOutputStore._artifact_name(tool, {}, "")
    assert name.rsplit("-", 1)[0] == model("tools_safe_name", tool=tool)


@mirrors("logic.common.tool_output.FileToolOutputStore._rotate")
@SETTINGS
@given(mtimes=st.lists(st.integers(1, 4), max_size=6), max_artifacts=st.sampled_from([None, 1, 2, 3]))
def test_rotate(model, tmp_path_factory, mtimes, max_artifacts):
    root = tmp_path_factory.mktemp("ws")
    directory = root / "out"
    directory.mkdir()
    keep = directory / "keep.txt"
    keep.write_text("k")
    for rank, mtime in enumerate(mtimes):
        path = directory / f"f{rank:02d}.txt"
        path.write_text("x")
        os.utime(path, ns=(mtime * 10**9, mtime * 10**9))
    store = FileToolOutputStore(Workspace(root), max_artifacts=max_artifacts)
    store._rotate(directory, keep=keep)
    left = sorted(int(p.name[1:3]) for p in directory.glob("f*.txt"))
    lean = model("tools_rotate", max=max_artifacts,
                 others=[[m, r] for r, m in enumerate(mtimes)])
    assert left == sorted(lean["kept"])
    assert keep.exists()


# -- the failed-write guard ------------------------------------------------------


@mirrors("logic.common.agent._is_error_result")
@SETTINGS
@given(content=st.text(alphabet=" \t\x0b\x0c\x1c\x85\xa0\u3000ErRoOfFuUsSdDnNtT:x", max_size=12))
def test_is_error_result(model, content):
    assert model("tools_is_error_result", content=content) == _is_error_result(content)


class _Stage(BaseAgent):
    name = "test-stage"

    def system_prompt(self) -> str:
        return "You are a test stage."


def _scripted(kind: str, i: int):
    if kind in ("badA", "badB"):
        return calls(tool_call("edit_file", path="t.py",
                               edits=[{"old_str": "zzz" + kind[-1], "new_str": "y"}]))
    if kind == "write":
        return calls(tool_call("write_file", path=f"w{i}.py", content=f"x{i}\n"))
    if kind in ("read", "outside"):
        return calls(tool_call("read_file", path="t.py"))
    if kind == "deny":
        return calls(tool_call("run_command", command="echo no"))
    if kind == "refusedcmd":
        return calls(tool_call("run_command", command="echo hi", cwd="nope"))
    if kind == "denyw":
        return calls(tool_call("write_file", path="no.py", content="x\n"))
    if kind == "unknown":
        return calls(tool_call("delete_file", path="t.py"))
    if kind == "fetch":
        return calls(tool_call("fetch_url", url="http://127.0.0.1:9/"))
    if kind == "fetchok":
        return calls(tool_call("fetch_url", url="https://example.test/"))
    if kind == "wait":
        return calls(tool_call("process_output"))
    if kind == "stopu":
        return calls(tool_call("stop_process", process_id="p999999"))
    return calls(tool_call("run_command", command="echo hi"))


class _DenyTheNoes:
    """Approves every call but the command `echo no` and a write to `no.py`."""

    def request(self, request):
        denied = (request.arguments.get("command") == "echo no"
                  or request.arguments.get("path") == "no.py")
        return ApprovalDecision(approved=not denied, reason="scripted test decision")


@mirrors("logic.common.agent.BaseAgent._iterate")
@mirrors("logic.common.agent.BaseAgent._check_repeated_call")
@mirrors("logic.common.agent.BaseAgent._answer_without_tools")
@mirrors("logic.common.agent.BaseAgent._is_new_evidence")
@mirrors("logic.common.agent._may_have_changed_files")
@settings(max_examples=150, deadline=None)
@given(script=st.lists(st.sampled_from(["badA", "badB", "write", "read", "cmd", "deny",
                                        "denyw", "unknown", "fetch", "fetchok", "wait",
                                        "stopu", "refusedcmd", "outside"]),
                       min_size=1, max_size=5),
       background=st.sampled_from(["none", "empty", "started"]))
# Each kind of call this PR adds, and `cmd`, between two sends of the same failing edit.
@example(script=["badA", "wait", "badA"], background="none")
@example(script=["badA", "wait", "badA"], background="empty")
@example(script=["badA", "wait", "badA"], background="started")
@example(script=["badA", "stopu", "badA"], background="started")
@example(script=["badA", "deny", "badA"], background="none")
@example(script=["badA", "denyw", "badA"], background="none")
@example(script=["badA", "unknown", "badA"], background="none")
@example(script=["badA", "fetch", "badA"], background="none")
@example(script=["badA", "fetchok", "badA"], background="none")
@example(script=["badA", "cmd", "badA"], background="none")
@example(script=["badA", "refusedcmd", "badA"], background="none")
# #120: t.py rewritten with no call in between, then the failing edit again, twice.
@example(script=["badA", "outside", "badA", "badA", "badA"], background="none")
@example(script=["badA", "badA", "outside", "badA", "badA"], background="none")
def test_failed_write_guard(model, tmp_path_factory, script, background):
    root = tmp_path_factory.mktemp("ws")
    (root / "t.py").write_text("def f():\n    pass\n")
    outside = {i for i, kind in enumerate(script) if kind == "outside"}

    class Model(ScriptedChatModel):
        """Before the reply for an `outside` step, t.py is rewritten, as a background
        command (DR-062) can do between two calls."""

        def _next(self, *args, **kwargs):
            if len(self.requests) in outside:
                with (root / "t.py").open("a") as f:
                    f.write(f"# {len(self.requests)}\n")
            return super()._next(*args, **kwargs)

    events = RecordingEventSink()
    manager = None if background == "none" else ProcessManager(stop_grace=0.5)
    overrides = {} if manager is None else {
        name: partial(fn, processes=manager)
        for name, fn in (("run_command", run_command), ("process_output", process_output),
                         ("stop_process", stop_process))
    }
    # A page that loads, without the network; the loopback URL is refused for real.
    real_fetch = BUILTIN_TOOLS["fetch_url"].fn
    overrides["fetch_url"] = lambda url, **kw: (
        "Example Domain." if url == "https://example.test/" else real_fetch(url=url, **kw))
    if manager is not None and background == "started":
        manager.start("echo started", cwd=root)
    agent = _Stage(
        model=Model([_scripted(k, i + 1) for i, k in enumerate(script)] + [answer("done")]),
        tools=catalog_subset("edit_file", "write_file", "read_file", "run_command",
                             "process_output", "stop_process", "fetch_url"),
        workspace=Workspace.at(root), events=events,
        approval_gate=_DenyTheNoes(), approval_policy=ApprovalPolicy.including_edits(),
        tool_overrides=overrides,
    )
    try:
        agent.run("go")
    finally:
        if manager is not None:
            manager.stop_all()
    edits = sum(1 for e in events.of_type("tool_called") if e.data.get("tool") == "edit_file")
    stopped = any("same failing" in e.message for e in events.of_type("agent_stalled"))
    lean = model("tools_failed_writes", calls=script, background=background)
    assert lean == {"edits_run": edits, "stopped": stopped}


class _Execute(_Stage):
    name = "execute"
    requires_changes = True


@mirrors("logic.common.agent.BaseAgent._iterate")
@settings(max_examples=30, deadline=None)
@given(kind=st.sampled_from(["write", "same", "fail", "deny"]))
def test_counts_as_change(model, tmp_path_factory, kind):
    """CODE.requires-changes (#119): Execute's only write counts as a change (no "make the
    changes" reminder) exactly when `countsAsChange` says so. `same` writes back what the file
    holds: a change to the loop, though not to `files_changed` (#77)."""
    root = tmp_path_factory.mktemp("ws")
    (root / "t.py").write_text("a\n")
    if kind == "fail":
        call = tool_call("edit_file", path="t.py", edits=[{"old_str": "zzz", "new_str": "y"}])
    else:
        call = tool_call("write_file", path="no.py" if kind == "deny" else "t.py",
                         content="a\n" if kind == "same" else "b\n")
    events = RecordingEventSink()
    scripted = ScriptedChatModel([calls(call)] + [answer("done")] * 4)
    agent = _Execute(model=scripted,
                     tools=catalog_subset("edit_file", "write_file"),
                     workspace=Workspace.at(root), events=events,
                     approval_gate=_DenyTheNoes(),
                     approval_policy=ApprovalPolicy.including_edits())
    agent.run("go")
    result = next(m["content"] for m in scripted.requests[1]["messages"]
                  if m.get("role") == "tool")
    reminded = any("none were made" in e.message for e in events.of_type("agent_nudged"))
    lean = model("tools_counts_as_change", result=result, executed=kind != "deny")
    assert lean == (not reminded)


# -- environment -------------------------------------------------------------------

NAMES = st.sampled_from(["PATH", "HOME", "AUTOSE_MODEL", "autose_key", "AutoSE_x", "AUTOSEX",
                         "PYTHONUNBUFFERED", "GIT_PAGER", "CI", "AUTOSE_"])
ENVS = st.dictionaries(NAMES, st.sampled_from(["1", "a", ""]), max_size=6)


@mirrors("logic.common.environment.child_environment")
@mirrors("logic.common.processes._unbuffered_environment")
@SETTINGS
@given(env=ENVS, unbuffered=st.booleans())
def test_child_environment(model, env, unbuffered):
    with mock.patch.dict(os.environ, env, clear=True):
        py = child_environment(unbuffered=unbuffered)
        py_unbuffered = _unbuffered_environment()
    pairs = [[k, v] for k, v in env.items()]
    assert dict(model("tools_child_env", env=pairs, unbuffered=unbuffered)) == py
    assert dict(model("tools_child_env", env=pairs, unbuffered=True)) == py_unbuffered


_REAL_RUN = subprocess.run


def _as_git(argv):
    """*argv* as git's, its program named plain `git` (run_git runs git by its absolute path,
    found outside the workspace), or None when it does not run git. In the sandbox (DR-086),
    git is what bubblewrap runs after its `--`; the sandbox's own one-time check of bubblewrap
    is not git."""
    if os.path.basename(argv[0]) != "git":
        if "--" not in argv or os.path.basename(argv[argv.index("--") + 1]) != "git":
            return None
        argv = argv[argv.index("--") + 1 :]
    return ["git", *argv[1:]]


def _run_git_capture(argv_out, kwargs_out, completed):
    def fake(argv, **kwargs):
        git = _as_git(argv)
        if git is None:
            return _REAL_RUN(argv, **kwargs)
        argv = git
        argv_out.append(argv)
        kwargs_out.append(kwargs)
        return completed
    return fake


@mirrors("logic.common.repository.run_git")
@mirrors("logic.common.repository._git_environment")
@mirrors("logic.common.repository._outside_path")
@SETTINGS
@given(env=ENVS)
def test_git_environment(model, env):
    argvs, kwargs = [], []
    done = subprocess.CompletedProcess([], 0, stdout="", stderr="")
    with mock.patch.dict(os.environ, env, clear=True), \
            mock.patch.object(repository.subprocess, "run", _run_git_capture(argvs, kwargs, done)), \
            mock.patch.object(repository, "_carried", lambda root, git: []), \
            mock.patch.object(repository, "_git_program", lambda root: "git"):
        repository.run_git("/tmp", "status")
    assert kwargs[0].get("shell", False) is False
    pairs = [[k, v] for k, v in env.items()]
    assert dict(model("tools_git_env", env=pairs)) == kwargs[0]["env"]


# -- git handlers --------------------------------------------------------------------

PATHS = st.text(alphabet="ab./:-", max_size=6)


@mirrors("logic.common.tools.git.git_status")
@mirrors("logic.common.tools.git.git_diff")
@mirrors("logic.common.tools.git.git_log")
@mirrors("logic.common.tools.git._pathspec")
@mirrors("logic.common.tools.git._git")
@mirrors("logic.common.tools.git._scope")
@SETTINGS
@given(kind=st.sampled_from(["status", "diff", "log"]), path=PATHS, staged=st.booleans(),
       n=st.integers(-5, 300), where=st.sampled_from(["top", "inside", "fails"]))
def test_git_request(model, tmp_path_factory, kind, path, staged, n, where):
    root = tmp_path_factory.mktemp("ws")
    ws = Workspace(root)
    argvs, kwargs = [], []
    # `sub` (the call is limited) unless git says the workspace is a repository's top.
    sub = where != "top"

    def fake(argv, **kw):
        git = _as_git(argv)
        if git is None:
            return _REAL_RUN(argv, **kw)
        argv = git
        # `run_git` switches off what a repository's config could run (DR-025.c912,
        # `AutoSE.Tools.GitGuard.harden`); compared here without it.
        pins = len(repository._NO_PROGRAMS)
        assert argv[2 : 2 + pins] == list(repository._NO_PROGRAMS)
        argv = [
            a for a in [*argv[:2], *argv[2 + pins :]]
            if a not in ("--no-ext-diff", "--no-textconv", "--no-show-signature",
                         "--ignore-submodules=dirty")
        ]
        # Before each call, `run_git` lists the config files git reads (DR-025.c911): a
        # check of its own, not a call the model describes. Here it names none.
        if argv[2:3] == ["config"]:
            return subprocess.CompletedProcess([], 0, stdout="", stderr="")
        argvs.append(argv)
        kwargs.append(kw)
        if argv[2:] == ["rev-parse", "--show-prefix"]:
            if where == "fails":
                return subprocess.CompletedProcess([], 128, stdout="", stderr="fatal: boom")
            return subprocess.CompletedProcess([], 0, stdout="ws/\n" if sub else "\n", stderr="")
        return subprocess.CompletedProcess([], 0, stdout="out", stderr="")

    # No setting carried from the person's own git config (`_carried`): its read is not a call
    # the model describes.
    with mock.patch.object(repository.subprocess, "run", fake), \
            mock.patch.object(repository, "_carried", lambda root, git: []), \
            mock.patch.object(repository, "_git_program", lambda root: "git"):
        if kind == "status":
            result = git_tools.git_status(workspace=ws)
        elif kind == "diff":
            result = git_tools.git_diff(path, staged, workspace=ws)
        else:
            result = git_tools.git_log(n, path, workspace=ws)
    if not path:
        lean_path = ""
    else:
        try:
            lean_path = ws.display(ws.resolve(path))
        except Exception:
            lean_path = None
    lean = model("tools_git_request", kind=kind, staged=staged, n=n, path=lean_path, sub=sub)
    # `_scope` asks git for the workspace's prefix when there is no path.
    scoped = [a for a in argvs if a[2:] == ["rev-parse", "--show-prefix"]]
    asked = [a for a in argvs if a[2:] != ["rev-parse", "--show-prefix"]]
    assert scoped == ([["git", "--no-pager", "rev-parse", "--show-prefix"]]
                      if kind == "status" or not path else [])
    if "argv" in lean:
        assert asked == [lean["argv"]]
    else:
        assert asked == []
        assert result == lean["error"]


@mirrors("logic.common.tools.git._git")
@SETTINGS
@given(ok=st.booleans(), output=st.one_of(
    st.sampled_from(["fatal: Not a git repository (or any parent)", "Error: git timed out",
                     "", "boom", "NOT A GIT REPOSITORY"]),
    st.text(alphabet="aErorNt :", max_size=10)))
def test_git_translate(model, tmp_path_factory, ok, output):
    ws = Workspace(tmp_path_factory.mktemp("ws"))
    with mock.patch.object(git_tools, "run_git", lambda root, *a: (ok, output)):
        py = git_tools._git(ws, "status")
    lean = model("tools_git_translate", ok=ok, output=output)
    assert (lean["ok"], lean["output"]) == py


@mirrors("logic.common.tools.filesystem._pattern_escapes")
@SETTINGS
@given(pattern=st.text(alphabet="ab./\\~$*-", max_size=8))
def test_pattern_escapes(model, pattern):
    from logic.common.tools.filesystem import _pattern_escapes

    assert model("tools_pattern_escapes", pattern=pattern) == _pattern_escapes(pattern)


# -- name matching -----------------------------------------------------------------

LIT = st.sampled_from(list("aAbB.x"))
CLASS = st.tuples(st.booleans(), st.lists(st.sampled_from(["a", "B", "x", "a-b", "A-B"]),
                                          min_size=1, max_size=2)).map(
    lambda t: "[" + ("!" if t[0] else "") + "".join(t[1]) + "]")
PATTERN = st.lists(st.one_of(LIT, st.just("*"), st.just("?"), CLASS, st.just("[")),
                   max_size=4).map("".join)


@mirrors("logic.common.tools.filesystem._matches_name")
@SETTINGS
@given(name=st.text(alphabet="aAbB.x[", max_size=5), pattern=PATTERN)
def test_matches_name(model, name, pattern):
    assert model("tools_matches_name", name=name, pattern=pattern) == \
        filesystem._matches_name(name, pattern)


# -- fact tables ------------------------------------------------------------------


def _functions(tree: ast.AST, prefix: str):
    """Yield (qualified name, node) for every function, methods as Class.method."""
    for node in ast.iter_child_nodes(tree):
        if isinstance(node, ast.ClassDef):
            yield from _functions(node, f"{prefix}.{node.name}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            yield f"{prefix}.{node.name}", node


def _child_sites() -> list[dict]:
    sites = []
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for qualname, fn in _functions(tree, module):
            for node in ast.walk(fn):
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and \
                        ast.unparse(node.func) in ("subprocess.run", "subprocess.Popen"):
                    env = next((k.value for k in node.keywords if k.arg == "env"), None)
                    sites.append({"function": qualname, "call": ast.unparse(node.func),
                                  "env": "none" if env is None else ast.unparse(env)})
                elif isinstance(node, ast.Attribute) and ast.unparse(node) == "webbrowser.open":
                    sites.append({"function": qualname, "call": "webbrowser.open",
                                  "env": "none"})
    return sorted(sites, key=lambda s: (s["function"], s["call"]))


def _calls_in(fn: ast.AST) -> list[str]:
    return [ast.unparse(n.func) for n in ast.walk(fn) if isinstance(n, ast.Call)]


@mirrors("logic.workflows.stages.StageSpec")
@mirrors("logic.workflows.stages._read_only")
@mirrors("logic.workflows.stages.StageSpec.can_write")
@mirrors("logic.common.tool.clone_tools")
@mirrors("logic.common.agent.BaseAgent.__init__")
@mirrors("logic.common.tools.filesystem.find_files")
@mirrors("logic.common.tools.filesystem._search_candidates")
@mirrors("logic.common.tools.filesystem.list_files")
@mirrors("logic.common.agent._normalise_path")
def test_fact_tables(model, tmp_path):
    facts = model("tools_facts")
    assert facts["read_only"] == list(READ_ONLY_TOOL_NAMES)
    assert facts["git"] == list(GIT_TOOL_NAMES)
    assert facts["background"] == list(BACKGROUND_TOOL_NAMES)
    assert sorted(facts["approval_required"]) == sorted(APPROVAL_REQUIRED_TOOLS)
    assert sorted(facts["edit_approval"]) == sorted(EDIT_APPROVAL_TOOLS)
    ws = Workspace(tmp_path)
    assert facts["stages"] == [
        {"name": name, "tools": list(spec.tool_names),
         "guarded": sorted(spec.guard(ws)) if spec.guard else []}
        for name, spec in STAGES.items()
    ]
    for s in facts["stages"]:
        assert {"name": s["name"], "can_write": STAGES[s["name"]].can_write} == {
            "name": s["name"],
            "can_write": any(t in ("write_file", "edit_file") for t in s["tools"])}

    agent_tree = ast.parse((SRC / "logic/common/agent.py").read_text(encoding="utf-8"))
    init = dict(_functions(agent_tree, "agent"))["agent.BaseAgent.__init__"]
    assigned = [ast.unparse(n.value.func) for n in ast.walk(init)
                if isinstance(n, (ast.Assign, ast.AnnAssign))
                and any(ast.unparse(t) == "self._tools"
                        for t in (n.targets if isinstance(n, ast.Assign) else [n.target]))]
    assert assigned == facts["registry_assignments"]
    # The clone really is a different object from the catalog entry.
    stage = STAGES["validate"]
    cloned = {n: t.clone() for n, t in catalog_subset(*stage.tool_names).items()}
    assert all(cloned[n] is not BUILTIN_TOOLS[n] and
               cloned[n].parameters is not BUILTIN_TOOLS[n].parameters for n in cloned)

    shell_src = (SRC / "logic/common/tools/shell.py").read_text(encoding="utf-8")
    # `writesWorkspace` holds run_command for this reason: a shell, as itself or in the
    # sandbox (DR-086).
    sandbox_src = (SRC / "logic/common/sandbox.py").read_text(encoding="utf-8")
    assert "shell=boxed is None" in shell_src and '["/bin/sh", "-c", command]' in sandbox_src

    want_sites = sorted(facts["env_sites"], key=lambda s: (s["function"], s["call"]))
    assert _child_sites() == want_sites

    fs_src = (SRC / "logic/common/tools/filesystem.py").read_text(encoding="utf-8")
    fs_tree = ast.parse(fs_src)
    fns = dict(_functions(fs_tree, "fs"))
    callers = sorted(name.split(".")[-1] for name, fn in fns.items()
                     if "_matches_name" in _calls_in(fn) and not name.endswith("._matches_name"))
    assert callers == facts["matches_name_callers"]
    matcher = [c.split(".")[-1] for c in _calls_in(fns["fs._matches_name"])
               if c.startswith("fnmatch.")]
    assert matcher == facts["matcher_calls"]
    assert sorted(filesystem._SKIP_DIRECTORIES) == facts["skip_directories"]
    assert _result_shapes(fs_src) == facts["result_shapes"]
    from logic.common import agent as agent_module
    assert sorted(agent_module._PATH_ARGUMENT_NAMES) == facts["path_argument_names"]


@mirrors("logic.common.execution.ToolExecutor.execute")
def test_executor_refuses_names_outside_the_registry(tmp_path):
    """`Stages.executes`: a tool not in a stage's registry is not run."""
    ws = Workspace(tmp_path)
    for spec in STAGES.values():
        executor = ToolExecutor(catalog_subset(*spec.tool_names), workspace=ws)
        for name in BUILTIN_TOOLS:
            if name in spec.tool_names:
                continue
            result = executor.execute(ToolCall(id="c", name=name, arguments={"path": "x"}))
            assert result.executed is False


@mirrors("logic.common.execution.ToolExecutor.execute")
@mirrors("logic.common.execution.ToolExecutor._invoke")
@mirrors("logic.common.execution._unexpected_arguments")
@SETTINGS
@given(schema=st.lists(st.sampled_from(["a", "b", "cap"]), unique=True),
       bound=st.dictionaries(st.sampled_from(["cap", "b"]), st.integers(-1, 3), max_size=2),
       model_args=st.dictionaries(st.sampled_from(["a", "b", "cap", "workspace", "processes"]),
                                  st.integers(-1, 3), max_size=4))
def test_dispatch(model, tmp_path_factory, schema, bound, model_args):
    """`Tools.dispatch`: what a handler bound with `partial` receives, or the refusal."""
    from functools import partial

    from logic.common.tool import Tool

    received: list[dict] = []

    def handler(*, workspace, processes=None, **kwargs):
        received.append(kwargs)
        return "ok"

    ws = Workspace(tmp_path_factory.mktemp("ws"))
    tool = Tool("t", "d", {name: {"type": "integer"} for name in schema}, [],
                partial(handler, **bound))
    result = ToolExecutor({"t": tool}, workspace=ws).execute(
        ToolCall(id="c", name="t", arguments=dict(model_args)))
    lean = model("tools_dispatch", schema=schema, bound=[[k, v] for k, v in bound.items()],
                 model=[[k, v] for k, v in model_args.items()])
    if "refused" in lean:
        assert received == []
        assert result.started is False
        assert result.content.startswith("Error: invalid arguments for tool 't'")
    else:
        assert received == [dict(lean["args"])]


@mirrors("logic.workflows.stages.validate_scratch_guard")
@pytest.mark.parametrize(("path", "allowed"), [
    (".autose-scratch/check.py", True), (".autose-scratch", False), ("src/app.py", False),
    ("../x.py", False), (".autose-scratch/../src/a.py", False)])
def test_validate_guard(tmp_path, path, allowed):
    """`Stages.validateWriteAllowed` on the cases its pattern distinguishes."""
    guard = STAGES["validate"].guard(Workspace(tmp_path))["write_file"]
    result = guard(path, "x = 1\n", workspace=Workspace(tmp_path))
    assert (not result.startswith("Error")) == allowed


@mirrors("logic.common.agent.BaseAgent._repeat_key")
def test_repeat_key_keeps_pattern_case():
    """`Names.repeatKey`: a name pattern is compared as given."""
    upper = ToolCall(id="a", name="find_files", arguments={"name_pattern": "PROBLEMS.md"})
    lower = ToolCall(id="b", name="find_files", arguments={"name_pattern": "problems.md"})
    assert BaseAgent._repeat_key(upper) != BaseAgent._repeat_key(lower)
    dot = ToolCall(id="c", name="list_files", arguments={"directory": "./"})
    root = ToolCall(id="d", name="list_files", arguments={"directory": "."})
    assert BaseAgent._repeat_key(dot) == BaseAgent._repeat_key(root)



def _result_shapes(source: str) -> list[str]:
    """The result texts and `sorted(` lines of `filesystem.py`, stripped, in order.

    `not_found` (DR-085) is left out: it words a not-found error and walks the tree to suggest a
    near name, and is not one of the listing results DR-074 keeps unchanged.
    """
    skip: set[int] = set()
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.FunctionDef) and node.name == "not_found":
            skip.update(range(node.lineno, (node.end_lineno or node.lineno) + 1))
    return [line.strip() for number, line in enumerate(source.splitlines(), 1)
            if number not in skip
            and any(k in line for k in ("No files matching", "No matches for", ":{number}:",
                                        "sorted("))]

def test_skip_directories_unchanged_since_before_dr_074():
    """`Names.skipDirectoriesBefore` and `resultShapesBefore` are the values at `40173c9^`."""
    try:
        before = subprocess.run(
            ["git", "show", "40173c9^:src/logic/common/tools/filesystem.py"],
            cwd=SRC.parent, capture_output=True, text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        pytest.skip("git history not available")
    m = re.search(r"_SKIP_DIRECTORIES = frozenset\(\s*\{(.*?)\}", before, re.S)
    assert m is not None
    assert sorted(re.findall(r'"([^"]+)"', m.group(1))) == sorted(filesystem._SKIP_DIRECTORIES)
    now = (SRC / "logic/common/tools/filesystem.py").read_text(encoding="utf-8")
    assert _result_shapes(before) == _result_shapes(now)


# -- the validate stage's scratch directory (DR-008.c7) --------------------------------

_SCRATCH_KIND = st.sampled_from(["absent", "dir", "file", "link"])
_OTHER_KIND = st.sampled_from(["absent", "dir", "file"])
_LINK_TARGET = st.sampled_from(["src", "app.py", ".", "missing", "../outside"])


@mirrors("logic.workflows.staged._remove_scratch")
@mirrors("logic.workflows.stages.scratch_is_link")
@pytest.mark.skipif(os.name == "nt", reason="needs POSIX symlinks")
@settings(max_examples=60, deadline=None)
@given(scratch=_SCRATCH_KIND, target=_LINK_TARGET, src=_OTHER_KIND, app=_OTHER_KIND)
def test_remove_scratch(model, tmp_path_factory, scratch, target, src, app):
    base = tmp_path_factory.mktemp("scratch")
    root = base / "ws"
    root.mkdir()
    (base / "outside").mkdir()
    entries = []
    for name, kind in ((".autose-scratch", scratch), ("src", src), ("app.py", app)):
        path = root / name
        if kind == "dir":
            path.mkdir()
            (path / "inner.txt").write_text("x", encoding="utf-8")
        elif kind == "file":
            path.write_text("x", encoding="utf-8")
        elif kind == "link":
            path.symlink_to(target)
        if kind != "absent":
            entries.append([name, kind, target])
    _remove_scratch(Workspace.at(root))
    lean = model("tools_remove_scratch", entries=entries)
    assert sorted(os.listdir(root)) == sorted(lean)
    assert (base / "outside").is_dir()


@mirrors("logic.common.tools.catalog_subset")
@settings(max_examples=200, deadline=None)
@given(names=st.lists(st.one_of(st.sampled_from(sorted(BUILTIN_TOOLS)),
                                st.from_regex(r"[a-z_]{1,8}", fullmatch=True)), max_size=5))
@example(names=["read_file", "nope", "also_not", "nope"])
@example(names=["edit_file", "read_file", "edit_file"])
@example(names=[])
def test_catalog_subset(model, names):
    """The names asked, in order, or the `KeyError` naming every unknown one."""
    lean = model("tools_catalog_subset", builtin=list(BUILTIN_TOOLS), names=names)
    try:
        got = catalog_subset(*names)
    except KeyError as exc:
        assert lean == {"error": exc.args[0]}
    else:
        assert lean == {"names": list(got)}
        assert all(got[n] is BUILTIN_TOOLS[n] for n in names)



def _tool_json(tool) -> dict:
    return {"name": tool.name, "description": tool.description, "parameters": tool.parameters,
            "required": tool.required}


class _Handler:
    """A replacement handler whose class defines a `precheck`."""

    def __call__(self, **kwargs):
        return "replaced"

    def precheck(self, **kwargs):
        return None


@mirrors("logic.common.tool.Tool.to_openai_schema")
@mirrors("logic.common.tool.tools_schema")
@mirrors("logic.common.tool.Tool.clone")
@mirrors("logic.common.tool.Tool.__call__")
@pytest.mark.parametrize("name", sorted(BUILTIN_TOOLS))
def test_tool_schema_clone_and_call(model, name):
    """`ToolDef.schema`, `toolsSchema`, `clone` and `call` on every built-in tool."""
    from logic.common.tool import tools_schema

    tool = BUILTIN_TOOLS[name]
    assert model("tool_schema", tool=_tool_json(tool)) == tool.to_openai_schema()
    others = [BUILTIN_TOOLS[n] for n in sorted(BUILTIN_TOOLS)[:3]]
    want = [_tool_json(t) for t in others]
    assert model("tools_schema", tools=want) == tools_schema(others) == tools_schema(
        {t.name: t for t in others})
    precheck = "own" if tool.precheck is not None else None
    base = _tool_json(tool) | {"handler": "fn"} | ({"precheck": precheck} if precheck else {})
    for replacement, fn in ((None, None), ({"handler": "plain", "class_has_precheck": False},
                                           lambda **kw: "plain"),
                            ({"handler": "own_class", "class_has_precheck": True,
                              "precheck": "class"}, _Handler())):
        cloned = tool.clone(fn=fn)
        lean = model("tool_clone", tool=base, replacement=replacement)
        assert lean["schema"] == cloned.to_openai_schema()
        assert (cloned.fn is tool.fn) == (lean["handler"] == "fn")
        assert cloned.parameters is not tool.parameters and cloned.required is not tool.required
        got_precheck = (None if cloned.precheck is None else
                        "own" if cloned.precheck is tool.precheck else "class")
        assert lean["precheck"] == got_precheck
    calls = []
    probe = tool.clone(fn=lambda **kw: calls.append(kw) or "ran")
    assert probe(x=1) == "ran" and calls == [{"x": 1}]
    assert model("tool_call", tool=base) == "fn"


#: Prose a model might write: a call with arguments, commas inside values, a part with no key,
#: a call to a tool the stage lacks, braces that never close.
TEXT_CALLS = st.one_of(
    st.text(st.sampled_from(list("call:{}, ab_x1 \t:/-é日\xa0\u3000")), max_size=30),
    st.builds(lambda pre, name, body, post: f"{pre}call:{name}{{{body}}}{post}",
              st.sampled_from(["", "I will ", "call:{", "x"]),
              st.sampled_from(["read_file", "run_command", "nope", "", "réad_file"]),
              st.text(st.sampled_from(list("ab:, -/x_ \té\xa0")), max_size=20),
              st.sampled_from(["", ".", " then call:read_file{path:z}"])),
)


@mirrors("logic.common.toolcalls.parse_text_tool_call")
@settings(max_examples=400, deadline=None)
@given(content=TEXT_CALLS)
@example(content="call:read_file{abc}")  # a part with no key: no arguments, no call
@example(content="call:run_command{command:ls -a, b, cwd:.}")  # a comma inside a value
@example(content="call:read_file{path:a}")
def test_parse_text_tool_call(model, content):
    from logic.common.toolcalls import parse_text_tool_call

    known = ["read_file", "run_command"]
    got = parse_text_tool_call(content, known)
    lean = model("text_tool_call", content=content, known=known)
    if got is None:
        assert lean is None
    else:
        assert lean == {"name": got.name,
                        "arguments": [[k, v] for k, v in got.arguments.items()]}
