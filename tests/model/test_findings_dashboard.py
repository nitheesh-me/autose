"""Regression tests for the divergences the Dashboard part of the Lean model found.

Each test asserts what the Decision Record says should happen. They fail today, so each is
marked `xfail(strict=True)`: a fix turns it into an unexpected pass, which fails the suite until
the marker is removed. The matching Lean witness is named in each docstring; the details are in
`spec/findings/Dashboard.md`.
"""

from __future__ import annotations

import io
import json
import tempfile
import threading

import pytest

from logic.common.events import Event
from logic.inference.registry import Provider, register_provider
from tests.support.fakes import ScriptedChatModel, answer, calls, tool_call

gui = pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")

from gui.bridge import BridgeError, SessionBridge  # noqa: E402
from gui.server import STATIC_ROOT, Dashboard, DashboardHandler  # noqa: E402
from tests.test_gui import _MODEL, _config, _drain, _Gated, _run_palette  # noqa: E402

#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {2: 'nitheesh-me/autose#31', 3: 'nitheesh-me/autose#32', 5: 'nitheesh-me/autose#33', 6: 'nitheesh-me/autose#34', 7: 'nitheesh-me/autose#60', 8: 'nitheesh-me/autose#103', 9: 'nitheesh-me/autose#104', 10: 'nitheesh-me/autose#105', 11: 'nitheesh-me/autose#106', 12: 'nitheesh-me/autose#115', 13: 'nitheesh-me/autose#131'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Dashboard-{n} ({REPORTS.get(n, 'not filed')})")


def seen_in_the_dashboard(n: int):
    """A finding from running the dashboard, with no Lean witness (browser code, or message text)."""
    return pytest.mark.xfail(strict=True, reason=f"dashboard finding, Dashboard-{n} ({REPORTS.get(n, 'not filed')})")


@pytest.fixture
def scripted():
    holder: dict = {}

    class _Catalog:
        def __init__(self, settings):
            pass

        def list_models(self):
            return (_MODEL,)

    register_provider(
        Provider(
            name="test-dashboard",
            chat_model=lambda settings: (
                holder["factory"](settings) if "factory" in holder else holder["model"]
            ),
            catalog=_Catalog,
            is_local=True,
        ),
        replace=True,
    )
    return holder


def _bridge(scripted, tmp_path, script=None) -> SessionBridge:
    scripted["model"] = ScriptedChatModel(script or [answer("done")])
    return SessionBridge(_config(tmp_path), default_tier="spark")


class _Server:
    host = "127.0.0.1"
    token = "t0k"
    allowed_hosts = Dashboard.allowed_hosts


def _authorized(headers: dict[str, str], query: dict[str, list[str]]) -> tuple[bool, list[int]]:
    handler = DashboardHandler.__new__(DashboardHandler)
    handler.server = _Server()
    handler.headers = headers
    sent: list[int] = []
    handler._send_json = lambda payload, status=200: sent.append(int(status))
    return handler._authorized(query), sent


def test_a_running_session_s_tier_cannot_be_changed(scripted, tmp_path):
    """DR-031.c5, fixed by nitheesh-me/autose#31 — `AutoSE.Dashboard.Desk.busy_session_refuses_changes`."""
    gate = threading.Event()
    slow = _Gated([answer("done")], gate=gate)
    scripted["model"] = slow
    bridge = SessionBridge(_config(tmp_path), default_tier="spark")
    try:
        bridge.submit("a long task")
        assert slow.entered.wait(5.0)
        with pytest.raises(BridgeError) as refused:
            bridge.request_tier("craft")
        assert refused.value.status == 409
    finally:
        gate.set()


@finding(3)
def test_workflow_started_survives_a_full_timeline(scripted, tmp_path):
    """DR-033.c1 — `AutoSE.Dashboard.Live.workflow_started_dropped`.

    The dashboard classifies the tier itself by default, so a turn's first events are
    `classification_started` and `classification_finished`, then `workflow_started`.
    """
    bridge = _bridge(scripted, tmp_path)
    live = next(iter(bridge._open.values()))
    live.running = True
    events = ["classification_started", "classification_finished", "workflow_started"]
    events += ["tool_called"] * 399
    for kind in events:
        bridge._on_event(live, Event(type=kind, message="", data={}))
    assert "workflow_started" in [entry["event"] for entry in live.timeline]


@finding(5)
def test_an_unreadable_automation_file_is_never_lost(tmp_path):
    """DR-047.c15 — `AutoSE.Dashboard.Automation.second_unreadable_overwrites_first`."""
    from logic.automation import AutomationStore

    path = tmp_path / ".autose" / "automation.json"
    path.parent.mkdir()
    path.write_text("{ first broken copy", encoding="utf-8")
    store = AutomationStore(tmp_path)
    store.add_schedule({"name": "a", "prompt": "p", "every": 5}, now=0.0)
    path.write_text("{ second broken copy", encoding="utf-8")
    store.add_schedule({"name": "b", "prompt": "p", "every": 5}, now=0.0)
    kept = sorted(p.read_text(encoding="utf-8") for p in path.parent.glob("automation.json*")
                  if p.name != "automation.json")
    assert "{ first broken copy" in kept


def test_a_sigterm_still_ends_the_stream_with_one_terminal_line(tmp_path, monkeypatch):
    """DR-027.c1, fixed by nitheesh-me/autose#34 — `AutoSE.Dashboard.Headless.one_terminal_line`.

    `exit_cleanly_on_termination` turns SIGTERM into `SystemExit(143)` inside the turn;
    `run_headless` now writes the `error` line, then raises it again.
    """
    from logic.session import Session
    from tests.test_headless import _MODEL as HEADLESS_MODEL
    from tui.headless import run_headless

    register_provider(
        Provider(
            name="test-headless-term",
            chat_model=lambda settings: ScriptedChatModel([answer("hi")]),
            catalog=type("C", (), {"__init__": lambda s, x: None,
                                   "list_models": lambda s: (HEADLESS_MODEL,)}),
            is_local=True,
        ),
        replace=True,
    )
    monkeypatch.setenv("AUTOSE_PROVIDER", "test-headless-term")
    monkeypatch.setenv("AUTOSE_MODEL", HEADLESS_MODEL.name)
    monkeypatch.setenv("AUTOSE_BASE_URL", "http://test/v1")

    def terminated(self, prompt, *, tier=None):
        raise SystemExit(143)  # what `_exit_on_signal` raises for SIGTERM

    monkeypatch.setattr(Session, "run", terminated)
    stream = io.StringIO()
    with pytest.raises(SystemExit):
        run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    assert [line["type"] for line in lines].count("result") + [
        line["type"] for line in lines
    ].count("error") == 1


@finding(7)
def test_the_executor_injects_the_process_manager(tmp_path):
    """DR-062.c9 — `AutoSE.Dashboard.Facts.executor_injects_no_manager`."""
    from logic.common.execution import ToolExecutor
    from logic.common.processes import ProcessManager
    from logic.common.tool import Tool
    from logic.common.workspace import Workspace
    from logic.inference.types import ToolCall

    seen: list[object] = []

    def needs_manager(*, workspace, processes):
        seen.append(processes)
        return "ok"

    tool = Tool(name="needs_manager", description="", parameters={}, required=[], fn=needs_manager)
    executor = ToolExecutor({"needs_manager": tool}, workspace=Workspace.at(tmp_path))
    executor.execute(ToolCall(id="c1", name="needs_manager", arguments={}))
    assert seen and isinstance(seen[0], ProcessManager)


# `routeFromRecord` from route.js, run in node: the route a finished run's card draws.
_ROUTE_STAGE = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const [source, route, succeeded] = JSON.parse(fs.readFileSync(0, "utf8"));
const context = { out: {}, humanize: (value) => String(value || "") };
vm.createContext(context);
vm.runInContext(source, context);
context.out.ops = vm.runInContext("routeFromRecord", context)(route, succeeded).ops;
process.stdout.write(JSON.stringify(context.out));
"""


def _finished_route(route: list[dict], succeeded: bool) -> list[dict]:
    import shutil
    import subprocess

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    source = (STATIC_ROOT / "route.js").read_text(encoding="utf-8")
    result = subprocess.run(
        [node, "-e", _ROUTE_STAGE],
        input=json.dumps([source, route, succeeded]),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)["ops"]


@seen_in_the_dashboard(8)
def test_a_run_stopped_after_a_loopback_is_marked_where_it_stopped():
    """No DR sentence covers the route; the stop message and `followups._last_stage` name Plan.

    The route a run stopped at the re-plan review stores (#37's path, with Validate put back,
    since no tier runs it after DR-083).
    """
    route = [
        {"kind": "stage", "stage": "plan", "title": "Plan"},
        {"kind": "stage", "stage": "execute", "title": "Execute"},
        {"kind": "stage", "stage": "validate", "title": "Validate"},
        {"kind": "loopback", "stage": "plan", "unmet": "R1", "detail": ""},
        {"kind": "stage", "stage": "plan", "title": "Plan"},
    ]
    ops = _finished_route(route, succeeded=False)
    assert [op["name"] for op in ops if op["status"] == "halted"] == ["plan"]


@seen_in_the_dashboard(9)
def test_the_menu_gives_the_run_as_the_reason_while_a_run_has_written():
    """DR-060.c6 (out of scope: browser rendering), run in node.

    The session's first run has written a file and is still going (it waits on an approval).
    The menu must not say that nothing changed or that there is nothing to undo.
    """
    out = _run_palette(
        r"""
state.running = true;
state.history = [];
globalThis.focusedRun = () => ({ steps: [{ type: "tool", tool: "write_file", status: "done" }] });
openPalette();
const row = (id) => paletteView.shown.find((item) => item.id === id);
out.diff = [row("run:diff").unavailable, row("run:diff").hint];
out.undo = [row("run:undo").unavailable, row("run:undo").hint];
"""
    )
    assert out["undo"][0] == "after this run", out["undo"]
    assert not out["diff"][0].startswith("nothing"), out["diff"]


def test_a_dashboard_stop_does_not_name_terminal_commands(scripted, tmp_path):
    """DR-045.c15, fixed by nitheesh-me/autose#105 — no theorem (out of scope: message text).

    Execute wrote retry.py and waits on approval for a command; the person presses Stop. The
    answer the dashboard shows used to say to use `/diff` and `/undo`, which the dashboard does
    not have: typed into its request box, `/diff` is sent to the model as a new request. It now
    names the page's own controls (DR-045.c18), and the undo button only on the run it reverts
    (c21).
    """
    plan = "The plan.\n\n## REQUIREMENTS STATUS\n- R1 [Not Started] — add retry"
    scripted["model"] = ScriptedChatModel(
        [
            answer(plan),
            calls(tool_call("write_file", path="retry.py", content="x = 1\n")),
            calls(tool_call("run_command", call_id="call_1", command="echo hi > made.txt")),
            answer("unused"),
        ]
    )
    bridge = SessionBridge(_config(tmp_path), default_tier="craft")
    subscriber = bridge.subscribe()
    bridge.submit("add retry", tier="craft")
    _drain(subscriber, "approval")
    bridge.interrupt()
    turn = _drain(subscriber, "turn")["turn"]
    assert turn["stop_reason"] == "cancelled"
    assert "retry.py" in turn["answer"]
    assert "/diff" not in turn["answer"] and "/undo" not in turn["answer"], turn["answer"]
    assert "See the diff" in turn["answer"] and "Undo these changes" in turn["answer"]
    # The undo button it names is shown on this run: it is the one undo reverts (c21, #102).
    assert bridge.snapshot()["undo_turn"] == 0


@seen_in_the_dashboard(11)
def test_the_menu_says_a_command_s_files_are_not_counted():
    """No DR sentence asks for it; the plan card and the inbox both say it (#37). Run in node."""
    out = _run_palette(
        r"""
state.running = true;
state.pending_plan = { id: "p1", files_changed: ["retry.py"], after_execute: true };
openPalette();
out.hint = paletteView.shown.find((item) => item.id === "plan:p1").hint;
"""
    )
    assert "command" in out["hint"], out["hint"]


_MALFORMED_LINES = r"""
const fs = require("node:fs");
const [app, steps, event, note] = JSON.parse(fs.readFileSync(0, "utf8"));
const escapeHtml = (value) => String(value);
const humanize = (value) => String(value || "");
// The helper both lines use (app.js), when there is one.
const at = app.indexOf("function malformedLine(");
const malformedLine = at < 0 ? undefined
  : new Function("escapeHtml", `${app.slice(at, app.indexOf("\n}\n", at) + 2)}; return malformedLine;`)(escapeHtml);
// The live line: handleEvent's case for the event (app.js), run on its own.
const start = app.indexOf('case "tool_call_malformed":');
const live = app.slice(start, app.indexOf("case ", start + 10));
let pushed = null;
new Function("pushActivity", "malformedLine", "run", "frame", "data", `switch (frame.type) { ${live} }`)(
  (run, line) => { pushed = line; }, malformedLine, {}, { type: event.type, message: event.message }, event.data);
// The same note after a reload (steps.js), worded as the live event.
const from = steps.indexOf("function savedNoteLine(note)");
const saved = steps.slice(from, steps.indexOf("\n}\n", from) + 2);
const savedNoteLine = new Function("escapeHtml", "humanize", "malformedLine", `${saved}; return savedNoteLine;`)(escapeHtml, humanize, malformedLine);
const stored = savedNoteLine(note);
process.stdout.write(JSON.stringify({ live: pushed.html, saved: stored.html }));
"""


def _malformed_lines(error) -> dict:
    """The dashboard's line for the `tool_call_malformed` event the agent loop emits for
    *error*, live (app.js) and after a reload (steps.js, from the note the session keeps)."""
    import shutil
    import subprocess

    from logic.common.agent import BaseAgent
    from logic.common.tools import catalog_subset
    from logic.common.trace import RunTrace, TraceRecorder
    from logic.common.workspace import Workspace

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")

    class Agent(BaseAgent):
        def system_prompt(self):
            return "system"

    events: list[Event] = []
    recorder = TraceRecorder()
    recorder.start()

    class Sink:
        def emit(self, event):
            events.append(event)
            recorder.emit(event)

    with tempfile.TemporaryDirectory() as root:
        model = ScriptedChatModel([error, answer("Use a loop.")])
        Agent(model=model, tools=catalog_subset("read_file"), workspace=Workspace(root),
              events=Sink()).run("Write test cases for check()")
    (event,) = [e for e in events if e.type == "tool_call_malformed"]
    trace = recorder.finish()
    assert trace is not None
    # Saved with the session and read back, as a reload reads it.
    (note,) = [s for s in RunTrace.from_dict(json.loads(json.dumps(trace.to_dict()))).steps
               if s.get("kind") == "tool_call_malformed"]
    app = (STATIC_ROOT / "app.js").read_text(encoding="utf-8")
    steps = (STATIC_ROOT / "steps.js").read_text(encoding="utf-8")
    result = subprocess.run(
        [node, "-e", _MALFORMED_LINES],
        input=json.dumps([app, steps,
                          {"type": event.type, "message": event.message, "data": event.data}, note]),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def test_a_reply_stopped_for_repeating_itself_is_not_called_a_parse_failure():
    """DR-039.c5 (out of scope: browser rendering), fixed by nitheesh-me/autose#115, run in node.

    DR-084 stops a reply that keeps repeating itself and retries it through DR-039; the error
    carries the person's words as `reason` (#110). The dashboard's line, live and after a reload,
    says the reply was stopped because it kept repeating itself, not that a tool call could not
    be parsed, and leaves out the advice written for the model.
    """
    from logic.inference.openai_compatible import _RepetitionCheck, _stop_if_repeating

    class Repeating(_RepetitionCheck):
        def _written_parts(self):
            return ["x1 = check(1)\n"] * 220

    with pytest.raises(Exception) as raised:
        _stop_if_repeating(Repeating())
    lines = _malformed_lines(raised.value)
    for where, line in lines.items():
        assert "could not parse" not in line, (where, line)
        assert "kept repeating itself" in line, (where, line)
        assert "Keep commands short" not in line, (where, line)
        assert "(1/3)" in line, (where, line)


def test_a_tool_call_the_runtime_could_not_parse_is_still_called_one():
    """DR-039.c5, the unchanged case next to #115: Ollama's parser error carries no words for
    the person, so the line still says the runtime could not parse the tool call."""
    from logic.errors import MalformedToolCallError

    lines = _malformed_lines(MalformedToolCallError("XML syntax error on line 3"))
    for where, line in lines.items():
        assert "could not parse" in line and "(1/3)" in line, (where, line)


_STOP_STAGE = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const app = fs.readFileSync(0, "utf8");
// The page's own code, each piece cut from app.js whole: the Stop flag and its handler, the
// card's Stop, and what the page does with a state snapshot (adoptState).
const cut = (head) => {
  const start = app.indexOf(head);
  if (start < 0) throw new Error("not in app.js: " + head);
  return app.slice(start, app.indexOf("\n}\n", start) + 3);
};
const pieces = [cut("let stopRequested = false;"), cut("function renderCardStop()"), cut("function adoptState()")];
const button = () => ({ hidden: true, disabled: false, textContent: "" });
const stubs = `
const runs = { A: { running: true, dom: { stop: button() } }, B: { running: true, dom: { stop: button() } } };
const posted = [];
let state = null;
let approvals = [];
let replaying = false;
const desks = new Map();
const overlays = { setup: { hidden: true } };
const el = () => ({});
const focusId = () => state.focus;
const desk = (id) => ({ run: runs[id] });
const focusedRun = () => runs[state.focus];
const setText = (node, text) => { node.textContent = text; };
const renderStatus = () => renderCardStop();
const post = async (path, body) => { posted.push([path, body]); return { ok: true }; };
const mergeApprovals = () => [];
const noop = () => {};
const toast = noop, startRun = noop, handleEvent = noop, scheduleRun = noop, stopTimer = noop;
const renderHeader = noop, renderConversation = noop, renderRail = noop, renderApproval = noop;
const renderSetupOffer = noop, renderSetupWarnings = noop;
`;
const scenario = `
(async () => {
  const open = [{ session_id: "A" }, { session_id: "B" }];
  // A and B both run; A is focused and the person presses its Stop.
  state = { ready: true, open, focus: "A", running: true, stopping: false };
  await requestStop();
  // The snapshot the page gets on focusing B while A winds down: B runs, nobody stopped it.
  state = { ready: true, open, focus: "B", running: true, stopping: false };
  adoptState();
  const stop = runs.B.dom.stop;
  out.card = { hidden: stop.hidden, disabled: stop.disabled, text: stop.textContent };
  // Pressing B's Stop (a disabled button cannot be clicked; call its handler anyway).
  await requestStop();
  out.posted = posted;
})().then(() => process.stdout.write(JSON.stringify(out)));
`;
const context = { button, out: {}, process, Error };
vm.createContext(context);
vm.runInContext(stubs + pieces.join("\n") + scenario, context);
"""


def _stop_on_another_session() -> dict:
    import shutil
    import subprocess

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    result = subprocess.run(
        [node, "-e", _STOP_STAGE],
        input=(STATIC_ROOT / "app.js").read_text(encoding="utf-8"),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


@seen_in_the_dashboard(13)
def test_a_stop_on_one_session_leaves_another_s_stop_usable():
    """DR-030.c19 (out of scope: browser state), run in node.

    Sessions A and B both run. Stop is pressed on A, then B is focused while A winds down.
    The page's `stopRequested` flag is one for the whole page, so B's Stop reads "Stopping…",
    is disabled, and its handler sends nothing, until B's own run ends.
    """
    out = _stop_on_another_session()
    assert out["card"] == {"hidden": False, "disabled": False, "text": "Stop"}, out["card"]
    assert ["/api/interrupt", {"session": "B"}] in out["posted"], out["posted"]
