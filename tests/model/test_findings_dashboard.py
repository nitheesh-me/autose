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

from logic.common.approval import ApprovalRequest
from logic.common.events import Event
from logic.inference.registry import Provider, register_provider
from tests.support.fakes import ScriptedChatModel, answer, calls, tool_call

gui = pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")

from gui.bridge import BridgeError, SessionBridge, _Live  # noqa: E402
from gui.server import STATIC_ROOT, Dashboard, DashboardHandler  # noqa: E402
from tests.test_gui import _MODEL, _config, _drain, _Gated, _run_palette  # noqa: E402

#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {2: 'nitheesh-me/autose#31', 3: 'nitheesh-me/autose#32', 5: 'nitheesh-me/autose#33', 6: 'nitheesh-me/autose#34', 7: 'nitheesh-me/autose#60', 8: 'nitheesh-me/autose#103', 9: 'nitheesh-me/autose#104', 10: 'nitheesh-me/autose#105', 11: 'nitheesh-me/autose#106', 12: 'nitheesh-me/autose#115', 13: 'nitheesh-me/autose#131', 14: 'nitheesh-me/autose#157', 15: 'nitheesh-me/autose#158', 16: 'nitheesh-me/autose#172', 17: 'nitheesh-me/autose#181', 18: 'nitheesh-me/autose#182', 19: 'nitheesh-me/autose#183', 20: 'nitheesh-me/autose#199'}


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


def test_a_cross_origin_origin_is_refused():
    """DR-029.c5, fixed by GHSA-h38m-xqhp-7jx9 — `AutoSE.Dashboard.Server.cross_origin_refused`
    (the old witness: `other_port_origin_passes_before`).

    A page served by another program on this machine (`http://localhost:3000`) is another origin
    than the dashboard on port 8765; its `Origin` should be refused before the token is looked at.
    """
    ok, sent = _authorized(
        {"Host": "localhost:8765", "Origin": "http://localhost:3000"}, {"token": ["t0k"]}
    )
    assert not ok and sent == [403]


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


def test_workflow_started_survives_a_full_timeline(scripted, tmp_path):
    """DR-033.c1, fixed by nitheesh-me/autose#32 — `AutoSE.Dashboard.Live.workflow_started_survives`.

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


def test_an_unattended_run_never_runs_a_gated_call_without_yes(scripted, tmp_path):
    """DR-047.c13, fixed by GHSA-v5qj-6p4g-8jr9 — `AutoSE.Dashboard.Queue.unattended_never_asks`.

    A rule cannot be added to the session a schedule opened, and a rule the session already
    holds (saved with it, or added before it was handed to a schedule) does not let its
    `run_command` through: without `--yes`, nobody answered, so it is refused.
    """
    from gui.bridge import BridgeError

    bridge = _bridge(scripted, tmp_path)
    live = next(iter(bridge._open.values()))
    assert isinstance(live, _Live)
    live.unattended = True
    live.running = True
    with pytest.raises(BridgeError) as refused:
        bridge.add_allowance("run_command", "pytest", session_id=live.id)
    assert refused.value.status == 409
    assert live.allowances == {}
    from logic.common.allowances import allowance_for_rule

    rule = allowance_for_rule("run_command", "pytest -q")  # covers exactly the call (DR-048)
    live.allowances[rule.key] = rule
    decision = bridge._ask(live, ApprovalRequest("run_command", {"command": "pytest -q"}))
    assert decision.approved is False
    assert decision.reason.startswith("unattended run: run_command needs a person")


def test_a_rule_can_be_added_once_a_scheduled_run_has_finished(scripted, tmp_path):
    """DR-047.c21, c14 — `AutoSE.Approval.Bridge.no_rule_for_an_unattended_run`: the 409 is
    for a run that is going; the person's own next prompt in that session is attended."""
    bridge = _bridge(scripted, tmp_path)
    live = next(iter(bridge._open.values()))
    live.unattended = True
    live.running = False
    added = bridge.add_allowance("run_command", "pytest", session_id=live.id)
    assert added["added"]["pattern"] == "pytest"


class _HookedLock:
    """The bridge's lock, with *hook* run once just after a release: another tab's request
    landing between two critical sections."""

    def __init__(self, lock, *, after: int = 1):
        self._lock = lock
        self.hook = None
        self._after = after

    def __enter__(self):
        return self._lock.__enter__()

    def __exit__(self, *exc):
        self._lock.__exit__(*exc)
        if self.hook is not None:
            self._after -= 1
            if self._after == 0:
                hook, self.hook = self.hook, None
                hook()
        return False


def _parked(bridge, command="pytest -q"):
    from gui.bridge import _Pending

    live = next(iter(bridge._open.values()))
    pending = _Pending(ApprovalRequest("run_command", {"command": command}))
    live.pending[pending.id] = pending
    return live, pending


@pytest.mark.parametrize("how", ["yolo", "workspace rule"])
def test_a_deny_from_another_tab_is_not_overwritten_by_an_allow(scripted, tmp_path, how):
    """GHSA-v5qj-6p4g-8jr9, review round 1: YOLO and a workspace rule answered waiting cards
    after releasing the lock, so a Deny written in between was replaced by an allow and the
    call the person denied ran. The first answer stands."""
    bridge = _bridge(scripted, tmp_path)
    _, pending = _parked(bridge)
    # The workspace path looks up the asking session in a first critical section.
    hooked = _HookedLock(bridge._lock, after=1 if how == "yolo" else 2)
    bridge._lock = hooked
    denied: list = []

    def deny():
        try:
            bridge.resolve_approval(pending.id, approved=False, reason="no")
            denied.append(True)
        except BridgeError:
            denied.append(False)

    hooked.hook = deny
    if how == "yolo":
        bridge.set_yolo(True)
    else:
        from logic.common.allowances import allowance_for_rule

        bridge._add_workspace_allowance(
            allowance_for_rule("run_command", "pytest"), session_id=None
        )
    first_was_deny = denied == [True]
    assert pending.decision is not None
    assert pending.decision.approved is not first_was_deny


def test_a_plan_approve_after_stop_is_refused(scripted, tmp_path):
    """GHSA-v5qj-6p4g-8jr9, review round 1: a plan answer is written under the lock, and only
    if nothing (a stop, another tab) answered it first."""
    from gui.bridge import _PlanPending
    from logic.workflows.review import PlanDecision, PlanReview

    bridge = _bridge(scripted, tmp_path)
    live = next(iter(bridge._open.values()))
    plan = _PlanPending(PlanReview(plan="1. do it", requirements=()))
    plan.decision = PlanDecision.stop("the run was stopped at plan review")
    live.plan_pending = plan
    with pytest.raises(BridgeError) as refused:
        bridge.resolve_plan(plan.id, action="approve")
    assert refused.value.status == 409
    assert plan.decision.action == "stop"


def test_an_unreadable_automation_file_is_never_lost(tmp_path):
    """DR-047.c15, fixed by nitheesh-me/autose#33 — `AutoSE.Dashboard.Automation.unreadable_never_lost`."""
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
    # A third is kept too, each under its own name; the first keeps the name DR-047 gives it.
    path.write_text("{ third broken copy", encoding="utf-8")
    store.add_schedule({"name": "c", "prompt": "p", "every": 5}, now=0.0)
    kept = {p.name: p.read_text(encoding="utf-8") for p in path.parent.glob("automation.json.*")}
    assert kept == {"automation.json.unreadable": "{ first broken copy",
                    "automation.json.unreadable.2": "{ second broken copy",
                    "automation.json.unreadable.3": "{ third broken copy"}
    assert store.problems[-1].endswith("kept as " + str(path.parent / "automation.json.unreadable.3"))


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

    def terminated(self, prompt, *, tier=None, **_):
        raise SystemExit(143)  # what `_exit_on_signal` raises for SIGTERM

    monkeypatch.setattr(Session, "run", terminated)
    stream = io.StringIO()
    with pytest.raises(SystemExit):
        run_headless("do the thing", workspace=tmp_path, stream=stream, tier="spark")
    lines = [json.loads(line) for line in stream.getvalue().splitlines() if line.strip()]
    assert [line["type"] for line in lines].count("result") + [
        line["type"] for line in lines
    ].count("error") == 1


def test_the_executor_does_not_inject_the_process_manager(tmp_path):
    """DR-062.c9, fixed by nitheesh-me/autose#60 (DR amended) —
    `AutoSE.Dashboard.Facts.binding_supplies_manager`."""
    from logic.common.execution import ToolExecutor
    from logic.common.tool import Tool
    from logic.common.workspace import Workspace
    from logic.inference.types import ToolCall

    seen: list[object] = []

    def takes_manager(*, workspace, processes=None):
        seen.append(processes)
        return "ok"

    tool = Tool(name="takes_manager", description="", parameters={}, required=[], fn=takes_manager)
    executor = ToolExecutor({"takes_manager": tool}, workspace=Workspace.at(tmp_path))
    executor.execute(ToolCall(id="c1", name="takes_manager", arguments={"processes": "mine"}))
    assert seen == [None]


# `routeFromRecord` from route.js, run in node: the route a finished run's card draws.
_ROUTE_STAGE = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const [source, route, succeeded] = JSON.parse(fs.readFileSync(0, "utf8"));
const context = { out: {}, humanize: (value) => String(value || "") };
vm.createContext(context);
vm.runInContext(source, context);
context.out.ops = vm.runInContext("routeFromRecord", context)(route, succeeded).ops
  .map((op) => ({ ...op, words: vm.runInContext("stationNote", context)(op) }));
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


def test_a_run_stopped_after_a_loopback_is_marked_where_it_stopped():
    """Fixed by nitheesh-me/autose#103 — no theorem (no DR sentence covers the route).

    The stop message and `followups._last_stage` name Plan.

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
    # The station says which pass it stopped in; the stages it passed stay done.
    assert [(op["name"], op["words"]) for op in ops] == [
        ("plan", "stopped here · pass 2"), ("execute", "done"), ("validate", "done")]
    # A run that stopped in its first pass of a stage, and one that succeeded: as before.
    first = _finished_route(route[:2], succeeded=False)
    assert [(op["name"], op["words"]) for op in first] == [("plan", "done"), ("execute", "stopped here")]
    done = _finished_route(route, succeeded=True)
    assert [op["words"] for op in done] == ["done · 2 passes", "done", "done"]


def test_the_menu_gives_the_run_as_the_reason_while_a_run_has_written():
    """DR-060.c6, fixed by nitheesh-me/autose#104 — no theorem (out of scope: browser rendering).

    Run in node.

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
    assert out["diff"][0] == "after this run", out["diff"]


_SESSION_BAR = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const [app, palette, state, steps] = JSON.parse(fs.readFileSync(0, "utf8"));
const nodes = new Map();
const el = (id) => {
  if (!nodes.has(id)) nodes.set(id, { textContent: "", title: "", disabled: false, classList: { toggle() {} } });
  return nodes.get(id);
};
// The two functions, cut from the page's own scripts.
const cut = (source, name) => {
  const start = source.indexOf(`function ${name}(`);
  return source.slice(start, source.indexOf("\n}\n", start) + 3);
};
const context = {
  el, state, out: {},
  focusId: () => "s-1", openEntry: () => null, sheetNo: () => "S-1",
  setHtml() {}, tierBadgeMarkup: () => "",
  plural: (count, noun) => count + " " + noun + (count === 1 ? "" : "s"),
  focusedRun: () => (steps ? { steps } : null),
};
vm.createContext(context);
vm.runInContext(cut(palette, "runningEdits") + cut(app, "renderSessionBar") + "renderSessionBar();", context);
const button = el("open-diff");
process.stdout.write(JSON.stringify([el("sb-changes-count").textContent, button.disabled, button.title]));
"""


def _session_bar(state: dict, steps: list | None) -> list:
    import shutil
    import subprocess

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    sources = [(STATIC_ROOT / name).read_text(encoding="utf-8") for name in ("app.js", "palette.js")]
    result = subprocess.run(
        [node, "-e", _SESSION_BAR],
        input=json.dumps([*sources, state, steps]),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def test_the_changes_button_counts_the_running_run_s_edits():
    """#104: the session bar's Changes button, while the session's first run has written."""
    wrote = [{"type": "tool", "tool": "write_file", "status": "done"},
             {"type": "tool", "tool": "run_command", "status": "done"}]
    running = {"running": True, "history": []}
    assert _session_bar(running, wrote) == [
        "", True, "This run has made 1 edit so far; its diff opens here when it finishes"]
    # Before it writes, and once nothing is running: as before.
    assert _session_bar(running, wrote[1:]) == ["", True, "Nothing changed in this session yet"]
    assert _session_bar({"running": False, "history": []}, None) == [
        "", True, "Nothing changed in this session yet"]
    # A finished run's files are what the button opens, so they still name it.
    done = {"running": True, "history": [{"changes": [{"path": "a.py"}]}]}
    assert _session_bar(done, wrote) == ["1", False, "1 file changed in this session: see the diffs"]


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


def test_the_menu_says_a_command_s_files_are_not_counted():
    """Fixed by nitheesh-me/autose#106 — no theorem (no DR sentence asks for it).

    The plan card and the inbox both say it (#37). Run in node.
    """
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
    from logic.inference.openai_compatible import _stop_if_repeating, _StreamAccumulator

    # The reader counts what it writes (GHSA-8jv9-hgv7-c8wm): fed the same line, chunk by
    # chunk, as `stream()` does, it is stopped once the window repeats.
    accumulator = _StreamAccumulator()
    with pytest.raises(Exception) as raised:
        for _ in range(220):
            accumulator.absorb({"choices": [{"delta": {"content": "x1 = check(1)\n"}}]})
            _stop_if_repeating(accumulator)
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
const [app, scenario] = JSON.parse(fs.readFileSync(0, "utf8"));
// The page's own code, each piece cut from app.js whole: what Stop records and its handler,
// both Stop controls (the composer's, in renderStatus, and the card's), what the page does with
// a state snapshot (adoptState), and its handling of `busy` and `stopping` frames.
const cut = (head) => {
  const start = app.indexOf(head);
  if (start < 0) throw new Error("not in app.js: " + head);
  return app.slice(start, app.indexOf("\n}\n", start) + 3);
};
const cutCase = (head) => {
  const start = app.indexOf(head);
  if (start < 0) throw new Error("not in app.js: " + head);
  return app.slice(start, app.indexOf("\n    }\n", start) + 7);
};
// What requestStop keeps, from the doc comment above it to the handler itself.
const handler = app.indexOf("async function requestStop()");
const record = app.slice(app.lastIndexOf("\n//:", handler), handler);
const pieces = [
  record,
  cut("async function requestStop()"),
  cut("function renderStatus()"),
  cut("function renderCardStop()"),
  cut("function adoptState()"),
  `function onFrame(id, frame) {\n  switch (frame.kind) {\n${cutCase('case "busy": {')}${cutCase('case "stopping": {')}  }\n}\n`,
];
const stubs = `
const node = () => ({ hidden: true, disabled: false, textContent: "", title: "", className: "",
  style: {}, classList: { add() {}, remove() {} }, setAttribute() {} });
const runs = { A: { running: true, dom: { stop: node() } }, B: { running: true, dom: { stop: node() } } };
// What the server holds for each session; each snapshot is built from it.
const server = { A: { running: true, stopping: false }, B: { running: true, stopping: false } };
const posted = [];
let failing = false;
let state = null;
let approvals = [];
let replaying = false;
let connected = true;
let lastPromptTokens = 0;
const desks = new Map();
const overlays = { setup: { hidden: true } };
const nodes = new Map();
const el = (name) => { if (!nodes.has(name)) nodes.set(name, node()); return nodes.get(name); };
const dom = new Proxy({}, { get: (target, name) => el("dom:" + String(name)) });
const document = { body: { classList: { toggle() {}, contains: () => false } } };
const focusId = () => (state && state.focus) || "";
const isFocused = (id) => Boolean(id) && id === focusId();
const openEntry = (id) => ((state && state.open) || []).find((entry) => entry.session_id === id);
const runningElsewhere = () => [];
const desk = (id) => ({ run: runs[id] || null });
const focusedRun = () => runs[focusId()];
const setText = (target, text) => { target.textContent = text; };
const post = async (path, body) => {
  posted.push([path, body]);
  // A failed request: post() has toasted the error and answers null.
  if (failing) return null;
  server[body.session].stopping = true;
  return { stopping: true, session: body.session };
};
const startRun = (id) => { runs[id].running = true; };
const noop = () => {};
const toast = noop, handleEvent = noop, scheduleRun = noop, stopTimer = noop, setWarmth = noop;
const renderHeader = noop, renderConversation = noop, renderRail = noop, renderApproval = noop;
const renderRate = noop, renderSetupOffer = noop, renderSetupWarnings = noop;
const mergeApprovals = () => [];
const shortId = String, shortenPath = String, formatCount = String, formatWindow = String;
// The snapshot the server sends when the page focuses a session (or any state frame).
const focus = (id) => {
  const open = Object.entries(server).map(([sid, s]) => ({ session_id: sid, running: s.running, stopping: s.running && s.stopping }));
  state = { ready: true, open, focus: id, running: server[id].running, stopping: server[id].running && server[id].stopping };
  adoptState();
};
// A turn ending on the server: its busy frame, then the state frame it broadcasts.
const finish = (id) => {
  server[id] = { running: false, stopping: false };
  onFrame(id, { kind: "busy", running: false });
  focus(focusId());
};
const press = () => requestStop();
const confirm = (id) => onFrame(id, { kind: "stopping" });
// Both Stop controls of the focused session, as drawn.
const view = () => {
  renderStatus();
  const card = runs[focusId()].dom.stop;
  const composer = dom.stop;
  return {
    card: { hidden: card.hidden, disabled: card.disabled, text: card.textContent },
    composer: { hidden: composer.hidden, disabled: composer.disabled, text: composer.textContent },
  };
};
`;
const run = `
(async () => {
${scenario}
  out.posted = posted;
})().then(() => process.stdout.write(JSON.stringify(out)), (error) => { process.stderr.write(String(error.stack)); process.exit(1); });
`;
const context = { out: {}, process, Error, Proxy, Map, Set, Object, JSON, String, Boolean, Array, Math };
vm.createContext(context);
vm.runInContext(stubs + pieces.join("\n") + run, context);
"""


def _run_stop(scenario: str) -> dict:
    """Run `scenario` (JavaScript) against the page's own Stop code, sessions A and B running."""
    import shutil
    import subprocess

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    result = subprocess.run(
        [node, "-e", _STOP_STAGE],
        input=json.dumps([(STATIC_ROOT / "app.js").read_text(encoding="utf-8"), scenario]),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def _stop_on_another_session() -> dict:
    """The repro filed in #131: Stop on A, then B focused while A winds down."""
    return _run_stop(
        """
  focus("A");
  await press();
  confirm("A");
  // The snapshot the page gets on focusing B while A winds down: B runs, nobody stopped it.
  focus("B");
  out.card = view().card;
  // Pressing B's Stop (before #131 it was disabled; call its handler anyway).
  await press();
"""
    )


STOP = {"hidden": False, "disabled": False, "text": "Stop"}
STOPPING = {"hidden": False, "disabled": True, "text": "Stopping…"}
GONE = {"hidden": True, "disabled": False, "text": "Stop"}


def test_a_stop_on_one_session_leaves_another_s_stop_usable():
    """DR-030.c19, fixed by nitheesh-me/autose#131 — no theorem (out of scope: browser state).

    Sessions A and B both run. Stop is pressed on A, then B is focused while A winds down.
    The page's `stopRequested` flag was one for the whole page, so B's Stop read "Stopping…",
    was disabled, and its handler sent nothing, until B's own run ended. The pending stop is
    now kept per session id.
    """
    out = _stop_on_another_session()
    assert out["card"] == STOP, out["card"]
    assert ["/api/interrupt", {"session": "B"}] in out["posted"], out["posted"]
    # A's turn ending while B is focused does not leave B's controls on "Stopping…" either.
    out = _run_stop(
        """
  focus("A");
  await press();
  confirm("A");
  focus("B");
  finish("A");
  out.b = view();
"""
    )
    assert out["b"] == {"card": STOP, "composer": STOP}, out["b"]


def test_stopping_a_then_b_stops_each_and_marks_each():
    """DR-030.c19 (#131): Stop on A, then on B; each posts its own id and each reads "Stopping…"."""
    out = _run_stop(
        """
  focus("A");
  await press();
  out.a = view();
  focus("B");
  out.b_before = view();
  await press();
  out.b = view();
  focus("A");
  out.a_again = view();
"""
    )
    assert out["posted"] == [
        ["/api/interrupt", {"session": "A"}],
        ["/api/interrupt", {"session": "B"}],
    ]
    assert out["a"] == {"card": STOPPING, "composer": STOPPING}
    assert out["b_before"] == {"card": STOP, "composer": STOP}
    assert out["b"] == {"card": STOPPING, "composer": STOPPING}
    assert out["a_again"] == {"card": STOPPING, "composer": STOPPING}


def test_b_finishing_while_a_is_still_stopping_leaves_a_stopping():
    """DR-030.c19 (#131): B's turn ending answers nothing about A's Stop, and B's next turn
    offers its own Stop while A still winds down."""
    out = _run_stop(
        """
  focus("A");
  await press();
  finish("B");
  out.a_focused = view();
  // B's next request starts while A is still winding down, and B is focused.
  server.B = { running: true, stopping: false };
  onFrame("B", { kind: "busy", running: true });
  focus("B");
  out.b_next = view();
  await press();
  focus("A");
  out.a = view();
  finish("A");
  out.a_done = view();
  focus("B");
  finish("B");
  out.b_done = view();
"""
    )
    assert out["a_focused"] == {"card": STOPPING, "composer": STOPPING}
    assert out["b_next"] == {"card": STOP, "composer": STOP}
    assert out["a"] == {"card": STOPPING, "composer": STOPPING}
    assert out["a_done"] == {"card": GONE, "composer": GONE}
    assert out["b_done"] == {"card": GONE, "composer": GONE}
    assert out["posted"] == [
        ["/api/interrupt", {"session": "A"}],
        ["/api/interrupt", {"session": "B"}],
    ]


def test_switching_focus_back_and_forth_keeps_each_session_s_own_stop():
    """DR-030.c19 and c14 (#131): each focus shows that session's stop, from the click or the snapshot.

    A's Stop is pressed before the server has confirmed it, so only the page knows; B's stop
    comes from another tab, so only the snapshot knows. A's turn ends while B is focused, and
    the next turn in A offers Stop again.
    """
    out = _run_stop(
        """
  focus("A");
  await press();
  server.A.stopping = false; // not confirmed yet
  focus("B");
  out.b1 = view();
  focus("A");
  out.a1 = view();
  server.B.stopping = true; // stopped from another tab
  focus("B");
  out.b2 = view();
  await press();
  finish("A");
  out.b3 = view();
  server.A = { running: true, stopping: false }; // A's next turn starts
  onFrame("A", { kind: "busy", running: true });
  focus("A");
  out.a2 = view();
"""
    )
    assert out["b1"] == {"card": STOP, "composer": STOP}
    assert out["a1"] == {"card": STOPPING, "composer": STOPPING}
    assert out["b2"] == {"card": STOPPING, "composer": STOPPING}
    assert out["b3"] == {"card": STOPPING, "composer": STOPPING}
    assert out["a2"] == {"card": STOP, "composer": STOP}
    # B was already stopping by the snapshot; pressing it in this tab still posts, as before
    # #131 (the server answers it again).
    assert out["posted"] == [
        ["/api/interrupt", {"session": "A"}],
        ["/api/interrupt", {"session": "B"}],
    ]


def test_a_failed_interrupt_request_gives_back_only_that_session_s_stop():
    """DR-030.c19 (#131): a failed request for A frees A's Stop, and leaves B's pending stop alone."""
    out = _run_stop(
        """
  focus("B");
  await press();
  server.B.stopping = false; // not confirmed yet: only this tab knows B's Stop
  focus("A");
  failing = true;
  await press();
  out.a_failed = view();
  failing = false;
  await press();
  out.a_retried = view();
  focus("B");
  out.b = view();
"""
    )
    assert out["posted"] == [
        ["/api/interrupt", {"session": "B"}],
        ["/api/interrupt", {"session": "A"}],
        ["/api/interrupt", {"session": "A"}],
    ]
    assert out["a_failed"] == {"card": STOP, "composer": STOP}
    assert out["a_retried"] == {"card": STOPPING, "composer": STOPPING}
    assert out["b"] == {"card": STOPPING, "composer": STOPPING}


def test_each_session_s_own_frame_or_snapshot_ends_its_pending_stop():
    """DR-030.c19 (#131): each way a pending Stop ends works on its own, for its own session only.

    A `busy` frame for A ends A's pending Stop while B is focused, with no snapshot after it;
    a snapshot that shows A no longer running ends it with no `busy` frame. B's pending Stop,
    not yet confirmed by the server, is kept by both.
    """
    out = _run_stop(
        """
  focus("A");
  await press();
  focus("B");
  await press();
  server.A.stopping = false; server.B.stopping = false; // neither confirmed yet
  onFrame("A", { kind: "busy", running: false });
  out.busy_only = [stopsRequested.has("A"), stopsRequested.has("B")];
  server.A = { running: true, stopping: false };
  focus("A");
  await press();
  focus("B");
  server.A = { running: false, stopping: false };
  focus("B");
  out.snapshot_only = [stopsRequested.has("A"), stopsRequested.has("B")];
  out.b = view();
"""
    )
    assert out["busy_only"] == [False, True]
    assert out["snapshot_only"] == [False, True]
    assert out["b"] == {"card": STOPPING, "composer": STOPPING}


def _keyed_bridge(tmp_path, monkeypatch, probed: list):
    """A bridge on vLLM at a closed port, `AUTOSE_API_KEY` set; every probe recorded, none sent."""
    from logic.config import load_config
    from logic.credentials import CredentialStore
    from logic.inference.discovery import DetectedRuntime

    def probe(provider, *, base_url="", timeout=1.5, api_key=""):
        probed.append((provider.name, base_url, api_key))
        return DetectedRuntime(provider=provider.name, base_url=base_url, reachable=False,
                               error="not probed in this test", description="")

    monkeypatch.setattr("logic.inference.discovery.probe_runtime", probe)
    monkeypatch.setattr("logic.connections.probe_runtime", probe)
    for name in ("AUTOSE_CONFIG", "AUTOSE_MODEL", "AUTOSE_CONTEXT_LIMIT", "AUTOSE_WORKSPACE",
                 "OLLAMA_API_KEY"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "xdg"))
    monkeypatch.setenv("AUTOSE_PROVIDER", "vllm")
    monkeypatch.setenv("AUTOSE_BASE_URL", "http://127.0.0.1:9/v1")
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-000-env-abcd")
    (tmp_path / "ws").mkdir()
    config = load_config(workspace_root=tmp_path / "ws")
    return SessionBridge(config, default_tier="spark", config_path=tmp_path / "config.yaml",
                         credentials=CredentialStore(tmp_path / "credentials.yaml"))


def test_connect_refuses_a_key_before_sending_it(tmp_path, monkeypatch):
    """DR-036.c2, fixed by nitheesh-me/autose#157: a typed key the credentials file would
    refuse is refused before the probe.

    Before the fix, Connect probed the address with the key first, and only `CredentialStore.save`
    refused it, so the server had already been sent a key the dashboard then refused.
    """
    probed: list = []
    bridge = _keyed_bridge(tmp_path, monkeypatch, probed)
    probed.clear()
    with pytest.raises(BridgeError, match="cannot contain spaces"):
        bridge.connect("http://127.0.0.1:9/v1", api_key="sk-test 000")
    assert [key for _, _, key in probed] == []


def test_a_key_from_autose_api_key_is_labelled_environment(tmp_path, monkeypatch):
    """DR-036, fixed by nitheesh-me/autose#158: a `KeyView`'s source is `stored`,
    `environment` or `config`.

    Before the fix, a key from `AUTOSE_API_KEY` was passed to `list_connections` as a
    configured key, so its view said `config`, and the settings page showed "from config"
    with no config file at all.
    """
    bridge = _keyed_bridge(tmp_path, monkeypatch, [])
    rows = {row["provider"]: row for row in bridge.providers()["providers"]}
    assert rows["vllm"]["has_key"] and rows["vllm"]["key_source"] == "environment"


def test_a_stored_trace_says_which_step_went_to_the_background():
    """DR-062 ("A step that went to the background says so and links to its terminal") and
    DR-055 ("A stored trace is shaped like a watched run"), fixed by nitheesh-me/autose#172 —
    Dashboard-16.

    Before the fix, a watched run marked the `run_command` step from `process_started`
    (`markBackgroundStep`), but the trace stored with the turn kept no such mark, so after a
    reload the Steps tab showed the same step as "Running sleep 1" with no link to its terminal.
    """
    from logic.common.trace import RunTrace, TraceRecorder

    recorder = TraceRecorder()
    recorder.start()
    recorder.emit(Event("tool_called", data={"tool": "run_command", "call_id": "c1",
                                             "arguments": {"command": "sleep 1", "background": True}}))
    recorder.emit(Event("process_started", "sleep 1", data={"id": "p1", "command": "sleep 1"}))
    recorder.emit(Event("tool_completed", data={"tool": "run_command", "call_id": "c1",
                                                "preview": "Started in the background as process p1: sleep 1"}))
    trace = recorder.finish()
    assert trace is not None
    step = next(s for s in RunTrace.from_dict(trace.to_dict()).steps if s.get("type") == "tool")
    assert step.get("background") == "p1"


def test_a_page_opened_late_in_a_long_stage_can_still_mark_it(scripted, tmp_path):
    """DR-033.c9, fixed by nitheesh-me/autose#181 — `AutoSE.Dashboard.Live.stages_survive`.

    A turn with the tier chosen: once Execute has recorded about 400 events, the timeline still
    holds both stages' `stage_started`, so a page that opens then marks Plan done and Execute
    working.
    """
    bridge = _bridge(scripted, tmp_path)
    live = next(iter(bridge._open.values()))
    live.running = True
    events = [("workflow_started", {"stages": ["plan", "execute"]}),
              ("stage_started", {"stage": "plan"}), ("stage_finished", {"stage": "plan"}),
              ("stage_started", {"stage": "execute"})]
    events += [("tool_called", {"tool": "read_file"})] * 400
    for kind, data in events:
        bridge._on_event(live, Event(type=kind, message="", data=data))
    started = [entry["data"].get("stage") for entry in live.timeline
               if entry["event"] == "stage_started"]
    assert started == ["plan", "execute"]


_RAIL_TIER = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const [app, frames] = JSON.parse(fs.readFileSync(0, "utf8"));
// The page's own two handlers, cut from app.js.
const cut = (name) => {
  const start = app.indexOf(`function ${name}(`);
  return app.slice(start, app.indexOf("\n}\n", start) + 3);
};
const noop = () => {};
const context = {
  out: {}, state: { running: false, focus: "s-1", tier: "spark", open: [{ session_id: "s-1", tier: "spark", running: false }] },
  stopsRequested: new Set(),
  openEntry: (id) => context.state.open.find((entry) => entry.session_id === id),
  isFocused: (id) => id === "s-1", desk: () => ({ run: null, extras: [] }),
  startRun: noop, stopTimer: noop, scheduleRun: noop, renderHeader: noop, renderStatus: noop,
  renderRail: noop, renderRate: noop, noteProcessEvent: noop, toast: noop,
  humanize: (value) => String(value || ""), STREAM_EVENTS: new Set(), STEP_EVENTS: new Set(),
};
vm.createContext(context);
vm.runInContext(cut("handleEvent") + cut("handleFrame"), context);
const tiers = frames.map((frame) => {
  vm.runInContext("handleFrame", context)(frame);
  // The rail row and the session bar read the entry; the header's switch reads `state.tier`.
  return [context.state.open[0].tier, context.state.tier];
});
process.stdout.write(JSON.stringify(tiers));
"""


def _rail_tiers(frames: list[dict]) -> list[list[str]]:
    import shutil
    import subprocess

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    result = subprocess.run(
        [node, "-e", _RAIL_TIER],
        input=json.dumps([(STATIC_ROOT / "app.js").read_text(encoding="utf-8"), frames]),
        capture_output=True, text=True, encoding="utf-8", timeout=30, check=False,
    )
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def test_the_rail_shows_the_tier_a_running_turn_was_sent_with():
    """Fixed by nitheesh-me/autose#182 — no theorem (the rail is drawn in the browser). In node.

    DR-031: "The rail is live while a turn runs". A turn sent with the tier chosen (craft) in a
    session at spark: the server's rail entry says craft from the start, and the page's own
    `handleFrame` and `handleEvent` now say so too, from the `busy` frame that starts the turn.
    """
    busy = {"session": "s-1", "kind": "busy", "running": True,
            "current": {"prompt": "add a retry helper", "requested_tier": "craft", "tier": "craft"}}
    changed = {"session": "s-1", "kind": "event", "event": "tier_changed",
               "message": "spark -> craft", "data": {"previous": "spark", "tier": "craft"}}
    # The rail entry, then the header's switch, after each frame.
    assert _rail_tiers([busy, changed]) == [["craft", "craft"], ["craft", "craft"]]


def test_the_rail_follows_a_tier_the_classifier_raises():
    """#182: a classified turn starts at the session's tier, and `tier_changed` moves the row."""
    busy = {"session": "s-1", "kind": "busy", "running": True,
            "current": {"prompt": "add a retry helper", "requested_tier": "", "tier": "spark"}}
    changed = {"session": "s-1", "kind": "event", "event": "tier_changed",
               "message": "spark -> craft", "data": {"previous": "spark", "tier": "craft"}}
    assert _rail_tiers([busy, changed]) == [["spark", "spark"], ["craft", "craft"]]


def test_the_card_shows_the_key_the_start_up_provider_uses(tmp_path, monkeypatch):
    """DR-036.c5: "Where a provider's key comes from, in order: `AUTOSE_API_KEY` (for the
    configured provider, at start-up, as before); the credentials file; …", and a `KeyView`'s
    source is `stored`, `environment` or `config` — Dashboard-19, fixed by
    nitheesh-me/autose#183 (decided in discussion #185, option 2).

    With a key saved for the start-up provider and `AUTOSE_API_KEY` set, start-up uses the
    variable's key; the card now shows that key, labelled `environment`, with the saved key's
    tail beside it so it can still be removed. Before the fix it showed the saved key's tail,
    labelled `stored`.
    """
    from logic.config import load_config
    from logic.credentials import CredentialStore

    for name in ("AUTOSE_CONFIG", "AUTOSE_MODEL", "AUTOSE_CONTEXT_LIMIT", "AUTOSE_WORKSPACE",
                 "OLLAMA_API_KEY"):
        monkeypatch.delenv(name, raising=False)
    from logic.inference.discovery import DetectedRuntime

    def probe(provider, *, base_url="", timeout=1.5, api_key=""):
        return DetectedRuntime(provider=provider.name, base_url=base_url, reachable=False,
                               error="not probed in this test", description="")

    monkeypatch.setattr("logic.connections.probe_runtime", probe)
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "xdg"))
    monkeypatch.setenv("AUTOSE_PROVIDER", "vllm")
    monkeypatch.setenv("AUTOSE_BASE_URL", "http://127.0.0.1:9/v1")
    monkeypatch.setenv("AUTOSE_API_KEY", "sk-test-000-env-abcd")
    CredentialStore().save("vllm", "sk-test-000-saved-wxyz")
    (tmp_path / "ws").mkdir()
    config = load_config(workspace_root=tmp_path / "ws")
    assert config.inference.api_key.endswith("abcd")  # start-up uses the variable's key
    bridge = SessionBridge(config, default_tier="spark")
    rows = {row["provider"]: row for row in bridge.providers()["providers"]}
    assert (rows["vllm"]["masked_key"], rows["vllm"]["key_source"]) == (
        "••••abcd", "environment")
    assert rows["vllm"]["saved_key"] == "••••wxyz"


# `toolStepMarkup` from inspector.js, run in node: an open step in the Steps tab.
_STEP_ARGS = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const [source, step] = JSON.parse(fs.readFileSync(0, "utf8"));
const context = {
  TOOL_LABELS: { edit_file: { icon: "e", verb: "Editing", key: "path" } },
  escapeHtml: (value) => String(value).replace(/&/g, "&amp;").replace(/</g, "&lt;")
    .replace(/>/g, "&gt;").replace(/"/g, "&quot;").replace(/'/g, "&#039;"),
  humanize: (value) => String(value || ""), elideMiddle: (value) => value,
  formatElapsed: (ms) => `${ms} ms`, terminalLink: () => "", terminalListed: () => false,
};
vm.createContext(context);
vm.runInContext(source, context);
const html = vm.runInContext("toolStepMarkup", context)(step, { openSteps: new Set([step.id]) });
process.stdout.write(JSON.stringify({ html }));
"""


def test_the_steps_tab_shows_a_list_argument():
    """DR-037: "A row expands to show the call's arguments and the result preview.", fixed by
    nitheesh-me/autose#199 — no theorem (browser rendering). In node.

    `toolStepMarkup` wrote each argument with `String(value)`, so `edit_file`'s `edits`, a list
    of objects, read "[object Object]"; it now writes such a value as JSON, as the approval card
    does.
    """
    import shutil
    import subprocess

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    step = {"id": "c1", "type": "tool", "tool": "edit_file", "status": "done", "elapsedMs": 2,
            "preview": "Edited 1 block(s) in a.py",
            "args": {"path": "a.py", "edits": [{"old_str": "x = 1", "new_str": "x = 2"}]}}
    result = subprocess.run(
        [node, "-e", _STEP_ARGS],
        input=json.dumps([(STATIC_ROOT / "inspector.js").read_text(encoding="utf-8"), step]),
        capture_output=True, text=True, encoding="utf-8", timeout=30, check=False,
    )
    assert result.returncode == 0, result.stderr
    html = json.loads(result.stdout)["html"]
    assert "[object Object]" not in html
    assert "x = 1" in html and "x = 2" in html


@pytest.mark.parametrize("host, origin, allowed", [
    ("localhost:8765", "http://localhost:8765", True),
    ("localhost:8765", None, True),
    ("localhost:9000", "http://localhost:9000", True),    # ssh -L 9000:localhost:8765
    ("LOCALHOST:8765", "http://localhost:8765", True),
    ("localhost", "http://localhost", True),
    ("localhost", "http://localhost:80", True),
    ("localhost:443", "https://localhost", True),
    ("localhost:8765", "http://localhost:3000", False),
    ("localhost:8765", "http://localhost", False),
    ("localhost:8765", "https://localhost:8765", True),
    ("localhost:8765", "http://127.0.0.1:8765", False),   # another origin, though the same server
    ("127.0.0.1:8765", "http://127.0.0.1:8765", True),
    ("[::1]:8765", "http://[::1]:8765", True),
    ("[::1]:8765", "http://[::1]:3000", False),
    ("localhost:8765", "null", False),
    ("localhost:8765", "file://", False),
    ("localhost:8765", "chrome-extension://abc", False),
    ("localhost:8765", "http://evil.example:8765", False),
    # A dev proxy or TLS front that rewrites Host: the page is another origin, and is refused.
    ("localhost:8765", "http://localhost:5173", False),
    ("localhost:8765", "https://localhost:9443", False),
])
def test_the_origin_must_be_the_dashboard_s_own(host, origin, allowed):
    """GHSA-h38m-xqhp-7jx9: scheme http(s), and the host and port the request was sent to."""
    headers = {"Host": host} if origin is None else {"Host": host, "Origin": origin}
    ok, sent = _authorized(headers, {"token": ["t0k"]})
    assert ok == allowed
    assert sent == ([] if allowed else [403])


def test_every_interface_still_takes_any_origin():
    """Unchanged: bound to every interface, the token is the control that remains."""

    class _Every(_Server):
        host = "0.0.0.0"

    handler = DashboardHandler.__new__(DashboardHandler)
    handler.server = _Every()
    handler.headers = {"Host": "box.lan:8765", "Origin": "http://other.lan:3000"}
    sent: list[int] = []
    handler._send_json = lambda payload, status=200: sent.append(int(status))
    assert handler._authorized({"token": ["t0k"]}) and sent == []


def test_an_open_session_s_file_cannot_be_deleted_by_a_lookalike_id(scripted, tmp_path):
    """GHSA-h38m-xqhp-7jx9: `x.` names the file of open session `x`; deleting it is refused like
    deleting `x`, and the file stays."""
    bridge = _bridge(scripted, tmp_path, [answer("hi")])
    subscriber = bridge.subscribe()
    target = bridge.submit("go")["session"]
    _drain(subscriber, "turn")
    stored = tmp_path / ".autose" / "sessions" / f"{target}.json"
    assert stored.is_file()
    for lookalike in (f"{target}.", f"{target}/", f".{target}", f"{target}...", target.upper()):
        with pytest.raises(BridgeError) as raised:
            bridge.delete_session(lookalike)
        assert raised.value.status == 409
    assert stored.is_file()


def test_a_lookalike_id_renames_an_open_session_not_saved_yet(scripted, tmp_path):
    """A session that has not run is not on disk yet; `x.` still names its file."""
    bridge = _bridge(scripted, tmp_path, [answer("hi")])
    bridge.new_session()
    fresh = bridge._focus
    assert not (tmp_path / ".autose" / "sessions" / f"{fresh}.json").exists()
    bridge.rename_session(f"{fresh}.", "renamed")
    assert bridge._open[fresh].session.name == "renamed"


def test_a_lookalike_id_renames_the_open_session(scripted, tmp_path):
    """Renaming `x.` while `x` is open renames the open session, so its next save keeps the name
    rather than writing the old one back over the file."""
    bridge = _bridge(scripted, tmp_path, [answer("hi")])
    subscriber = bridge.subscribe()
    target = bridge.submit("go")["session"]
    _drain(subscriber, "turn")
    bridge.rename_session(f"{target}.", "renamed")
    assert bridge._open[target].session.name == "renamed"


def test_a_closed_session_is_still_deleted_by_its_id(scripted, tmp_path):
    """Unchanged: a stored session that is not open is deleted."""
    bridge = _bridge(scripted, tmp_path, [answer("hi")])
    subscriber = bridge.subscribe()
    target = bridge.submit("go")["session"]
    _drain(subscriber, "turn")
    bridge.new_session()
    bridge.close_session(target)
    bridge.delete_session(target)
    assert not (tmp_path / ".autose" / "sessions" / f"{target}.json").exists()


def test_a_case_variant_of_a_closed_session_is_not_redirected_to_an_open_one(scripted, tmp_path):
    """On a case-sensitive file system `ABCDEF.json` and `abcdef.json` are two files. Renaming the
    closed `X` while `x` is open renames `X`'s own file and leaves the open session's name alone;
    deleting it is refused (the guard errs towards refusing)."""
    bridge = _bridge(scripted, tmp_path, [answer("hi")])
    subscriber = bridge.subscribe()
    target = bridge.submit("go")["session"]
    _drain(subscriber, "turn")
    sessions = tmp_path / ".autose" / "sessions"
    variant = target.upper()
    if (sessions / f"{variant}.json").exists():
        pytest.skip("a case-insensitive file system: the two ids are one file")
    data = json.loads((sessions / f"{target}.json").read_text())
    data["id"] = variant
    (sessions / f"{variant}.json").write_text(json.dumps(data))
    bridge.rename_session(variant, "the closed one")
    assert bridge._open[target].session.name != "the closed one"
    assert json.loads((sessions / f"{variant}.json").read_text()).get("name") == "the closed one"
    with pytest.raises(BridgeError) as raised:
        bridge.delete_session(variant)
    assert raised.value.status == 409
