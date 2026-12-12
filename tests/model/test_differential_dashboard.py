"""The Dashboard part of the Lean model (`spec/AutoSEModel/Dashboard/`) and the Python it mirrors.

Two kinds of test. Hypothesis tests run generated inputs through a Python function and through
its Lean mirror (`autose-model`, the `dashboard_*` fns) and compare. Table tests recompute, from
the source, the structural facts the model holds as tables (`Dashboard/Facts.lean`) and compare
them with what the model reports, so a code change the table no longer describes fails here.

Mirrors without a differential test, and why: the desk, queue and approval decisions
(`Desk.lean`, `Queue.lean`) are methods of a live `SessionBridge` whose inputs are threads,
sessions and a browser; the headless control flow (`Headless.lean`) needs a whole run. Their
faithfulness rests on reading the code and on the repros in `test_findings_dashboard.py`.
"""

from __future__ import annotations

import ast
import dataclasses
import tempfile
from datetime import date, timedelta
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
from hypothesis import assume, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from .conftest import mirrors  # noqa: E402

SRC = Path(__file__).resolve().parents[2] / "src"
SETTINGS = settings(max_examples=300, deadline=None)


def _tree(module):
    return ast.parse((SRC / (module.replace(".", "/") + ".py")).read_text(encoding="utf-8"))


def _function(tree, name, cls=None):
    scope = tree
    if cls is not None:
        scope = next(n for n in ast.walk(tree) if isinstance(n, ast.ClassDef) and n.name == cls)
    return next(n for n in ast.walk(scope) if isinstance(n, ast.FunctionDef) and n.name == name)


def _dict_keys(node):
    return [k.value for k in node.keys if isinstance(k, ast.Constant)]


def _returned_dict(fn):
    ret = next(n for n in ast.walk(fn) if isinstance(n, ast.Return) and isinstance(n.value, ast.Dict))
    return _dict_keys(ret.value)


def _call_name(call):
    f = call.func
    if isinstance(f, ast.Attribute):
        return f.attr
    if isinstance(f, ast.Name):
        return f.id
    return ""


def _emit_keywords(fn, event):
    for node in ast.walk(fn):
        if (isinstance(node, ast.Call) and _call_name(node) == "_emit" and node.args
                and isinstance(node.args[0], ast.Constant) and node.args[0].value == event):
            return [k.arg for k in node.keywords if k.arg]
    raise AssertionError(event)


def _methods_calling(tree, cls, callee):
    klass = next(n for n in ast.walk(tree) if isinstance(n, ast.ClassDef) and n.name == cls)
    return [item.name for item in klass.body if isinstance(item, ast.FunctionDef) and any(
        isinstance(n, ast.Call) and _call_name(n) == callee for n in ast.walk(item))]


def facts():
    from logic.common.approval import APPROVAL_REQUIRED_TOOLS
    from logic.common.browse import SKIP_DIRECTORIES
    from logic.common.execution import _RESERVED_ARGUMENT_NAMES
    from logic.persistence import SessionRecord
    from logic.prompt_overrides import KNOWN_PROMPT_NAMES
    from logic.tiers import TIERS
    from logic.tuning import Tuning
    from logic.workflows.forge import FORGE_STAGES
    from logic.workflows.stages import STAGES

    headless = _tree("tui.headless")
    bridge = _tree("gui.bridge")
    execution = _tree("logic.common.execution")
    payloads = _tree("gui.payloads")
    automation = _tree("logic.automation")
    browse = _tree("logic.common.browse")
    processes = _tree("logic.common.processes")
    agent = _tree("logic.common.agent")
    app = _tree("tui.app")

    event = _function(headless, "_event")
    event_ret = next(n for n in ast.walk(event) if isinstance(n, ast.Return)).value
    event_fields = [f"{k.value}={ast.unparse(v)}" for k, v in zip(event_ret.keys, event_ret.values, strict=True)]

    run_headless = _function(headless, "run_headless")
    from_setup = next(n for n in ast.walk(run_headless) if isinstance(n, ast.Call) and _call_name(n) == "from_setup")
    writer = _function(headless, "_writer")
    handlers = [ast.unparse(h.type) for h in ast.walk(writer) if isinstance(h, ast.ExceptHandler)]

    publish_callers, publish_frames = [], []
    for node in ast.walk(bridge):
        if isinstance(node, ast.FunctionDef):
            for call in ast.walk(node):
                if isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute) \
                        and call.func.attr == "publish" and ast.unparse(call.func.value) == "self._bus":
                    publish_callers.append(node.name)
                if isinstance(call, ast.Call) and _call_name(call) in ("_publish", "_publish_for"):
                    frame = call.args[-1] if call.args else None
                    if isinstance(frame, ast.Dict):
                        publish_frames.extend(_dict_keys(frame))
    # Payloads spread into frames (`**live.queue_payload()`, `**payload` from `event_payload`).
    publish_frames += _returned_dict(_function(bridge, "queue_payload", "_Live"))
    publish_frames += _returned_dict(_function(payloads, "event_payload"))
    submit =_function(bridge, "submit", "SessionBridge")
    current_keys = []
    for node in ast.walk(submit):
        if isinstance(node, ast.Assign) and ast.unparse(node.targets[0]) == "live.current":
            current_keys = _dict_keys(node.value)

    execute = _function(execution, "execute", "ToolExecutor")
    invoke = _function(execution, "_invoke", "ToolExecutor")
    invoke_call = next(n for n in ast.walk(invoke) if isinstance(n, ast.Call) and _call_name(n) == "tool")

    change_payload = _function(payloads, "change_payload")
    base_keys = _dict_keys(next(n for n in ast.walk(change_payload) if isinstance(n, ast.Dict)))
    turn_payload = _function(payloads, "turn_payload")
    turn_change_calls = [",".join(sorted(k.arg for k in n.keywords if k.arg))
                         for n in ast.walk(turn_payload) if isinstance(n, ast.Call) and _call_name(n) == "change_payload"]

    store = next(n for n in ast.walk(automation) if isinstance(n, ast.ClassDef) and n.name == "AutomationStore")
    touching, fresh = [], []
    for item in store.body:
        if not isinstance(item, ast.FunctionDef) or item.name.startswith("_"):
            continue
        source = ast.unparse(item)
        if "self._schedule" in source or "self._watcher" in source:
            touching.append(item.name)
            if "with self._fresh()" in source:
                fresh.append(item.name)
    escaping = sorted(node.name for node in ast.walk(automation) if isinstance(node, ast.FunctionDef)
                      and any(isinstance(c, ast.Call) and _call_name(c) == "refuse_escaping_command" for c in ast.walk(node)))
    browse_calls = sorted({_call_name(n) for n in ast.walk(browse) if isinstance(n, ast.Call)} - {""})
    open_modes = sorted({n.args[0].value for n in ast.walk(browse) if isinstance(n, ast.Call)
                         and _call_name(n) == "open" and n.args and isinstance(n.args[0], ast.Constant)})
    closers = sorted(set(_methods_calling(bridge, "SessionBridge", "close"))
                     | set(_methods_calling(bridge, "SessionBridge", "stop_managers")))
    headless_closes = any(isinstance(n, ast.Call) and ast.unparse(n.func) == "session.close" for n in ast.walk(run_headless))
    app_closes = any(isinstance(n, ast.Call) and ast.unparse(n.func) == "session.close" for n in ast.walk(app))
    manager = next(n for n in ast.walk(processes) if isinstance(n, ast.ClassDef) and n.name == "ProcessManager")
    emitted = [n.args[0].value for n in ast.walk(manager) if isinstance(n, ast.Call) and _call_name(n) == "_emit"
               and n.args and isinstance(n.args[0], ast.Constant)]
    return {
        "headless_event_fields": event_fields,
        "headless_change_keys": _returned_dict(_function(headless, "_change")),
        "headless_from_setup_keywords": sorted(k.arg for k in from_setup.keywords if k.arg),
        "headless_writer_catches": handlers,
        "bus_publish_callers": sorted(set(publish_callers)),
        "idle_guarded": sorted(_methods_calling(bridge, "SessionBridge", "_require_idle")),
        "published_frame_keys": sorted(set(publish_frames)),
        "rail_payload_keys": sorted(_returned_dict(_function(bridge, "_live_payload", "SessionBridge"))),
        "current_keys": sorted(current_keys),
        "round_usage_keys": _emit_keywords(_function(agent, "_iterate", "BaseAgent"), "round_usage"),
        "tool_called_keys": _emit_keywords(execute, "tool_called"),
        "tool_completed_keys": _emit_keywords(execute, "tool_completed"),
        "invoke_injects": sorted(k.arg for k in invoke_call.keywords if k.arg),
        "reserved_arguments": sorted(_RESERVED_ARGUMENT_NAMES),
        "change_payload_keys": base_keys,
        "turn_payload_change_kwargs": sorted(set(turn_change_calls)),
        "store_methods_touching": sorted(touching),
        "store_methods_fresh": sorted(fresh),
        "automation_escape_checkers": escaping,
        "browse_calls": browse_calls,
        "browse_open_modes": open_modes,
        "skip_directories": sorted(SKIP_DIRECTORIES),
        "forge_stages": list(FORGE_STAGES),
        "design_tools": sorted(STAGES["design"].tool_names),
        "design_artifact": [STAGES["design"].artifact],
        "known_prompt_names": sorted(KNOWN_PROMPT_NAMES),
        "tuning_sections": sorted([f.name for f in dataclasses.fields(Tuning) if f.name != "tiers"]
                                  + list(TIERS)),
        "process_closers": closers + (["tui.headless.run_headless"] if headless_closes else [])
        + (["tui.app"] if app_closes else []),
        "process_events": emitted,
        "session_record_fields": sorted(f.name for f in dataclasses.fields(SessionRecord)),
        "approval_required": sorted(APPROVAL_REQUIRED_TOOLS),
    }


def test_tables_match_the_source(model):
    lean = model("dashboard_facts")
    python = facts()
    for name, table in python.items():
        assert sorted(lean[name]) == sorted(table), name


def test_constants_match_the_source(model):
    from gui.bridge import (
        _FRAME_HISTORY,
        _STREAM_TAIL,
        _TIMELINE_LIMIT,
        MAX_OPEN_SESSIONS,
    )
    from logic.automation import OUTPUT_LIMIT
    from logic.common.browse import MAX_LISTED, MAX_SHOWN_BYTES
    from logic.common.execution import TOOL_PREVIEW_CHARS
    from logic.common.processes import MAX_OUTPUT_LINES, MAX_RUNNING_PER_SESSION

    lean = model("dashboard_facts")
    assert lean["max_open_sessions"] == MAX_OPEN_SESSIONS == 6
    assert lean["max_output_lines"] == MAX_OUTPUT_LINES
    assert lean["max_running"] == MAX_RUNNING_PER_SESSION
    assert lean["output_limit"] == OUTPUT_LIMIT
    assert lean["preview_chars"] == TOOL_PREVIEW_CHARS
    assert lean["max_shown"] == MAX_SHOWN_BYTES
    assert lean["frame_history"] == _FRAME_HISTORY
    assert lean["timeline_limit"] == _TIMELINE_LIMIT
    assert lean["stream_tail"] == _STREAM_TAIL
    assert MAX_LISTED == 5000


# -- the server's trust checks -------------------------------------------------------

HOSTS = st.sampled_from(["localhost", "LOCALHOST", "127.0.0.1", "[::1]", "::1", "evil.example",
                         "192.168.1.5", " localhost ", "", "[::1", "localhost."])
NETLOCS = st.builds(lambda h, p: h + p, HOSTS, st.sampled_from(["", ":8765", ":3000", ":"]))


@mirrors("gui.server._hostname")
@SETTINGS
@given(netloc=NETLOCS)
def test_hostname(model, netloc):
    from gui.server import _hostname

    assert model("dashboard_hostname", netloc=netloc) == _hostname(netloc)


@mirrors("gui.server.DashboardHandler._authorized")
@mirrors("gui.server.DashboardHandler._origin_allowed")
@mirrors("gui.server._port")
@SETTINGS
@given(bound=st.sampled_from(["127.0.0.1", "localhost", "0.0.0.0", "192.168.1.5", "::"]),
       host=NETLOCS, origin=st.one_of(st.none(), NETLOCS),
       scheme=st.sampled_from(["http", "https", "HTTP", "ftp", "null"]),
       presented=st.sampled_from(["t0k", "", "t0", "T0K"]))
def test_authorize(model, bound, host, origin, scheme, presented):
    from urllib.parse import urlparse

    from gui.server import Dashboard, DashboardHandler, _serves_every_interface

    class _Server:
        token = "t0k"
        allowed_hosts = Dashboard.allowed_hosts

    server = _Server()
    server.host = bound
    handler = DashboardHandler.__new__(DashboardHandler)
    handler.server = server
    sent_origin = None if origin is None else ("null" if scheme == "null" else f"{scheme}://{origin}")
    header = {"Origin": sent_origin} if sent_origin is not None else {}
    handler.headers = {"Host": host, **header}
    sent: list[int] = []
    handler._send_json = lambda payload, status=200: sent.append(int(status))
    try:
        parsed = urlparse(sent_origin) if sent_origin is not None else None
        netloc = parsed.netloc if parsed is not None else None
        ok = handler._authorized({"token": [presented]} if presented else {})
    except ValueError:
        # `urlparse` raises on an unbalanced `[` in Origin: the request dies unanswered, which
        # refuses it too. The model takes the netloc as given, so such a case is not compared.
        assume(False)
    python = "ok" if ok else {421: "misdirected", 403: "forbidden", 401: "unauthorized"}[sent[0]]
    lean = model("dashboard_authorize", bound=bound, every=_serves_every_interface(bound),
                 token="t0k", port="8765", host=host, origin=netloc,
                 origin_scheme=parsed.scheme if parsed is not None else None, presented=presented)
    assert lean == f"AutoSE.Dashboard.Server.Decision.{python}"


# -- cron --------------------------------------------------------------------------

FIELD_TEXT = st.lists(st.sampled_from(list("0123456789*-/,")), max_size=7).map("".join)


@mirrors("logic.automation._parse_cron_field")
@SETTINGS
@given(text=FIELD_TEXT, bounds=st.sampled_from([(0, 59), (0, 23), (1, 31), (1, 12), (0, 7)]))
def test_cron_field(model, text, bounds):
    from logic.automation import InvalidAutomationError, _parse_cron_field

    try:
        python = sorted(_parse_cron_field(text, "f", *bounds))
    except InvalidAutomationError:
        python = None
    assert model("dashboard_cron_field", text=text, low=bounds[0], high=bounds[1]) == python


CRON_DAY_FIELDS = st.sampled_from(["*", "1", "15", "1-7", "*/2", "31", "2,30", "5/10", "10-20/3"])
CRON_WEEK_FIELDS = st.sampled_from(["*", "0", "7", "1-5", "*/2", "6,0", "3"])


@mirrors("logic.automation.CronCadence._day_matches")
@SETTINGS
@given(dom=CRON_DAY_FIELDS, dow=CRON_WEEK_FIELDS, offset=st.integers(0, 365 * 4))
def test_day_matches(model, dom, dow, offset):
    from datetime import datetime

    from logic.automation import CronCadence, InvalidAutomationError

    expr = f"0 9 {dom} * {dow}"
    try:
        cadence = CronCadence.parse(expr)
    except InvalidAutomationError:
        assume(False)
    day = date(2024, 1, 1) + timedelta(days=offset)
    python = cadence._day_matches(datetime(day.year, day.month, day.day))
    lean = model("dashboard_day_matches", expr=expr, day=day.day, weekday=(day.weekday() + 1) % 7)
    assert lean == python


@mirrors("logic.automation.CronCadence.parse")
@SETTINGS
@given(dom=CRON_DAY_FIELDS, dow=CRON_WEEK_FIELDS, month=st.sampled_from(["*", "2", "1-6"]))
def test_parse_cron(model, dom, dow, month):
    from logic.automation import CronCadence, InvalidAutomationError

    expr = f"5 9 {dom} {month} {dow}"
    try:
        c = CronCadence.parse(expr)
    except InvalidAutomationError:
        assume(False)
    lean = model("dashboard_parse_cron", expr=expr)
    assert lean["days"] == sorted(c.days) and lean["months"] == sorted(c.months)
    assert lean["weekdays"] == sorted(c.weekdays)
    assert lean["days_restricted"] == c.days_restricted
    assert lean["weekdays_restricted"] == c.weekdays_restricted


@mirrors("logic.automation.OnFailure.fires")
@SETTINGS
@given(pe=st.integers(-1, 2), pd=st.integers(0, 2), ce=st.integers(-1, 2), cd=st.integers(0, 2))
def test_triggers(model, pe, pd, ce, cd):
    from logic.automation import Observation, OnChange, OnFailure

    p, c = Observation(pe, str(pd)), Observation(ce, str(cd))
    lean = model("dashboard_on_failure", prev_exit=pe, prev_digest=pd, cur_exit=ce, cur_digest=cd)
    assert lean == {"failure": OnFailure().fires(p, c), "change": OnChange().fires(p, c)}


TEMPLATE = st.lists(
    st.sampled_from(["{output}", "{exit_code}", "{", "}", "x", " ", "{out", "put}"]), max_size=8
).map("".join)
OUTPUT = st.one_of(
    st.lists(st.sampled_from(["{exit_code}", "{output}", "a", " ", "\n", "}"]), max_size=8).map("".join),
    st.integers(3990, 4100).map(lambda n: "ab" * (n // 2) + "\n"),
)


@mirrors("logic.automation.render_prompt")
@SETTINGS
@given(template=TEMPLATE, output=OUTPUT, code=st.integers(-2, 3))
def test_render_prompt(model, template, output, code):
    from logic.automation import render_prompt

    lean = model("dashboard_render_prompt", template=template, output=output, exit_code=code)
    assert lean == render_prompt(template, output=output, exit_code=code)


# -- background commands -----------------------------------------------------------

COMMAND = st.one_of(
    st.lists(st.sampled_from(list("ab &>|\\;\t") + ["nohup ", "&&", " &", "2>&1"]), max_size=8).map("".join),
    st.sampled_from(["npm run dev &", "nohup x &", "a & b", "a; b &", "&", "nohup &", " & ",
                     "x 2>&1 &", "x |&", "x\\&", "nohup  a  &  "]),
)


@mirrors("logic.common.processes.background_form")
@SETTINGS
@given(command=COMMAND)
def test_background_form(model, command):
    from logic.common.processes import background_form

    assert model("dashboard_bg_form", command=command) == background_form(command)


@mirrors("logic.common.processes.BackgroundProcess.output")
@SETTINGS
@given(chunks=st.lists(st.lists(st.sampled_from(["a", "b", "\n"]), max_size=6).map("".join), max_size=8),
       max_lines=st.integers(1, 4), since=st.integers(0, 12))
def test_output(model, chunks, max_lines, since):
    from logic.common.processes import BackgroundProcess

    process = BackgroundProcess("true", cwd=Path("."), max_lines=max_lines)
    for chunk in chunks:
        process._feed(chunk)
    shown = process.output(since)
    lean = model("dashboard_output", max_lines=max_lines, chunks=chunks, since=since)
    assert lean == {"lines": list(shown.lines), "start": shown.start, "cursor": shown.cursor,
                    "skipped": shown.skipped, "partial": shown.partial}


# -- the bus and the turn record ------------------------------------------------------


@mirrors("gui.bridge._Bus.subscribe")
@settings(max_examples=60, deadline=None)
@given(count=st.integers(0, 700), since=st.integers(0, 720))
def test_replay(model, count, since):
    from gui.bridge import _Bus

    bus = _Bus()
    for i in range(count):
        bus.publish({"n": i + 1})
    subscriber = bus.subscribe(since=since)
    python = []
    while not subscriber.frames.empty():
        python.append(subscriber.frames.get_nowait()[1]["n"])
    assert model("dashboard_replay", count=count, since=since) == python


KINDS = st.sampled_from(["workflow_started", "stage_started", "stage_output_delta",
                         "agent_reasoning_delta", "agent_reasoning", "tool_called"])


def _blank_live():
    from gui.bridge import _Live

    live = _Live.__new__(_Live)
    live.timeline, live.narration, live.thinking = [], "", ""
    live.stage_names, live.stage, live.requirement_counts, live.context_pct = [], None, None, None
    return live


@mirrors("gui.bridge._Live.record")
@SETTINGS
@given(events=st.lists(st.tuples(KINDS, st.sampled_from(["", "ab", "x\ny"])), max_size=30))
def test_record(model, events):
    live = _blank_live()
    for kind, message in events:
        live.record({"event": kind, "message": message, "data": {}})
    lean = model("dashboard_record", events=[list(e) for e in events])
    assert lean == {"timeline": [entry["event"] for entry in live.timeline],
                    "narration": live.narration, "thinking": live.thinking}


@mirrors("gui.bridge._Live.record")
def test_record_bounds(model):
    """The 400-entry and 6,000-character bounds, which generated runs do not reach."""
    live = _blank_live()
    events = [["workflow_started", ""]] + [["tool_called", ""]] * 450
    events += [["stage_output_delta", "z" * 7000], ["agent_reasoning", "r" * 6500]]
    for kind, message in events:
        live.record({"event": kind, "message": message, "data": {}})
    lean = model("dashboard_record", events=events)
    assert lean == {"timeline": [entry["event"] for entry in live.timeline],
                    "narration": live.narration, "thinking": live.thinking}


@mirrors("logic.automation.AutomationStore._save")
@settings(max_examples=40, deadline=None)
@given(unreadable=st.lists(st.booleans(), max_size=5))
def test_unreadable_saves(model, unreadable):
    """Each step writes `automation.json` (readable or not), then saves through the store: the
    copies kept beside it, oldest name first, are the unreadable contents in order (#33)."""
    from logic.automation import AutomationStore

    with tempfile.TemporaryDirectory() as root:
        path = Path(root) / ".autose" / "automation.json"
        path.parent.mkdir()
        store = AutomationStore(Path(root))
        for i, bad in enumerate(unreadable):
            # Sizes differ step to step, so the store sees each write as a change.
            path.write_text(("{" + "x" * (i + 1)) if bad else ('{"version": 1}' + " " * i),
                            encoding="utf-8")
            store.add_schedule({"name": f"s{i}", "prompt": "p", "every": 5}, now=0.0)

        def order(kept: Path) -> int:
            suffix = kept.name.removeprefix("automation.json.unreadable")
            return int(suffix.lstrip(".") or 1)

        kept = sorted(path.parent.glob("automation.json.unreadable*"), key=order)
        python = [len(k.read_text(encoding="utf-8")) - 2 for k in kept]
    assert model("dashboard_unreadable_saves", unreadable=unreadable) == python


def _record_both(model, events):
    live = _blank_live()
    for kind, message in events:
        live.record({"event": kind, "message": message, "data": {}})
    lean = model("dashboard_record", events=events)
    assert lean == {"timeline": [entry["event"] for entry in live.timeline],
                    "narration": live.narration, "thinking": live.thinking}


@mirrors("gui.bridge._Live.record")
@settings(max_examples=40, deadline=None)
@given(kinds=st.lists(st.sampled_from(["workflow_started", "stage_started", "tool_called",
                                       "classification_started"]),
                      min_size=395, max_size=430))
def test_record_full(model, kinds):
    """Full timelines with pinned entries anywhere (#181): which entry each record drops."""
    _record_both(model, [[kind, ""] for kind in kinds])


@mirrors("gui.bridge._Live.record")
@pytest.mark.parametrize("events", [
    # Every entry after the head pinned: the oldest `stage_started` goes, never `workflow_started`.
    ["tool_called", "workflow_started"] + ["stage_started"] * 405,
    ["tool_called"] + ["stage_started"] * 200 + ["workflow_started"] + ["stage_started"] * 205,
    # Every entry after the head `workflow_started`: the oldest of them goes.
    ["tool_called"] + ["workflow_started"] * 405,
])
def test_record_all_pinned(model, events):
    _record_both(model, [[kind, ""] for kind in events])


# -- small pure functions -------------------------------------------------------------


@mirrors("logic.common.execution._preview")
@SETTINGS
@given(content=st.one_of(st.text(alphabet="ab \n", max_size=20),
                         st.integers(1190, 1210).map(lambda n: "a" * (n - 3) + "   ")))
def test_preview(model, content):
    from logic.common.execution import _preview

    assert model("dashboard_preview", content=content) == _preview(content)


@mirrors("logic.persistence.request_title")
@SETTINGS
@given(prompt=st.one_of(
    st.lists(st.sampled_from(["a", "b", " ", "\n", "\t", "\n\n"]), max_size=12).map("".join),
    st.integers(60, 90).map(lambda n: "w " * n)))
def test_request_title(model, prompt):
    from logic.persistence import request_title

    assert model("dashboard_request_title", prompt=prompt) == request_title(prompt)
