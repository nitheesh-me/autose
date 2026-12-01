"""Regression tests for the divergences the Dashboard part of the Lean model found.

Each test asserts what the Decision Record says should happen. They fail today, so each is
marked `xfail(strict=True)`: a fix turns it into an unexpected pass, which fails the suite until
the marker is removed. The matching Lean witness is named in each docstring; the details are in
`spec/findings/Dashboard.md`.
"""

from __future__ import annotations

import io
import json
import threading

import pytest

from logic.common.approval import ApprovalRequest
from logic.common.events import Event
from logic.inference.registry import Provider, register_provider
from tests.support.fakes import ScriptedChatModel, answer

gui = pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")

from gui.bridge import BridgeError, SessionBridge, _Live  # noqa: E402
from gui.server import Dashboard, DashboardHandler  # noqa: E402
from tests.test_gui import _MODEL, _config, _Gated  # noqa: E402


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Dashboard-{n}")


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


@finding(1)
def test_a_cross_origin_origin_is_refused():
    """DR-029.c5 — `AutoSE.Dashboard.Server.other_port_origin_passes`.

    A page served by another program on this machine (`http://localhost:3000`) is another origin
    than the dashboard on port 8765; its `Origin` should be refused before the token is looked at.
    """
    ok, sent = _authorized(
        {"Host": "localhost:8765", "Origin": "http://localhost:3000"}, {"token": ["t0k"]}
    )
    assert not ok and sent == [403]


@finding(2)
def test_a_running_session_s_tier_cannot_be_changed(scripted, tmp_path):
    """DR-031.c5 — `AutoSE.Dashboard.Desk.tier_changes_while_running`."""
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


@finding(4)
def test_an_unattended_run_never_runs_a_gated_call_without_yes(scripted, tmp_path):
    """DR-047.c13 — `AutoSE.Dashboard.Queue.unattended_own_rule_allows`.

    A rule added to the session a schedule opened lets its `run_command` through, though the
    dashboard was not started with `--yes` and nobody answered the call.
    """
    bridge = _bridge(scripted, tmp_path)
    live = next(iter(bridge._open.values()))
    assert isinstance(live, _Live)
    live.unattended = True
    bridge.add_allowance("run_command", "pytest", session_id=live.id)
    decision = bridge._ask(live, ApprovalRequest("run_command", {"command": "pytest -q"}))
    assert decision.approved is False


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


@finding(6)
def test_a_sigterm_still_ends_the_stream_with_one_terminal_line(tmp_path, monkeypatch):
    """DR-027.c1 — `AutoSE.Dashboard.Headless.sigterm_leaves_no_terminal`.

    `exit_cleanly_on_termination` turns SIGTERM into `SystemExit(143)` inside the turn;
    `run_headless` catches neither it nor any non-`AutoSEError` exception.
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
