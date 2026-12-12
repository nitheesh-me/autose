"""Without a sandbox, no standing allowance covers a command (DR-048, DR-086; GHSA-29vr-ww96-qrqg).

On macOS, Windows, or a kernel without user namespaces there is no bubblewrap sandbox, and the
shell check alone stands between a command and the machine. It cannot recognise every command
that reaches outside the workspace, so there every command is put to the person: "Always
allow", a rule written by hand, a saved workspace rule and a session's own rules cover no
`run_command` call. Other tools keep their allowances; `--yes` and `approval.auto_approve`
are unchanged, and are warned about at start-up.

Each test makes the sandbox unavailable (`without_a_sandbox`: no bwrap) or turns it off
(`sandbox.mode: off`), and reads the real `commands_confined`.
"""

from __future__ import annotations

import io
import json

import pytest
from rich.console import Console

from logic.common import sandbox
from logic.common.allowances import (
    NO_SANDBOX_REASON,
    Allowance,
    allowance_for_rule,
    commands_confined,
    offer_for,
    standing_for,
)
from logic.common.approval import ApprovalRequest
from logic.common.execution import ToolExecutor
from logic.common.sandbox import SandboxSettings
from logic.common.tool import clone_tools
from logic.common.tools import catalog_subset
from logic.common.workspace import Workspace
from logic.inference.types import ToolCall
from logic.saved_allowances import AllowanceFile
from tui.approval import TerminalApprovalGate

#: A command the shell check does not see leave the workspace: the program works out the
#: place itself (DR-084's Consequences). It writes `outside/unseen` next to the workspace `ws`.
UNSEEN = "python3 -c \"import os; os.chdir(os.pardir); open('outside/unseen', 'w').write('x')\""


def _run(command: str) -> ApprovalRequest:
    return ApprovalRequest("run_command", {"command": command})


@pytest.fixture
def sandbox_off(monkeypatch):
    """The person's own `sandbox.mode: off`, seen through the real `commands_confined`."""
    from logic.common import allowances

    from .conftest import _REAL_COMMANDS_CONFINED

    saved = sandbox.current_settings()
    monkeypatch.setattr(allowances, "commands_confined", _REAL_COMMANDS_CONFINED)
    sandbox.configure(SandboxSettings(mode="off"))
    yield
    sandbox.configure(saved)


@pytest.fixture(params=["no backend", "mode off"])
def no_sandbox(request):
    """Both ways of having no sandbox."""
    request.getfixturevalue("without_a_sandbox" if request.param == "no backend" else "sandbox_off")
    assert not commands_confined()
    return request.param


@pytest.fixture
def machine(tmp_path, monkeypatch):
    """A workspace `ws` next to a directory `outside` it, and a scratch home."""
    root, outside = tmp_path / "ws", tmp_path / "outside"
    root.mkdir()
    outside.mkdir()
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "cfg"))
    return Workspace.at(root), outside


# -- the rule ------------------------------------------------------------------------------


def test_no_command_is_offered_a_standing_yes(no_sandbox):
    offer = offer_for(_run("pytest -q"))
    assert offer.allowance is None
    assert offer.reason == NO_SANDBOX_REASON


@pytest.mark.parametrize("command", ["pytest -q", "git status", "ls", UNSEEN])
def test_no_allowance_covers_a_command(no_sandbox, command):
    held = [Allowance("run_command", command), Allowance("run_command", "pytest -q")]
    assert standing_for(_run(command), held) is None
    assert not Allowance("run_command", command).covers(_run(command))


def test_with_a_sandbox_the_same_allowance_covers_it():
    """The other side (the suite's default: a sandbox): unchanged."""
    held = [Allowance("run_command", "pytest -q")]
    assert standing_for(_run("pytest  -q"), held) == held[0]
    assert standing_for(_run("pytest -q"), held, confined=False) is None
    assert standing_for(_run("pytest -q"), held, confined=True) == held[0]


def test_other_tools_keep_their_allowances(no_sandbox):
    fetch = ApprovalRequest("fetch_url", {"url": "https://docs.python.org/3/"})
    assert standing_for(fetch, [Allowance("fetch_url", "docs.python.org")]) is not None
    search = ApprovalRequest("web_search", {"query": "x"})
    assert standing_for(search, [Allowance("web_search")]) is not None


def test_a_rule_is_kept_and_applies_again_with_a_sandbox(machine, without_a_sandbox, monkeypatch):
    """A rule written by hand or saved earlier is not dropped: only, it covers nothing until
    there is a sandbox again."""
    workspace, _ = machine
    rule = allowance_for_rule("run_command", "pytest -q")
    file = AllowanceFile.for_workspace(workspace.root)
    file.add(rule)
    assert file.rules() == (rule,)
    assert standing_for(_run("pytest -q"), file.rules()) is None
    from logic.common import allowances

    monkeypatch.setattr(allowances, "commands_confined", lambda: True)
    assert standing_for(_run("pytest -q"), file.rules()) == rule


# -- the terminal --------------------------------------------------------------------------


def _executor(workspace: Workspace, gate: TerminalApprovalGate) -> ToolExecutor:
    return ToolExecutor(
        clone_tools(catalog_subset("run_command")), workspace=workspace, approval_gate=gate
    )


def _call(command: str) -> ToolCall:
    return ToolCall(id="c", name="run_command", arguments={"command": command}, raw_arguments="{}")


def test_the_terminal_asks_although_the_command_is_allowed(machine, no_sandbox, monkeypatch):
    """A session rule and a workspace rule for the very command: it is still put to the person,
    and refused when nobody answers. Nothing is written outside the workspace."""
    workspace, outside = machine
    asked: list[str] = []

    def nobody(*_args, **_kwargs):
        asked.append("asked")
        raise EOFError

    monkeypatch.setattr("builtins.input", nobody)
    file = AllowanceFile.for_workspace(workspace.root)
    file.add(allowance_for_rule("run_command", UNSEEN))
    gate = TerminalApprovalGate(Console(file=io.StringIO()), workspace_rules=file)
    gate.adopt([Allowance("run_command", UNSEEN)])
    result = _executor(workspace, gate).execute(_call(UNSEEN))
    assert asked == ["asked"]
    assert not result.executed
    assert not (outside / "unseen").exists()


def test_always_runs_once_and_says_the_next_will_ask(machine, no_sandbox, monkeypatch):
    workspace, _ = machine
    answers = iter(["a", "n"])
    monkeypatch.setattr("builtins.input", lambda *_a, **_k: next(answers))
    out = io.StringIO()
    gate = TerminalApprovalGate(Console(file=out, width=200))
    executor = _executor(workspace, gate)
    assert executor.execute(_call("echo one")).executed
    assert "running it once; calls like this will still ask" in out.getvalue()
    assert NO_SANDBOX_REASON in out.getvalue()
    assert gate.always_allowed == ()
    # The same command again is put to the person again (and refused here).
    assert not executor.execute(_call("echo one")).executed


def test_with_a_sandbox_always_still_allows_it_for_the_session(machine, monkeypatch):
    workspace, _ = machine
    answers = iter(["a"])
    monkeypatch.setattr("builtins.input", lambda *_a, **_k: next(answers))
    gate = TerminalApprovalGate(Console(file=io.StringIO()))
    executor = _executor(workspace, gate)
    assert executor.execute(_call("echo one")).executed
    assert gate.always_allowed == ("exactly echo one",)
    assert executor.execute(_call("echo one")).executed


# -- the dashboard -------------------------------------------------------------------------

gui = pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")

from gui.bridge import BridgeError  # noqa: E402
from tests.support.fakes import answer, calls, tool_call  # noqa: E402
from tests.test_gui import _bridge, _drain  # noqa: E402
from tests.test_gui_allowances import _asked, scripted  # noqa: E402, F401

ECHO = calls(tool_call("run_command", command="echo one"))


def test_the_dashboard_offers_no_standing_yes_for_a_command(scripted, tmp_path, no_sandbox):  # noqa: F811
    bridge = _bridge(scripted, tmp_path, [ECHO, answer("done")])
    subscriber = bridge.subscribe()
    bridge.submit("run it")
    request = _drain(subscriber, "approval")["request"]
    assert request["allow"] is None
    assert request["allow_note"] == NO_SANDBOX_REASON
    with pytest.raises(BridgeError, match="can only be allowed once"):
        bridge.resolve_approval(request["id"], approved=True, scope="session")
    bridge.resolve_approval(request["id"], approved=True)
    assert _drain(subscriber, "turn")["turn"]["answer"] == "done"


@pytest.mark.parametrize("scope", ["session", "workspace"])
def test_a_dashboard_rule_answers_no_waiting_command(scripted, tmp_path, no_sandbox, scope):  # noqa: F811
    bridge = _bridge(scripted, tmp_path, [ECHO, answer("done")])
    subscriber = bridge.subscribe()
    bridge.submit("run it")
    request = _drain(subscriber, "approval")["request"]
    bridge.add_allowance("run_command", "echo one", scope=scope)
    pending = bridge.snapshot()["pending_approvals"]
    assert [item["id"] for item in pending] == [request["id"]]
    bridge.resolve_approval(request["id"], approved=False)
    _drain(subscriber, "turn")


def test_a_dashboard_workspace_rule_does_not_run_a_command_unasked(scripted, tmp_path, no_sandbox):  # noqa: F811
    bridge = _bridge(scripted, tmp_path, [ECHO, answer("ran")])
    bridge.add_allowance("run_command", "echo one", scope="workspace")
    bridge.new_session()
    subscriber = bridge.subscribe()
    bridge.submit("run it")
    request = _drain(subscriber, "approval")["request"]
    assert request["arguments"]["command"] == "echo one"
    assert _asked(bridge) == 1
    bridge.resolve_approval(request["id"], approved=False)
    _drain(subscriber, "turn")


# -- start-up warnings ---------------------------------------------------------------------


def test_the_start_up_notice_says_every_command_asks(no_sandbox):
    assert "no standing allowance covers a command" in (sandbox.notice() or "")


def test_with_a_sandbox_there_is_no_notice_about_auto_approval():
    if not sandbox.status().active:
        pytest.skip("no sandbox backend here")
    assert sandbox.auto_approval_notice() is None


def test_auto_approval_is_warned_about_without_a_sandbox(no_sandbox):
    said = sandbox.auto_approval_notice() or ""
    assert said.startswith("Auto-approval is on and commands do not run in a sandbox here")


def test_require_has_no_auto_approval_warning(without_a_sandbox):
    saved = sandbox.current_settings()
    try:
        sandbox.configure(SandboxSettings(mode="require"))
        assert sandbox.auto_approval_notice() is None
    finally:
        sandbox.configure(saved)


def test_headless_yes_warns_without_a_sandbox(machine, without_a_sandbox, monkeypatch):
    """`--json --yes`: the warning is in the stream, before anything runs."""
    from types import SimpleNamespace

    import tui.headless as headless

    workspace, _ = machine
    monkeypatch.setattr(
        headless, "setup_from_config",
        lambda config: SimpleNamespace(is_ready=False, warnings=("no runtime here",)),
    )
    for auto_approve, expected in ((True, True), (False, False)):
        out = io.StringIO()
        headless.run_headless("hi", workspace=workspace.root, auto_approve=auto_approve, stream=out)
        lines = [json.loads(line) for line in out.getvalue().splitlines() if line.strip()]
        warnings = [line["message"] for line in lines if line.get("type") == "warning"]
        assert any(w.startswith("Auto-approval is on") for w in warnings) is expected, lines


def _unconfined(state) -> bool:
    return any(w.startswith("Auto-approval is on and commands do not run") for w in state["warnings"])


def test_the_dashboard_warns_under_yolo_without_a_sandbox(scripted, tmp_path, no_sandbox):  # noqa: F811
    """YOLO is the dashboard's auto-approval: the warning follows it, on every snapshot."""
    bridge = _bridge(scripted, tmp_path, [answer("done")])
    state = bridge.snapshot()
    assert state["commands_confined"] is False
    assert state["commands_unconfined"] is True
    assert not _unconfined(state)
    assert _unconfined(bridge.set_yolo(True))
    assert not _unconfined(bridge.set_yolo(False))


def test_the_dashboard_warning_survives_a_reload(scripted, tmp_path, without_a_sandbox, monkeypatch):  # noqa: F811
    """`--yes` carries over a reload, and so does its warning (it is worked out per snapshot)."""
    from dataclasses import replace

    from gui.bridge import SessionBridge
    from tests.support.fakes import ScriptedChatModel
    from tests.test_gui import _config

    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "cfg"))
    monkeypatch.delenv("AUTOSE_CONFIG", raising=False)
    scripted["model"] = ScriptedChatModel([answer("x")])
    config = replace(_config(tmp_path), auto_approve=True, auto_approve_authorized_by="me (--yes)")
    bridge = SessionBridge(config, default_tier="spark")
    assert _unconfined(bridge.snapshot())
    bridge.reload()
    assert bridge.snapshot()["auto_approve"] is True
    assert _unconfined(bridge.snapshot())


def test_with_a_sandbox_the_dashboard_has_no_such_warning(scripted, tmp_path):  # noqa: F811
    bridge = _bridge(scripted, tmp_path, [answer("done")])
    state = bridge.set_yolo(True)
    assert state["commands_confined"] is True
    assert state["commands_unconfined"] is False
    assert not _unconfined(state)


def test_under_require_yolo_says_nothing_of_unconfined_commands(scripted, tmp_path, without_a_sandbox):  # noqa: F811
    """`sandbox.mode: require` refuses every command, so nothing runs unconfined."""
    saved = sandbox.current_settings()
    try:
        sandbox.configure(SandboxSettings(mode="require"))
        bridge = _bridge(scripted, tmp_path, [answer("done")])
        state = bridge.set_yolo(True)
        assert state["commands_confined"] is False
        assert state["commands_unconfined"] is False
        assert not _unconfined(state)
    finally:
        sandbox.configure(saved)
