"""The terminal Adapter: it renders and gates, and decides nothing (DR-002)."""

from __future__ import annotations

import importlib
import importlib.util
import io
from types import SimpleNamespace

import pytest
from rich.console import Console

from logic.common.allowances import Allowance
from logic.common.approval import ApprovalRequest
from logic.common.events import Event
from logic.common.workspace import Workspace
from logic.inference.catalog import ModelInfo
from logic.inference.discovery import DetectedRuntime
from logic.inference.registry import Provider, register_provider
from logic.inference.settings import InferenceSettings
from logic.session import Session
from logic.tiers import CRAFT, SPARK
from tests.support.commands import SLEEP
from tests.support.fakes import ScriptedChatModel, answer, calls, tool_call
from tui.activity import ActivityIndicator
from tui.approval import TerminalApprovalGate
from tui.cli import main, parse_args
from tui.commands import command_help, dispatch, is_command
from tui.keys import CTRL_O, KeyReader, strip_escapes
from tui.render import (
    answer_markdown,
    approval_panel,
    banner,
    denied_line,
    format_tokens,
    loopback_notice,
    model_table,
    reasoning_transcript,
    runtime_table,
    status_line,
    thinking_block,
    thinking_hidden_line,
    thinking_summary,
    tier_table,
)

_MODEL = ModelInfo(name="gemma4:12b", context_length=262144, supports_tools=True)


def _console() -> Console:
    return Console(file=io.StringIO(), width=100, force_terminal=False, highlight=False)


def _render(renderable) -> str:
    console = _console()
    console.print(renderable)
    return console.file.getvalue()


@pytest.fixture
def session(tmp_path):
    def factory(settings):
        return ScriptedChatModel([answer("hi")])

    class _Catalog:
        def __init__(self, settings):
            pass

        def list_models(self):
            return (_MODEL, ModelInfo(name="tiny:1b", supports_tools=False))

    register_provider(
        Provider(name="test-tui", chat_model=factory, catalog=_Catalog, is_local=True),
        replace=True,
    )
    return Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
    )


class _App:
    """The minimum an ``App`` must expose for a command handler."""

    def __init__(self, session, console, gate):
        self.session = session
        self.console = console
        self.approval_gate = gate
        self.activity = ActivityIndicator(console)

    def print_status(self):
        self.console.print(status_line(self.session))


@pytest.fixture
def app(session):
    console = _console()
    return _App(session, console, TerminalApprovalGate(console))


# -- rendering ---------------------------------------------------------------


def test_the_banner_names_the_product_and_version():
    assert "AutoSE" in _render(banner("1.2.3")) and "1.2.3" in _render(banner("1.2.3"))


def test_the_status_line_shows_model_tier_workspace_and_context(session):
    rendered = _render(status_line(session))
    assert "gemma4:12b" in rendered
    assert SPARK in rendered
    assert "256k" in rendered


def test_the_model_table_marks_tool_capability(session):
    rendered = _render(
        model_table(
            (ModelInfo(name="a", supports_tools=True), ModelInfo(name="b", supports_tools=False)),
            current="a",
        )
    )
    assert "✓" in rendered and "✗" in rendered


def test_the_runtime_table_distinguishes_running_empty_and_absent():
    rendered = _render(
        runtime_table(
            (
                DetectedRuntime("ollama", "http://a/v1", True, (_MODEL,)),
                DetectedRuntime("vllm", "http://b/v1", True, ()),
                DetectedRuntime("lm-studio", "http://c/v1", False),
            )
        )
    )
    assert "ollama" in rendered and "none" in rendered and "—" in rendered


def test_the_tier_table_reports_readiness_for_every_tier(session):
    rendered = _render(tier_table(session))
    assert rendered.count("ready") == len(session.implemented_tiers)
    for tier in (SPARK, CRAFT):
        assert tier in rendered


def test_the_approval_panel_shows_the_exact_call():
    """DR-012: the concrete arguments, not a generic notice."""
    rendered = _render(
        approval_panel(ApprovalRequest("run_command", {"command": "rm -rf build"}))
    )
    assert "run_command" in rendered
    assert "rm -rf build" in rendered


def test_the_approval_panel_spells_out_every_answer():
    """The prompt used to show only its default, which read as the only option."""
    rendered = _render(approval_panel(ApprovalRequest("run_command", {"command": "ls"})))
    assert "[y]" in rendered and "[n]" in rendered and "[a]" in rendered
    assert "type a reason" in rendered


def test_the_approval_panel_shows_arguments_the_summary_omits():
    rendered = _render(
        approval_panel(ApprovalRequest("fetch_url", {"url": "http://x", "timeout": 30}))
    )
    assert "http://x" in rendered and "timeout" in rendered and "30" in rendered


def test_a_denial_carries_its_reason_into_the_transcript():
    assert "use ripgrep" in _render(denied_line("declined: use ripgrep instead"))


def test_an_empty_answer_still_renders_something():
    assert _render(answer_markdown("")).strip()


@pytest.mark.parametrize(
    ("count", "expected"), [(5, "5"), (1500, "1.5k"), (2_500_000, "2.5M")]
)
def test_token_counts_are_abbreviated(count, expected):
    assert format_tokens(count) == expected


# -- the approval gate --------------------------------------------------------


def test_approving_once_does_not_grant_a_standing_allowance(monkeypatch):
    console = _console()
    gate = TerminalApprovalGate(console)
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "y")
    assert gate.request(ApprovalRequest("run_command", {"command": "ls"})).approved
    assert gate.always_allowed == ()


def test_a_stopping_run_denies_without_prompting(monkeypatch):
    """DR-030: ctrl-c at an approval prompt must not look like it did nothing.

    The run is blocked on the prompt and cannot reach a point where it would
    notice the stop, so the gate answers for the user.
    """
    stopping = False
    gate = TerminalApprovalGate(_console(), stop_requested=lambda: stopping)
    monkeypatch.setattr(
        "tui.approval.Prompt.ask",
        lambda *a, **k: pytest.fail("a stopping run must not be asked"),
    )
    # Even a standing allowance does not run the call.
    # Reaches into the standing-allow set directly: that is the state under test.
    gate._always_allow["run_command:ls"] = Allowance("run_command", "ls")
    stopping = True

    decision = gate.request(ApprovalRequest("run_command", {"command": "ls"}))

    assert not decision.approved
    assert "stopped this run" in decision.reason


def test_denying_returns_a_denial(monkeypatch):
    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "n")
    assert not gate.request(ApprovalRequest("run_command", {"command": "ls"})).approved


def test_a_bare_enter_refuses(monkeypatch):
    """Enter alone is no answer (GHSA-v5qj-6p4g-8jr9): pressed by habit or typed ahead, it
    must not run the call shown. `y` still runs it once."""
    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "")
    decision = gate.request(ApprovalRequest("run_command", {"command": "ls"}))
    assert not decision.approved and gate.always_allowed == ()
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "y")
    assert gate.request(ApprovalRequest("run_command", {"command": "ls"})).approved


@pytest.mark.parametrize(
    ("reply", "approved"),
    [("yes", True), ("no", False), ("always", True), ("skip", False), ("Y", True)],
)
def test_whole_words_answer_the_prompt_too(monkeypatch, reply, approved):
    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: reply)
    assert gate.request(ApprovalRequest("run_command", {"command": "ls"})).approved is approved


def test_free_text_declines_and_reaches_the_model_as_the_reason(monkeypatch):
    """A refusal that carries guidance redirects the run instead of stopping it."""
    from logic.common.approval import denial_result

    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr(
        "tui.approval.Prompt.ask", lambda *a, **k: "use ripgrep instead"
    )
    request = ApprovalRequest("run_command", {"command": "grep -r x ."})
    decision = gate.request(request)
    assert not decision.approved
    assert "use ripgrep instead" in decision.reason
    assert "use ripgrep instead" in denial_result(request, decision)


def test_free_text_never_grants_a_standing_allowance(monkeypatch):
    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "always be careful")
    assert not gate.request(ApprovalRequest("run_command", {"command": "ls"})).approved
    assert gate.always_allowed == ()


def test_always_allow_covers_calls_like_this_one_only(monkeypatch):
    """DR-048 (amended): "a" on `pytest -q` allows exactly `pytest -q`, not other pytest calls
    and not every shell command."""
    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "a")
    gate.request(ApprovalRequest("run_command", {"command": "pytest -q"}))
    assert gate.always_allowed == ("exactly pytest -q",)

    # The same command is not prompted for again.
    monkeypatch.setattr(
        "tui.approval.Prompt.ask", lambda *a, **k: pytest.fail("should not prompt")
    )
    assert gate.request(ApprovalRequest("run_command", {"command": "pytest  -q"})).approved

    # Any other command, and a different approval-required tool, still ask.
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "n")
    assert not gate.request(ApprovalRequest("run_command", {"command": "pytest tests/x.py"})).approved
    assert not gate.request(ApprovalRequest("run_command", {"command": "ls"})).approved
    assert not gate.request(ApprovalRequest("run_command", {"command": "pytest -q; ls"})).approved
    assert not gate.request(ApprovalRequest("fetch_url", {"url": "http://x"})).approved


def test_always_allow_on_a_command_that_cannot_stand_runs_it_once(monkeypatch):
    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "a")
    assert gate.request(ApprovalRequest("run_command", {"command": "rm -rf build/*"})).approved
    assert gate.always_allowed == ()


def test_an_interrupted_prompt_denies(monkeypatch):
    gate = TerminalApprovalGate(_console())

    def interrupt(*args, **kwargs):
        raise KeyboardInterrupt

    monkeypatch.setattr("tui.approval.Prompt.ask", interrupt)
    decision = gate.request(ApprovalRequest("run_command", {"command": "ls"}))
    assert not decision.approved
    assert "interrupted" in decision.reason


def test_resetting_clears_standing_allowances(monkeypatch):
    gate = TerminalApprovalGate(_console())
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "a")
    gate.request(ApprovalRequest("run_command", {"command": "ls"}))
    gate.reset()
    assert gate.always_allowed == ()


# -- DR-057: workspace rules, and rules saved with the session ----------------------


def test_a_workspace_rule_answers_the_terminal_gate_without_asking(monkeypatch, tmp_path):
    from logic.saved_allowances import AllowanceFile

    rules = AllowanceFile.for_workspace(tmp_path)
    rules.add(Allowance("run_command", "pytest"))
    gate = TerminalApprovalGate(_console(), workspace_rules=rules)
    monkeypatch.setattr(
        "tui.approval.Prompt.ask", lambda *a, **k: pytest.fail("should not prompt")
    )

    decision = gate.request(ApprovalRequest("run_command", {"command": "pytest"}))

    assert decision.approved
    assert "every session in this workspace" in decision.reason
    assert gate.workspace_allowed == ("exactly pytest",)
    # It is not a rule of this session's, so it is not saved with it.
    assert gate.always_allowed == ()


def test_a_workspace_rule_added_elsewhere_applies_at_the_next_question(monkeypatch, tmp_path):
    """The dashboard and a terminal on one workspace read the same file."""
    from logic.saved_allowances import AllowanceFile

    gate = TerminalApprovalGate(_console(), workspace_rules=AllowanceFile.for_workspace(tmp_path))
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "n")
    assert not gate.request(ApprovalRequest("run_command", {"command": "pytest"})).approved

    AllowanceFile.for_workspace(tmp_path).add(Allowance("run_command", "pytest"))
    assert gate.request(ApprovalRequest("run_command", {"command": "pytest"})).approved


def test_a_workspace_rule_and_a_session_rule_do_not_add_up_to_a_chain(monkeypatch, tmp_path):
    """DR-048 (amended): a chain is one command. Rules for its parts, from wherever, do not
    cover it; each part on its own is covered by its own rule."""
    from logic.saved_allowances import AllowanceFile

    rules = AllowanceFile.for_workspace(tmp_path)
    rules.add(Allowance("run_command", "pip install -e ."))
    gate = TerminalApprovalGate(_console(), workspace_rules=rules)
    gate.adopt([Allowance("run_command", "pytest -q")])
    monkeypatch.setattr(
        "tui.approval.Prompt.ask", lambda *a, **k: pytest.fail("should not prompt")
    )
    assert gate.request(ApprovalRequest("run_command", {"command": "pip install -e ."})).approved
    assert gate.request(ApprovalRequest("run_command", {"command": "pytest -q"})).approved
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "n")
    assert not gate.request(
        ApprovalRequest("run_command", {"command": "pip install -e . && pytest -q"})
    ).approved


def test_the_gate_starts_from_saved_rules_and_saves_every_change(monkeypatch):
    kept: list[tuple[Allowance, ...]] = []
    gate = TerminalApprovalGate(_console())
    gate.adopt([Allowance("run_command", "pytest")], keep=kept.append)
    assert gate.always_allowed == ("exactly pytest",)

    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "a")
    gate.request(ApprovalRequest("run_command", {"command": "git status"}))
    assert [item.pattern for item in kept[-1]] == ["pytest", "git status"]

    gate.reset()
    assert kept[-1] == ()


def test_a_resumed_terminal_session_comes_back_with_its_rules(monkeypatch, session, tmp_path):
    from logic.config import AutoSEConfig
    from logic.persistence import SESSIONS_DIRECTORY, FileSessionStore
    from logic.session import SessionSetup
    from tui import app as tui_app

    store = FileSessionStore(tmp_path / SESSIONS_DIRECTORY)
    earlier = Session(
        inference=session.inference,
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        store=store,
    )
    earlier.run("hello")
    earlier.keep_allowances([Allowance("run_command", "pytest")])

    config = AutoSEConfig(inference=session.inference, workspace_root=tmp_path)
    monkeypatch.setattr(tui_app, "load_config", lambda path, **kwargs: config)
    monkeypatch.setattr(
        tui_app,
        "_resolve",
        lambda console, config: SessionSetup(config=config, inference=session.inference, model_info=_MODEL),
    )
    seen: dict = {}
    monkeypatch.setattr(tui_app.App, "run", lambda self, prompt: seen.setdefault("app", self) and 0)
    console = _console()

    tui_app.run(resume=earlier.session_id, console=console)

    gate = seen["app"].approval_gate
    assert gate.always_allowed == ("exactly pytest",)
    assert "still allowed: exactly pytest" in console.file.getvalue()
    # And a new "always allow" is saved with the resumed session.
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "a")
    gate.request(ApprovalRequest("run_command", {"command": "git status"}))
    assert ("run_command", "git status") in store.load(earlier.session_id).allowances


def test_tools_lists_workspace_rules(app, tmp_path):
    from logic.saved_allowances import AllowanceFile

    rules = AllowanceFile.for_workspace(tmp_path)
    rules.add(Allowance("fetch_url", "docs.python.org"))
    app.approval_gate = TerminalApprovalGate(app.console, workspace_rules=rules)
    dispatch(app, "/tools")
    output = app.console.file.getvalue()
    assert "every session in this workspace: pages on docs.python.org" in output


def test_tools_says_which_workspace_rules_will_ask_again(app, tmp_path):
    """A hand-edited rule today's rules refuse is dropped, and said so."""
    import json

    from logic.saved_allowances import AllowanceFile

    rules = AllowanceFile.for_workspace(tmp_path)
    rules.add(Allowance("fetch_url", "docs.python.org"))
    document = json.loads(rules.path.read_text(encoding="utf-8"))
    document["workspaces"][str(tmp_path.resolve())].append({"tool": "run_command", "pattern": "rm *"})
    rules.path.write_text(json.dumps(document), encoding="utf-8")
    app.approval_gate = TerminalApprovalGate(app.console, workspace_rules=rules)

    dispatch(app, "/tools")

    output = app.console.file.getvalue()
    assert "every session in this workspace: pages on docs.python.org" in output
    assert "will ask again: exactly rm *" in output


# -- commands ------------------------------------------------------------------


def test_slash_prefix_identifies_a_command():
    assert is_command("/help") and not is_command("what is this?")


def test_every_command_is_documented():
    assert "/help" in command_help() and "/model" in command_help()


def test_quit_ends_the_session(app):
    assert dispatch(app, "/quit") is False


def test_an_unknown_command_is_reported_not_fatal(app):
    assert dispatch(app, "/nope") is True
    assert "unknown command" in app.console.file.getvalue()


def test_model_without_an_argument_lists(app):
    dispatch(app, "/model")
    assert "gemma4:12b" in app.console.file.getvalue()


def test_model_switches_by_index_and_by_name(app):
    dispatch(app, "/model 2")
    assert app.session.inference.model == "tiny:1b"
    dispatch(app, "/model gemma4:12b")
    assert app.session.inference.model == "gemma4:12b"


def test_switching_to_a_tool_incapable_model_warns(app):
    dispatch(app, "/model tiny:1b")
    assert "no tool-calling support" in app.console.file.getvalue()


def test_an_unmatched_model_is_reported(app):
    dispatch(app, "/model nonexistent")
    assert "no model matching" in app.console.file.getvalue()


def test_switching_models_clears_standing_approvals(app, monkeypatch):
    monkeypatch.setattr("tui.approval.Prompt.ask", lambda *a, **k: "a")
    app.approval_gate.request(ApprovalRequest("run_command", {"command": "ls"}))
    dispatch(app, "/model 2")
    assert app.approval_gate.always_allowed == ()


def test_tier_goes_up_and_back_down_when_chosen(app):
    """DR-049: a tier the person picks is used as picked."""
    dispatch(app, f"/tier {CRAFT}")
    assert app.session.tier == CRAFT
    dispatch(app, f"/tier {SPARK}")
    assert app.session.tier == SPARK
    assert "tier is now spark" in app.console.file.getvalue()


def test_requesting_an_implemented_tier_confirms_the_change(app):
    dispatch(app, f"/tier {CRAFT}")
    assert app.session.tier == CRAFT
    assert "tier is now craft" in app.console.file.getvalue()


def test_a_retired_tier_name_is_rejected(app):
    dispatch(app, "/tier advanced")
    assert "is not a tier" in app.console.file.getvalue()


def test_tools_lists_which_calls_are_gated(app):
    dispatch(app, "/tools")
    output = app.console.file.getvalue()
    assert "run_command" in output and "asks first" in output


def test_clear_forgets_history(app):
    app.session.run("hello")
    dispatch(app, "/clear")
    assert app.session.history == ()


def test_status_prints_the_status_line(app):
    dispatch(app, "/status")
    assert "gemma4:12b" in app.console.file.getvalue()


# -- the activity indicator ------------------------------------------------------


def test_the_indicator_does_not_animate_when_output_is_not_a_terminal():
    """A spinner is meaningful in a terminal and noise in a CI log."""
    indicator = ActivityIndicator(_console())
    indicator.start("thinking")
    assert indicator._live is None
    indicator.stop()


def test_elapsed_time_spans_the_whole_turn_across_an_approval():
    indicator = ActivityIndicator(_console())
    indicator.start("thinking")
    started = indicator.elapsed
    indicator.emit(Event("approval_requested"))
    indicator.emit(Event("approval_resolved", data={"approved": True}))
    assert indicator.elapsed >= started


def test_a_completed_tool_is_reported_with_its_size():
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.emit(
        Event("tool_completed", data={"tool": "read_file", "result_chars": 1234})
    )
    assert "read_file" in console.file.getvalue()
    assert "1,234" in console.file.getvalue()


def test_a_dropped_history_exchange_is_said_in_the_terminal():
    """DR-004.c4 (#27): the warning line a failed history summary leaves."""
    console = _console()
    indicator = ActivityIndicator(console)
    message = (
        "Could not summarise older history (HTTP 500); dropped 1 exchange "
        "from this session's memory."
    )
    indicator.emit(Event("history_dropped", message, {"exchanges": 1, "error": "HTTP 500"}))
    # Held until the app has shown the answer.
    assert message not in " ".join(console.file.getvalue().split())
    indicator.flush_notes()
    assert message in " ".join(console.file.getvalue().split())


def test_a_dropped_exchange_shows_under_a_streamed_answer(tmp_path):
    """The event comes after the answer's last token; the warning waits for the answer's line to
    end, and sits right under it, with the run's totals after it as usual."""
    from logic.errors import InferenceError
    from logic.tuning import SessionTuning, Tuning
    from tui.app import App

    script = [answer("First."), answer("Second."), InferenceError("inference backend returned HTTP 500")]
    register_provider(
        Provider(
            name="test-tui-27",
            chat_model=lambda settings: ScriptedChatModel(script),
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    console = _console()
    activity = ActivityIndicator(console)
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-27"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
        events=activity,
        tuning=Tuning(session=SessionTuning(max_history_exchanges=1)),
    )
    app = App(session, console=console, approval_gate=TerminalApprovalGate(console),
              activity=activity)
    app._turn("one")
    app._turn("two")
    lines = [line.rstrip() for line in console.file.getvalue().splitlines()]
    answer_at = lines.index("Second.")
    # Right under the answer: no line left open, no blank line between.
    assert lines[answer_at + 1].lstrip().startswith("! Could not summarise older history")
    assert "dropped 1 exchange from" in " ".join(lines[answer_at + 1 : answer_at + 3])


def test_a_preserved_oversized_result_shows_its_recovery_path():
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.emit(
        Event(
            "tool_completed",
            data={
                "tool": "run_command",
                "result_chars": 99_000,
                "truncated": True,
                "artifact": ".autose/tool-output/run_command-abc.txt",
            },
        )
    )
    assert ".autose/tool-output/run_command-abc.txt" in console.file.getvalue()


def test_a_denied_call_is_shown():
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.emit(Event("approval_resolved", data={"approved": False}))
    assert "denied" in console.file.getvalue()


def test_a_window_matched_to_the_loaded_model_is_mentioned_once():
    """DR-059: the window changed without being asked, so the terminal says so."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.emit(
        Event(
            "context_window_changed",
            data={"previous": 32768, "tokens": 65536, "reason": "matched the loaded model"},
        )
    )
    indicator.emit(Event("context_window_changed", data={"previous": 1, "tokens": 8192}))
    output = console.file.getvalue()
    assert "context window 64k tokens — matched the loaded model" in output
    assert "8k" not in output


def test_unknown_events_are_ignored():
    ActivityIndicator(_console()).emit(Event("something_new", data={}))


def test_animation_follows_the_real_tty_not_the_colour_setting(monkeypatch):
    """FORCE_COLOR makes Rich claim a terminal; that must not start a spinner."""
    console = Console(file=io.StringIO(), width=100, force_terminal=True)
    assert console.is_terminal  # what FORCE_COLOR produces
    indicator = ActivityIndicator(console)
    indicator.start("thinking")
    assert indicator._live is None
    indicator.stop()


# -- keys pressed while the model works ---------------------------------------------


class _ScriptedKeys:
    """A ``KeyReader`` whose keypresses come from a string, not a terminal."""

    def __init__(self, script: str = "") -> None:
        self.script = script
        self.active = False

    @property
    def available(self) -> bool:
        return True

    def start(self) -> None:
        self.active = True

    def stop(self) -> None:
        self.active = False

    def read(self) -> str:
        if not self.active:
            return ""
        script, self.script = self.script, ""
        return script


def _pressing(script: str) -> ActivityIndicator:
    keys = _ScriptedKeys(script)
    indicator = ActivityIndicator(_console(), keys=keys)
    keys.start()
    indicator.start()
    indicator.emit(Event("agent_reasoning_delta", "reasoning about the parser"))
    return indicator


def test_ctrl_o_cycles_the_block_while_the_model_is_still_working():
    """The moment you want more of a thought is while it is still streaming."""
    indicator = _pressing(CTRL_O)
    indicator.pump_keys()
    assert indicator.show_thinking and indicator.expanded

    indicator._keys.script = CTRL_O
    indicator.pump_keys()
    assert not indicator.show_thinking  # hidden

    indicator._keys.script = CTRL_O
    indicator.pump_keys()
    assert indicator.show_thinking and not indicator.expanded  # back to collapsed


def test_a_hidden_block_still_says_how_to_bring_it_back():
    indicator = _pressing(CTRL_O + CTRL_O)
    indicator.pump_keys()
    assert not indicator.show_thinking
    assert "ctrl-o to show" in _render(indicator._thought_block(80))


def test_the_hint_offers_the_command_when_no_key_can_be_read():
    """Promising a shortcut a piped session cannot deliver would be a lie."""
    indicator = ActivityIndicator(_console())  # a real reader, over a StringIO
    indicator.start()
    indicator.emit(Event("agent_reasoning_delta", "thinking"))
    assert not indicator.keys_captured
    assert "/thinking to read it all" in _render(indicator._thought_block(80))


def test_typing_ahead_is_kept_and_shown_rather_than_swallowed():
    """Keys are read one at a time, so the terminal is not echoing them."""
    indicator = _pressing("fix the parser next")
    indicator.pump_keys()
    assert "fix the parser next" in _render(indicator._queued_input())
    assert indicator.take_typed() == "fix the parser next"
    assert indicator.take_typed() == ""


def test_type_ahead_survives_a_shortcut_and_a_backspace():
    indicator = _pressing(f"abc\x7f{CTRL_O}d")
    indicator.pump_keys()
    assert indicator.take_typed() == "abd"
    assert indicator.expanded


def test_a_blind_enter_does_not_submit_anything():
    """The user cannot see what they typed; it is confirmed at the prompt."""
    indicator = _pressing("run the tests\r")
    indicator.pump_keys()
    assert indicator.take_typed() == "run the tests"


def test_arrow_keys_are_not_carried_into_the_prompt():
    indicator = _pressing("a\x1b[Ab")
    indicator.pump_keys()
    assert indicator.take_typed() == "ab"


def test_escape_sequences_are_stripped_not_the_text_around_them():
    assert strip_escapes("a\x1b[2Db\x1bOPc") == "abc"


def test_a_key_reader_over_a_pipe_is_inert():
    reader = KeyReader(io.StringIO())
    assert not reader.available
    reader.start()
    assert not reader.active and reader.read() == ""
    reader.stop()


def test_the_indicator_releases_the_terminal_when_it_stops():
    """An approval prompt must never find the terminal in cbreak mode."""
    keys = _ScriptedKeys()
    indicator = ActivityIndicator(_console(), keys=keys)
    keys.start()
    indicator.emit(Event("approval_requested"))
    assert not keys.active


# -- reading a request --------------------------------------------------------------


def _app(session, replies):
    from tui.app import App

    console = _console()
    console.input = lambda *args, **kwargs: replies.pop(0)
    return App(
        session,
        console=console,
        approval_gate=TerminalApprovalGate(console),
        activity=ActivityIndicator(console),
    )


def test_a_trailing_backslash_continues_the_request(session):
    """A task worth describing is often worth more than one line."""
    app = _app(session, ["fix the parser: \\", "it drops the last token", ""])
    assert app._read() == "fix the parser:\nit drops the last token"


def test_a_single_line_request_is_unaffected(session):
    assert _app(session, ["  hello  "])._read() == "hello"


def test_interrupting_a_continued_request_discards_it(session):
    """Ctrl-c mid-request throws the draft away; it never submits a half line."""
    app = _app(session, [])
    replies = ["first line \\"]

    def scripted(*args, **kwargs):
        if replies:
            return replies.pop(0)
        raise KeyboardInterrupt

    app.console.input = scripted
    assert app._read() == ""
    assert "discarded" in app.console.file.getvalue()


def test_what_was_typed_during_a_turn_reaches_the_next_prompt(session):
    """Typing ahead is not punished: it arrives pre-filled, and editable."""
    app = _app(session, [""])
    app.activity._typed = "and then run the tests"
    prefills = []
    app._input = lambda prompt, prefill="": (prefills.append(prefill) or "")
    app._end_activity()
    app._read()
    assert prefills == ["and then run the tests"]
    # And only once: the next prompt starts clean.
    app._read()
    assert prefills == ["and then run the tests", ""]


def test_end_of_input_ends_the_session(session):
    def eof(*args, **kwargs):
        raise EOFError

    app = _app(session, [])
    app.console.input = eof
    assert app._read() is None


# -- the thinking block ------------------------------------------------------------


def test_the_thinking_block_keeps_the_tail_within_its_line_budget():
    """The point of a block is that a whole sentence stays readable."""
    thought = " ".join(f"word{n}" for n in range(400))
    rendered = _render(thinking_block(thought, width=60, max_lines=3))
    body = [line for line in rendered.splitlines() if "│" in line]
    assert len(body) == 3
    assert "word399" in rendered  # the newest text, not the oldest
    assert "word0 " not in rendered


def test_an_expanded_block_shows_more_lines():
    thought = " ".join(f"word{n}" for n in range(400))
    collapsed = _render(thinking_block(thought, width=60, max_lines=3))
    expanded = _render(thinking_block(thought, width=60, max_lines=12, expanded=True))
    assert len(expanded.splitlines()) > len(collapsed.splitlines())


def test_the_block_says_what_can_be_done_about_it():
    thought = "some reasoning"
    assert "ctrl-o to expand" in _render(
        thinking_block(thought, width=60, max_lines=3, hint="ctrl-o to expand")
    )
    assert "ctrl-o to show" in _render(thinking_hidden_line("ctrl-o to show"))


def test_the_summary_line_says_how_to_read_the_whole_thought():
    assert "/thinking" in _render(thinking_summary(1234, 12.0))


def test_the_transcript_reports_when_there_was_no_reasoning():
    assert "nothing was reasoned" in _render(reasoning_transcript(()))


def test_streamed_reasoning_is_kept_whole_and_summarised_in_one_line():
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    for part in ("Checking the config ", "loader, then the TUI override."):
        indicator.emit(Event("agent_reasoning_delta", part))
    indicator.finish_turn()

    assert indicator.thoughts == (
        ("thinking", "Checking the config loader, then the TUI override."),
    )
    output = console.file.getvalue()
    assert "thought for" in output and "/thinking" in output
    # The thought itself is not spilled into the transcript, only the summary.
    assert "Checking the config" not in output


def test_the_thought_block_is_suppressed_when_thinking_is_turned_off():
    indicator = ActivityIndicator(_console())
    indicator.start()
    indicator.emit(Event("agent_reasoning_delta", "some reasoning"))
    assert indicator._thought_block(80) is not None
    indicator.show_thinking = False
    assert indicator._thought_block(80) is None


def test_a_new_turn_forgets_the_previous_turn_s_thoughts():
    indicator = ActivityIndicator(_console())
    indicator.start()
    indicator.emit(Event("agent_reasoning", "first"))
    indicator.finish_turn()
    indicator.start()
    assert indicator.thoughts == ()


def test_tool_arguments_stay_on_the_status_line_not_in_the_thought():
    """A path being read is not reasoning, and must not pollute /thinking."""
    indicator = ActivityIndicator(_console())
    indicator.start()
    indicator.emit(Event("tool_called", data={"tool": "read_file", "arguments": {"path": "a.py"}}))
    assert indicator.thoughts == ()
    assert "a.py" in indicator._frame().plain


def test_thinking_prints_the_last_turn_in_full(app):
    app.activity.start()
    app.activity.emit(Event("agent_reasoning", "the whole chain of thought"))
    dispatch(app, "/thinking")
    assert "the whole chain of thought" in app.console.file.getvalue()


def test_thinking_can_be_turned_off_and_expanded(app):
    dispatch(app, "/thinking off")
    assert app.activity.show_thinking is False
    dispatch(app, "/thinking expand")
    assert app.activity.show_thinking is True and app.activity.expanded is True
    dispatch(app, "/thinking collapse")
    assert app.activity.expanded is False
    dispatch(app, "/thinking sideways")
    assert "is not an option" in app.console.file.getvalue()


def test_a_denied_call_shows_the_reason_it_was_given():
    console = _console()
    ActivityIndicator(console).emit(
        Event("approval_resolved", data={"approved": False, "reason": "use ripgrep"})
    )
    assert "use ripgrep" in console.file.getvalue()


def test_a_mistyped_command_is_offered_the_one_that_was_meant(app):
    dispatch(app, "/thinkng")
    assert "did you mean /thinking?" in app.console.file.getvalue()


# -- multi-stage rendering ---------------------------------------------------------


def test_the_verdict_panel_shows_an_overridden_pass_plainly():
    """DR-005's whole point is visible when the runner overrides a claimed pass."""
    from tui.render import verdict_panel

    rendered = _render(
        verdict_panel(
            {"passed": False, "overridden": True, "unmet": ["R2"], "feedback": "R2 has no test"}
        )
    )
    assert "claimed pass overridden" in rendered
    assert "R2" in rendered


def test_the_verdict_panel_shows_a_plain_rejection_differently():
    from tui.render import verdict_panel

    rendered = _render(
        verdict_panel({"passed": False, "overridden": False, "target": "execute", "feedback": "x"})
    )
    assert "sent back" in rendered and "execute" in rendered


def test_a_passing_verdict_reads_as_a_pass():
    from tui.render import verdict_panel

    assert "passed" in _render(verdict_panel({"passed": True, "requirements": "2 verified"}))


def test_the_requirements_table_colours_each_status():
    from tui.render import requirements_table

    rendered = _render(
        requirements_table(
            [
                {"id": "R1", "description": "a", "status": "Verified", "evidence": "x.py"},
                {"id": "R2", "description": "b", "status": "Blocked", "evidence": ""},
            ]
        )
    )
    assert "R1" in rendered and "Verified" in rendered and "Blocked" in rendered


def test_an_exhausted_bound_is_never_rendered_as_a_success():
    """DR-009: exhaustion gets its own panel, not an answer."""
    from tui.render import outcome_panel

    rendered = _render(outcome_panel("attempts_exhausted", "Validation sent it back 3 times."))
    assert "Out of attempts" in rendered
    assert "sent it back 3 times" in rendered

    rendered = _render(outcome_panel("time_budget_exhausted", "The budget ran out."))
    assert "Out of time" in rendered

    # DR-030: a run the user ended reads as their choice, not as a fault, and
    # says something even when it stopped before writing anything.
    rendered = _render(outcome_panel("cancelled", "Stopped at your request."))
    assert "Stopped by you" in rendered
    assert "Stopped at your request" in rendered

    rendered = _render(outcome_panel("cancelled", ""))
    assert "Stopped by you" in rendered
    assert "Stopped before" in rendered

    # An answer already streamed to the screen is pointed at, not printed twice.
    rendered = _render(
        outcome_panel("cancelled", "half an answer", already_shown=True)
    )
    assert "half an answer" not in rendered
    assert "as far as it got" in rendered


def test_a_stop_after_text_streamed_points_at_it_even_with_no_answer_kept():
    """#150, DR-030.c12: the round a ctrl-c cut short is not kept, so the answer is empty, but
    its text is on screen; the panel points at it instead of saying nothing was shown."""
    from tui.render import outcome_panel

    rendered = " ".join(_render(outcome_panel("cancelled", "", already_shown=True)).split())
    assert "Stopped at your request — what is above is as far as it got." in rendered
    assert "anything to show" not in rendered
    # The same after a discarded reply (#110): no "As far as it got:" with nothing under it.
    rendered = " ".join(
        _render(outcome_panel("cancelled", "", already_shown=True, after_discarded=True)).split()
    )
    assert "the replies marked as discarded above are not part of the answer" in rendered
    assert "As far as it got" not in rendered


@pytest.mark.parametrize(
    ("data", "tail"),
    [
        ({"stage": "spark", "rounds": 2, "kept": True}, "— keeping what it had"),
        # #150: the only round was cut short, so there is nothing to keep.
        ({"stage": "spark", "rounds": 1, "kept": False}, "— no finished reply to keep"),
        # An event from before `kept` (a stored trace): worded as it was.
        ({"stage": "spark", "rounds": 1}, "— keeping what it had"),
    ],
)
def test_the_stopped_line_says_what_was_kept(data, tail):
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.emit(Event("agent_cancelled", "ctrl-c", data))
    line = console.file.getvalue().strip()
    assert line.startswith(f"! spark stopped after {data['rounds']} round(s)")
    assert line.endswith(tail)


def test_the_dashboard_words_a_stop_with_nothing_kept_the_same_way():
    """#150 on the dashboard: the receipt's fallback does not say nothing was shown (the live
    card showed the streamed text), and both feeds word `kept: false` as the terminal does."""
    from pathlib import Path

    static = Path(__file__).resolve().parents[1] / "src" / "gui" / "static"
    app = (static / "app.js").read_text(encoding="utf-8")
    steps = (static / "steps.js").read_text(encoding="utf-8")
    assert "Stopped before there was anything to show." not in app
    # Both feeds word the line through one helper in app.js (#4 added the budget's wording).
    assert "no finished reply to keep" in app and "keeping what it had" in app
    for script in (app, steps):
        assert "cancelledLine(" in script.split('case "agent_cancelled"', 1)[1].split("case ", 1)[0]


def _cancelled_lines(data: dict) -> dict:
    """The dashboard's `agent_cancelled` line, live (app.js) and from a stored note (steps.js),
    run in node with the page's own `cancelledLine`."""
    import json
    import shutil
    import subprocess
    from pathlib import Path

    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    static = Path(__file__).resolve().parents[1] / "src" / "gui" / "static"
    app = (static / "app.js").read_text(encoding="utf-8")
    steps = (static / "steps.js").read_text(encoding="utf-8")
    script = r"""
const fs = require("node:fs");
const [app, steps, data] = JSON.parse(fs.readFileSync(0, "utf8"));
const escapeHtml = (v) => String(v);
const humanize = (v) => String(v || "");
const cut = (src, head) => { const i = src.indexOf(head); return src.slice(i, src.indexOf("\n}\n", i) + 2); };
const cancelledLine = new Function(`${cut(app, "function cancelledLine(")}; return cancelledLine;`)();
const start = app.indexOf('case "agent_cancelled":');
const live = app.slice(start, app.indexOf("case ", start + 10));
let pushed = null;
new Function("pushActivity", "escapeHtml", "cancelledLine", "run", "frame", "data", `switch (frame.type) { ${live} }`)(
  (run, line) => { pushed = line; }, escapeHtml, cancelledLine, {}, { type: "agent_cancelled" }, data);
const savedNoteLine = new Function("escapeHtml", "humanize", "cancelledLine", "malformedLine",
  `${cut(steps, "function savedNoteLine(note)")}; return savedNoteLine;`)(escapeHtml, humanize, cancelledLine, () => "");
const note = Object.assign({ kind: "agent_cancelled", agent: data.stage }, data);
process.stdout.write(JSON.stringify({ live: pushed.html, saved: savedNoteLine(note).html }));
"""
    result = subprocess.run([node, "-e", script], input=json.dumps([app, steps, data]),
                            capture_output=True, text=True, encoding="utf-8", timeout=30, check=False)
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def test_the_dashboard_words_a_stop_the_time_budget_made_from_its_reason():
    """#4 (DR-009 as amended): a stage the budget stopped says so, live and after a reload; a
    person's stop is worded as before."""
    budget = _cancelled_lines({"stage": "execute", "rounds": 3, "kept": False,
                               "cause": "time_budget", "reason": "the time budget ran out"})
    for line in budget.values():
        assert line == "execute stopped after 3 round(s): the time budget ran out"
    person = _cancelled_lines({"stage": "execute", "rounds": 3, "kept": True, "cause": "",
                               "reason": "you stopped this run from the dashboard"})
    for line in person.values():
        assert line == "execute stopped after 3 round(s) — keeping what it had"


def test_the_terminal_words_a_stop_the_time_budget_made_from_its_reason():
    """#4: the terminal's line for `agent_cancelled` with the budget's cause."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.emit(Event("agent_cancelled", "the time budget ran out",
                         {"stage": "execute", "rounds": 3, "kept": False, "cause": "time_budget",
                          "reason": "the time budget ran out"}))
    indicator.emit(Event("agent_cancelled", "execute stopped at your request",
                         {"stage": "execute", "rounds": 2, "kept": True, "cause": "", "reason": ""}))
    shown = console.file.getvalue()
    assert "execute stopped after 3 round(s): the time budget ran out" in shown
    assert "execute stopped after 2 round(s) — keeping what it had" in shown


def test_the_classification_line_shows_a_ratchet_that_overrode_it():
    from tui.render import classification_line

    rendered = _render(classification_line("spark", "model", "craft"))
    assert "spark" in rendered and "craft" in rendered and "ratchets up" in rendered


def test_a_low_confidence_classification_is_flagged():
    from tui.render import classification_line

    assert "text_scan" in _render(classification_line("craft", "text_scan"))


def test_stage_headers_show_position_and_retry_attempt():
    from tui.render import stage_header

    assert "2/3" in _render(stage_header("execute", "Execute", 1, total_stages=3, position=2))
    assert "attempt 2" in _render(stage_header("execute", "Execute", 2))


def test_the_activity_sink_renders_a_whole_staged_run():
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    for event in (
        Event("workflow_started", "", {"tier": "craft", "stages": ["plan", "execute", "validate"]}),
        Event("stage_started", "Building the plan", {"stage": "plan", "title": "Plan", "iteration": 1}),
        Event(
            "stage_finished",
            "Plan",
            {"stage": "plan", "requirements": [{"id": "R1", "description": "a", "status": "Not Started", "evidence": ""}]},
        ),
        Event("stage_retry", "bad ledger", {"stage": "execute", "reason": "bad ledger"}),
        Event("validation_verdict", "", {"passed": True, "requirements": "1 verified"}),
        Event("loopback", "", {"target": "execute", "iteration": 1, "cap": 3}),
    ):
        indicator.emit(event)
    indicator.stop()

    output = console.file.getvalue()
    assert indicator.staged
    assert "plan → execute → validate" in output
    assert "Plan" in output and "R1" in output
    assert "bad ledger" in output
    assert "↻ back to execute" in output


def test_a_rejection_that_ends_the_run_at_the_cap_is_not_shown_as_sent_back():
    """#191: at the cap nothing is sent back, so no "sent back" panel; one within the cap
    still has it."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.emit(Event("validation_verdict", "", {
        "passed": False, "overridden": False, "target": "execute", "unmet": ["R1"],
        "feedback": "the docstring is empty", "ends_run": True}))
    indicator.stop()
    assert "sent back" not in console.file.getvalue()

    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.emit(Event("validation_verdict", "", {
        "passed": False, "overridden": False, "target": "execute", "unmet": ["R1"],
        "feedback": "the docstring is empty", "ends_run": False}))
    indicator.stop()
    assert "sent back" in console.file.getvalue()


def test_a_nudge_is_shown_rather_than_a_silent_hang():
    """DR-019: the model going quiet must be visible, not indistinguishable
    from a hang."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.emit(
        Event(
            "agent_nudged",
            "asked for the final answer",
            {"stage": "execute", "attempt": 1, "gathered_evidence": True},
        )
    )
    indicator.stop()

    output = console.file.getvalue()
    assert "asked for the final answer" in output
    assert "attempt 1" in output


@pytest.mark.parametrize(
    ("message", "data", "line"),
    [
        # #79: the answer asked for after a stall has no attempt, and the model did not go quiet.
        ("asked for the final answer with tools disabled",
         {"stage": "spark", "cause": "stalled"},
         "! stalled — asked for the final answer with tools disabled"),
        # After context thrashing the notice above says why; it was not a stall.
        ("asked for the final answer with tools disabled",
         {"stage": "spark", "cause": "context_thrashing"},
         "! asked for the final answer with tools disabled"),
        # The model answered, but changed nothing: it did not go quiet either.
        ("asked to make the changes; none were made",
         {"stage": "execute", "attempt": 2, "cause": "no_changes"},
         "! asked to make the changes; none were made (attempt 2)"),
        ("asked to continue",
         {"stage": "execute", "attempt": 1, "gathered_evidence": False, "cause": "quiet"},
         "! model went quiet — asked to continue (attempt 1)"),
    ],
)
def test_a_nudge_line_names_its_cause_and_an_attempt_only_when_there_is_one(message, data, line):
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.emit(Event("agent_nudged", message, data))
    assert console.file.getvalue().strip() == line


def test_a_loopback_with_unlimited_iterations_says_unlimited():
    """#86, DR-030.c3: no user-facing string prints a cap of `None` or `-1`."""
    assert "(attempt 1 of unlimited)" in _render(
        loopback_notice({"target": "execute", "iteration": 1, "cap": None})
    )
    assert "(attempt 2 of 3)" in _render(
        loopback_notice({"target": "execute", "iteration": 2, "cap": 3})
    )


def test_the_status_after_a_tool_in_a_stage_names_the_stage():
    """#117: inside a stage, the status line goes back to the stage's label after a tool, and
    to "thinking" once the stage is over."""
    indicator = ActivityIndicator(_console())
    indicator.start("thinking")
    indicator.emit(Event("workflow_started", "", {"tier": "craft", "stages": ["plan", "execute"]}))
    indicator.emit(Event("stage_started", "Implementing", {"stage": "execute", "title": "Execute"}))
    indicator.emit(Event("tool_called", "", {"tool": "write_file", "arguments": {"path": "a.py"}}))
    assert indicator._frame().plain.split()[0] == "write_file"
    indicator.emit(Event("tool_completed", "", {"tool": "write_file", "result_chars": 3}))
    assert indicator._frame().plain.startswith(" Implementing")
    indicator.emit(Event("stage_finished", "", {"stage": "execute"}))
    assert indicator._frame().plain.startswith(" thinking")


def test_a_tool_line_after_an_approval_that_printed_nothing_starts_its_own_row():
    """#116 under --yes (or a standing allowance): the gate prints nothing, so the indicator
    ends the streamed text's row itself when the approval is requested."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.streamed("Now I'll write it.")
    console.print("Now I'll write it.", end="")
    indicator.emit(Event("approval_requested", "", {"tool": "write_file"}))
    indicator.emit(Event("approval_resolved", "", {"tool": "write_file", "approved": True}))
    indicator.emit(Event("tool_completed", "", {"tool": "write_file", "result_chars": 3}))
    indicator.stop()
    rows = console.file.getvalue().splitlines()
    assert rows[0] == "Now I'll write it."
    assert rows[1].lstrip().startswith("⚒ write_file")


def test_a_stage_s_text_after_its_reasoning_is_kept_under_the_stage():
    """#117, DR-016.c8: reasoning and the stage's own text in one round are two segments."""
    indicator = ActivityIndicator(_console())
    indicator.start()
    indicator.emit(Event("workflow_started", "", {"tier": "craft", "stages": ["plan", "execute"]}))
    indicator.emit(Event("stage_started", "Implementing", {"stage": "execute", "title": "Execute"}))
    indicator.emit(Event("agent_reasoning_delta", "let me think"))
    indicator.emit(Event("stage_output_delta", "Wrote retry.py.", {"stage": "execute"}))
    indicator.emit(Event("stage_finished", "", {"stage": "execute"}))
    assert indicator.thoughts == (
        ("thinking", "let me think"), ("Implementing — draft", "Wrote retry.py.")
    )


def test_the_app_ends_an_open_row_once():
    """#116: `end_row` prints the app's newline after the answer as before and clears the flag,
    so a line printed above next adds no blank row; `close_row` ends only an open row."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.streamed("Done.")
    console.print("Done.", end="")
    indicator.close_row()
    indicator.close_row()
    indicator.note("a note")
    indicator.streamed("Again.\n")
    console.print("Again.\n", end="")
    indicator.end_row()
    indicator.note("another")
    assert console.file.getvalue().splitlines() == ["Done.", "  a note", "Again.", "", "  another"]


def test_a_tool_line_after_streamed_text_starts_a_row_of_its_own(tmp_path):
    """#116, in the real turn: a spark round streams text with no newline and calls a tool. The
    tool line goes on the next row, and the answer after it ends as before, with no blank row
    added and none taken away."""
    from tui.app import App

    (tmp_path / "VERSION").write_text("release-7.3\n", encoding="utf-8")
    script = [
        calls(tool_call("read_file", path="VERSION"), content="Let me look at VERSION first."),
        answer("It is release-7.3."),
    ]
    register_provider(
        Provider(
            name="test-tui-116",
            chat_model=lambda settings: ScriptedChatModel(script),
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    console = _console()
    activity = ActivityIndicator(console)
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-116"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
        events=activity,
    )
    app = App(session, console=console, approval_gate=TerminalApprovalGate(console),
              activity=activity)
    app._turn("which release is this?")
    lines = [line.rstrip() for line in console.file.getvalue().splitlines()]
    text_at = lines.index("Let me look at VERSION first.")
    assert lines[text_at + 1].lstrip().startswith("⚒ read_file")
    assert lines[text_at + 2] == "It is release-7.3."
    assert lines[text_at + 3] == ""


def test_yes_and_workspace_preserve_tuning_and_prompt_overrides(monkeypatch):
    """--yes / --workspace must not silently reset DR-021's tuning and prompt
    overrides back to their defaults."""
    from pathlib import Path

    from logic.config import AutoSEConfig
    from logic.tuning import ShellTuning, Tuning
    from tui import app as tui_app

    base_config = AutoSEConfig(
        tuning=Tuning(shell=ShellTuning(command_timeout_seconds=999.0)),
        prompt_overrides={"classifier_system": "custom"},
    )
    monkeypatch.setattr(tui_app, "load_config", lambda path, **kwargs: base_config)

    captured: dict = {}

    def fake_resolve(console, config):
        captured["config"] = config
        return None

    monkeypatch.setattr(tui_app, "_resolve", fake_resolve)

    tui_app.run(auto_approve=True, workspace="/tmp/other-repo", console=_console())

    config = captured["config"]
    assert config.tuning.shell.command_timeout_seconds == 999.0
    assert config.prompt_overrides == {"classifier_system": "custom"}
    assert config.workspace_root == Path("/tmp/other-repo")
    assert config.auto_approve is True


def test_the_tier_is_printed_as_soon_as_it_is_known():
    """Before the first stage runs, not after it has gone by."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.emit(
        Event(
            "classification_finished",
            "craft",
            {"tier": "craft", "effective_tier": "craft", "ratcheted": False, "source": "model"},
        )
    )
    assert "craft" in console.file.getvalue()


def test_a_ratcheted_tier_is_shown_as_a_transition():
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.emit(
        Event(
            "classification_finished",
            "craft",
            {"tier": "spark", "effective_tier": "craft", "ratcheted": True, "source": "model"},
        )
    )
    output = console.file.getvalue()
    assert "spark" in output and "craft" in output and "ratchets up" in output


# -- /config: DR-021's configurability has to be reachable -------------------


def test_config_writes_a_template_that_loads_back(app, tmp_path):
    """A config nobody can create configures nothing."""
    from logic.config import load_config

    assert dispatch(app, "/config") is True

    written = tmp_path / ".autose" / "config.yaml"
    assert written.is_file()
    # Round-trips: the shipped defaults are valid input, not just documentation.
    assert load_config(workspace_root=tmp_path).inference.provider


def test_config_refuses_to_overwrite_an_existing_file(app, tmp_path):
    """Someone's edited settings are not a thing to silently replace."""
    dispatch(app, "/config")
    written = tmp_path / ".autose" / "config.yaml"
    written.write_text("inference:\n  model: mine\n", encoding="utf-8")

    dispatch(app, "/config")

    assert written.read_text(encoding="utf-8") == "inference:\n  model: mine\n"


def test_config_is_listed_in_help():
    assert "/config" in command_help()


# -- the --web hand-off (DR-013, DR-029) ---------------------------------------


def test_web_is_offered_by_the_terminal_cli():
    """The dashboard is reachable from the command people already type."""
    args = parse_args(["--web", "--no-browser", "--port", "0"])

    assert args.web is True
    assert args.open_browser is False
    assert args.port == 0


def test_web_hands_off_to_the_dashboard_with_the_shared_flags_forwarded(monkeypatch):
    """One parser's answers, forwarded — not a second copy of the defaults."""
    received: dict = {}

    def fake_main(argv):
        received["argv"] = argv
        return 0

    # Patched on the module objects, not by dotted string: monkeypatch resolves
    # a string target through `importlib` itself, which this test is replacing.
    monkeypatch.setattr(importlib.util, "find_spec", lambda name: object())
    monkeypatch.setattr(
        importlib, "import_module", lambda name: SimpleNamespace(main=fake_main)
    )

    code = main(
        ["--web", "--yes", "--tier", CRAFT, "--port", "0", "--no-browser", "--resume", "abc"]
    )

    assert code == 0
    assert received["argv"] == [
        "--tier",
        CRAFT,
        "--yes",
        "--resume",
        "abc",
        "--port",
        "0",
        "--no-browser",
    ]


def test_web_explains_itself_when_the_build_has_no_dashboard(monkeypatch, capsys):
    """A build without src/gui must say so for --web, not crash (DR-029)."""
    monkeypatch.setattr(importlib.util, "find_spec", lambda name: None)

    code = main(["--web"])

    assert code == 2
    assert "no web dashboard" in capsys.readouterr().err


def test_web_refuses_to_swallow_a_prompt_typed_on_the_command_line(capsys):
    """A request the user typed is never silently dropped on the floor."""
    code = main(["--web", "fix the parser"])

    assert code == 2
    error = capsys.readouterr().err
    assert "in the browser" in error and 'autose "fix the parser"' in error



# -- DR-030: ctrl-c stops the run, twice aborts it -----------------------------


def test_the_first_interrupt_asks_the_run_to_stop_and_the_second_aborts():
    """The gesture that replaces the caps DR-030 removed."""
    import signal

    from tui.interrupt import stop_on_interrupt

    asked: list[bool] = []
    announced: list[bool] = []
    before = signal.getsignal(signal.SIGINT)

    def request_stop() -> bool:
        asked.append(True)
        return len(asked) == 1

    with (
        pytest.raises(KeyboardInterrupt),
        stop_on_interrupt(request_stop, announce=announced.append),
    ):
        signal.raise_signal(signal.SIGINT)  # first: a polite stop
        assert asked == [True]
        assert announced == [True]
        signal.raise_signal(signal.SIGINT)  # second: abort

    # The handler is always handed back, or the next turn would inherit it.
    assert signal.getsignal(signal.SIGINT) is before


def test_a_ctrl_c_just_before_the_turn_starts_is_that_turns_stop(tmp_path):
    """#96: the terminal clears the stop before it installs its ctrl-c handler, not after.

    A ctrl-c is raised the moment the turn is asked for (inside `Session.stream`, before
    anything of the turn has run), with the handler installed. The handler says it is stopping;
    the turn then stops instead of the stop being wiped by the turn's own clear."""
    import signal

    from tui.app import App

    register_provider(
        Provider(
            name="test-tui-96",
            chat_model=lambda settings: ScriptedChatModel([answer("Done.")] * 3),
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    console = _console()
    activity = ActivityIndicator(console)
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-96"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
        events=activity,
    )
    app = App(session, console=console, approval_gate=TerminalApprovalGate(console),
              activity=activity)
    stream = session.stream

    def pressed_first(*args, **kwargs):
        signal.raise_signal(signal.SIGINT)  # a ctrl-c lands as the turn is asked for
        return stream(*args, **kwargs)

    session.stream = pressed_first
    before = signal.getsignal(signal.SIGINT)
    app._turn("say done")
    assert signal.getsignal(signal.SIGINT) is before
    shown = " ".join(console.file.getvalue().split())
    assert "stopping after the current step" in shown
    assert session.history[-1].stop_reason == "cancelled", shown


def test_a_stray_stop_does_not_cancel_the_next_terminal_turn(tmp_path):
    """DR-030.c8: a stop left set while no turn runs (a ctrl-c as the last turn ended) is cleared
    when the next turn starts; the terminal clears it before installing its handler (#96)."""
    from tui.app import App

    register_provider(
        Provider(
            name="test-tui-96-stray",
            chat_model=lambda settings: ScriptedChatModel([answer("Done.")] * 2),
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    console = _console()
    activity = ActivityIndicator(console)
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-96-stray"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
        events=activity,
    )
    app = App(session, console=console, approval_gate=TerminalApprovalGate(console),
              activity=activity)
    session.request_stop("a ctrl-c as the last turn ended")
    app._turn("say done")
    assert session.history[-1].stop_reason != "cancelled"


def test_a_stream_resent_after_a_drop_marks_the_text_above_as_cut_off(tmp_path):
    """#22, DR-014 (amended): a spark reply streams "Let me look at" with no newline, the stream
    drops and the round is sent again. The terminal ends the cut-off row, says on a line of its
    own that the text above was cut off and the answer below replaces it, and the re-sent
    answer follows; the turn's answer is the re-sent one."""
    from logic.inference.types import StreamChunk
    from tui.app import App

    class _Dropped(ScriptedChatModel):
        def stream(self, messages, **kwargs):
            self.requests.append({"messages": messages})
            yield StreamChunk(content="Let me look at")
            yield StreamChunk(resent=True)
            yield StreamChunk(content="VERSION says release-7.3.")
            yield StreamChunk(result=answer("VERSION says release-7.3."))

    register_provider(
        Provider(
            name="test-tui-22",
            chat_model=lambda settings: _Dropped([]),
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    console = _console()
    activity = ActivityIndicator(console)
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-22"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
        events=activity,
    )
    app = App(session, console=console, approval_gate=TerminalApprovalGate(console),
              activity=activity)
    app._turn("which release is this?")
    lines = [line.rstrip() for line in console.file.getvalue().splitlines()]
    cut = lines.index("Let me look at")
    assert lines[cut + 1].lstrip().startswith("! the connection dropped part-way")
    assert "the answer below replaces it" in lines[cut + 1]
    assert lines[cut + 2] == "VERSION says release-7.3."
    assert session.history[-1].answer == "VERSION says release-7.3."


def test_text_cut_off_by_a_resent_stream_is_not_called_the_answer():
    """#22: like a discarded reply (#110), text the re-send cut off is not the answer: until more
    answer text streams, the stop panel and the end of the turn must not point at it as such."""
    indicator = ActivityIndicator(_console())
    indicator.start()
    indicator.streamed("Let me look at")
    indicator.emit(Event("stream_resent", "the connection dropped part-way; the text above was "
                         "cut off, and the answer below replaces it", {"stage": "spark"}))
    assert indicator.ends_on_discarded
    indicator.streamed("VERSION says release-7.3.")
    assert not indicator.ends_on_discarded


def test_a_stop_where_signals_are_unavailable_is_a_no_op(monkeypatch):
    import threading

    from tui.interrupt import stop_on_interrupt

    monkeypatch.setattr(
        threading, "main_thread", lambda: object(), raising=True
    )
    with stop_on_interrupt(lambda: True):
        pass  # nothing installed, nothing raised, nothing restored


def test_the_session_list_says_when_requests_wait_in_the_dashboard():
    """DR-056: a resume from the terminal keeps them; the list says they are there."""
    from logic.persistence import QueuedRequest, SessionRecord
    from tui.render import session_table

    waiting = SessionRecord(
        id="s1",
        queue=(QueuedRequest(id="q1", prompt="one"), QueuedRequest(id="q2", prompt="two")),
    )
    quiet = SessionRecord(id="s2")

    output = _render(session_table((waiting, quiet)))

    assert "2 queued in the dashboard" in output
    assert output.count("queued") == 1


# -- background commands (DR-062) ---------------------------------------------


def test_terminals_lists_shows_and_stops_background_commands(app):
    dispatch(app, "/terminals")
    assert "nothing has been started" in app.console.file.getvalue()

    process = app.session.processes.start(
        f"echo ready && {SLEEP}", cwd=app.session.workspace.root
    )
    try:
        dispatch(app, "/terminals")
        assert process.id in app.console.file.getvalue()
        dispatch(app, f"/terminals stop {process.id}")
        assert f"stopped {process.id}" in app.console.file.getvalue()
        assert not process.running
        dispatch(app, f"/terminals {process.id}")
        assert "ready" in app.console.file.getvalue()
        assert dispatch(app, "/terminals stop p-none") is True
    finally:
        app.session.close()


# -- a run that fails part-way (#9) ------------------------------------------------


def test_a_run_that_fails_after_writing_shows_what_it_changed_and_how_to_undo(tmp_path):
    """#9: the failed run is recorded, so the TUI reports it as a run that did not
    complete (what it wrote, /undo, why it stopped), not as a bare error panel."""
    from logic.errors import InferenceError
    from tests.support.fakes import calls, tool_call

    (tmp_path / "m.py").write_text("value = 1\n", encoding="utf-8")
    script = [
        calls(
            tool_call(
                "edit_file",
                path="m.py",
                edits=[{"old_str": "value = 1", "new_str": "value = 2"}],
            )
        ),
        InferenceError("inference backend returned HTTP 400"),
    ]
    register_provider(
        Provider(
            name="test-tui-9",
            chat_model=lambda settings: ScriptedChatModel(script),
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-9"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
    )
    app = _app(session, [])

    app._turn("bump the value")

    shown = app.console.file.getvalue()
    assert "Model call failed" in shown
    assert "inference backend returned HTTP 400" in shown
    assert "m.py" in shown and "/undo" in shown
    assert "InferenceError" not in shown
    assert session.history[-1].stop_reason == "inference_failed"


# -- a reply thrown away and asked again (#110) ----------------------------------


class _StoppedThenAnswered:
    """A model whose first streamed reply is cut off part-way, as the repetition stop
    (DR-084) or an unparsable tool call (DR-039) cuts it, and whose retry answers."""

    def __init__(self, first: list[str], answer_text: str, error: str, reason: str = ""):
        from tests.support.fakes import answer as _answer

        self._first = first
        self._answer = _answer(answer_text)
        self._error = error
        self._reason = reason
        self.calls = 0

    @property
    def model(self) -> str:
        return _MODEL.name

    def complete(self, messages, **kwargs):  # pragma: no cover - streaming only
        raise AssertionError("the terminal streams")

    def stream(self, messages, **kwargs):
        from logic.errors import MalformedToolCallError
        from logic.inference.types import StreamChunk

        self.calls += 1
        if self.calls == 1:
            for part in self._first:
                yield StreamChunk(content=part)
            if self._reason:
                raise MalformedToolCallError(self._error, reason=self._reason)
            raise MalformedToolCallError(self._error)
        yield StreamChunk(content=self._answer.content)
        yield StreamChunk(result=self._answer)


def _stopped_reply_app(tmp_path, first, error="the reply was stopped because it kept "
                       "repeating itself (x1 = check(1)). Keep commands short",
                       reason="", model=None):
    model = model or _StoppedThenAnswered(first, "Use a loop.", error, reason)
    register_provider(
        Provider(
            name="test-tui-110",
            chat_model=lambda settings: model,
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    from tui.app import App

    console = _console()
    activity = ActivityIndicator(console)
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-110"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
        events=activity,
    )
    app = App(
        session,
        console=console,
        approval_gate=TerminalApprovalGate(console),
        activity=activity,
    )
    return app, model


def test_a_reply_stopped_part_way_is_marked_as_discarded_before_the_retry(tmp_path):
    """#110: the cut-off text stays on screen (it was already streamed), but a line of
    its own under it says it was discarded and the model is being asked again, before
    the retried answer starts (DR-039, DR-014 as amended)."""
    app, model = _stopped_reply_app(tmp_path, ["Here are the cases:\n", "x1 = check(1)"])

    app._turn("Write test cases for check()")

    shown = app.console.file.getvalue()
    assert model.calls == 2
    lines = shown.splitlines()
    cut = next(i for i, line in enumerate(lines) if line.startswith("x1 = check(1)"))
    # The cut-off line is ended, not continued by the notice or the answer.
    assert lines[cut] == "x1 = check(1)"
    notice = next(i for i, line in enumerate(lines) if "discarded" in line)
    retried = next(i for i, line in enumerate(lines) if line.startswith("Use a loop."))
    assert cut < notice < retried
    assert "the text above was discarded" in lines[notice]
    assert "asking the model again (1/3)" in lines[notice]
    # The reason may wrap, but it is said before the retried answer starts.
    assert "kept repeating itself" in " ".join(lines[notice:retried])
    assert app.session.history[-1].answer == "Use a loop."


@pytest.mark.parametrize("first", [[], ["\n\n"]], ids=["nothing", "blank lines"])
def test_a_reply_discarded_before_any_text_does_not_point_above(tmp_path, first):
    """An unparsable tool call with nothing streamed, or only blank lines (round 6): there
    is no text above to discard, so the line says the model's reply was discarded, not
    "the text above"."""
    app, _ = _stopped_reply_app(
        tmp_path, first, error="ollama: XML syntax error on line 3: element <function> closed"
    )

    app._turn("read the parser")

    shown = app.console.file.getvalue()
    assert "the text above" not in shown
    assert "the model's reply was discarded, asking it again (1/3)" in shown
    assert "XML syntax error" in shown
    assert shown.index("discarded") < shown.index("Use a loop.")


def test_a_retry_inside_a_stage_keeps_the_stage_s_name():
    """#110 review: in a staged run the indicator still names the stage after a retry, and
    the retried stage's draft keeps the stage's label."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.emit(Event("workflow_started", data={"tier": "craft", "stages": ["plan"]}))
    indicator.emit(Event("stage_started", "planning", {"stage": "plan", "title": "Plan"}))
    indicator.emit(Event("stage_output_delta", "a draft"))
    indicator.emit(Event("tool_call_malformed", "XML syntax error", {"attempt": 1}))
    indicator.emit(Event("stage_output_delta", "another draft"))
    assert indicator._state == "planning"
    assert indicator.thoughts[-1][0] == "planning — draft"
    assert "the model's reply was discarded" in console.file.getvalue()


def test_the_notice_ends_a_cut_off_line_before_anything_else_is_printed():
    """#110 review: the cut-off line is ended before the thought summary or the notice, and
    a line printed since (a tool line) has already ended it, so no blank line is added."""
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.streamed("x1 = check(1)")
    console.print("x1 = check(1)", end="")
    indicator.emit(Event("agent_reasoning_delta", "hmm, let me think"))
    indicator.emit(Event("tool_call_malformed", "kept repeating itself", {"attempt": 1}))
    lines = console.file.getvalue().splitlines()
    assert lines[0] == "x1 = check(1)"
    assert "thought" in lines[1]
    assert "the text above was discarded" in lines[2]

    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.streamed("Let me look.")
    console.print("Let me look.", end="")
    indicator.emit(Event("round_usage", data={}))
    indicator.emit(Event("tool_completed", data={"tool": "read_file", "result_chars": 10}))
    indicator.emit(Event("tool_call_malformed", "XML syntax error", {"attempt": 1}))
    lines = console.file.getvalue().splitlines()
    notice = next(i for i, line in enumerate(lines) if "discarded" in line)
    assert lines[notice - 1].strip(), "no blank line before the notice"
    assert "the model's reply was discarded" in lines[notice]

    # An approval asked and denied in between (the gate prints its own lines).
    console = _console()
    indicator = ActivityIndicator(console)
    indicator.start()
    indicator.streamed("I'll write it.")
    console.print("I'll write it.", end="")
    indicator.emit(Event("round_usage", data={}))
    indicator.emit(Event("approval_requested"))
    console.print()
    console.print("approve write_file?  n")
    indicator.emit(Event("approval_resolved", data={"approved": False, "reason": "no"}))
    indicator.emit(Event("tool_call_malformed", "XML syntax error", {"attempt": 1}))
    lines = console.file.getvalue().splitlines()
    notice = next(i for i, line in enumerate(lines) if "discarded" in line)
    assert lines[notice - 1].strip(), "no blank line before the notice"


_REPEATING = (
    "the reply was stopped because it kept repeating itself (x1 = check(1) x1 = check(1)). "
    "Keep commands short: generate many cases with a loop instead of writing each one out"
)


def test_a_reply_stopped_for_repeating_itself_says_so_in_words_for_the_user(tmp_path):
    """#112 review: the row under the notice is the reason in words for the person, not
    the advice the model is given ("Keep commands short: …"), and it is not cut mid-word
    (DR-039.c6 as amended)."""
    app, _ = _stopped_reply_app(
        tmp_path, ["Here are the cases:\n", "x1 = check(1)"],
        error=_REPEATING, reason="it kept repeating itself",
    )

    app._turn("Write test cases for check()")

    lines = app.console.file.getvalue().splitlines()
    notice = next(i for i, line in enumerate(lines) if "discarded" in line)
    assert lines[notice + 1].strip() == "it kept repeating itself"
    shown = app.console.file.getvalue()
    assert "Keep commands short" not in shown
    assert "generate many cases" not in shown


def test_the_runtime_s_error_is_cut_at_a_word_to_fit_its_row():
    """#112 review: with no words for the person, the runtime's own error is shown, on one
    row, cut at a word boundary with "…", not in the middle of a word."""
    console = Console(file=io.StringIO(), width=60, force_terminal=False, color_system=None)
    indicator = ActivityIndicator(console)
    indicator.start()
    error = (
        "XML syntax error on line 3: element function was closed by parameter, while "
        "parsing the arguments of the tool call the model wrote"
    )
    indicator.emit(Event("tool_call_malformed", error, {"attempt": 1, "reason": ""}))
    lines = console.file.getvalue().splitlines()
    notice = next(i for i, line in enumerate(lines) if "discarded" in line)
    row = lines[notice + 1].strip()
    assert len(lines) == notice + 2, "one row, not wrapped"
    assert row.endswith("…")
    kept = row[:-1]
    assert error.startswith(kept)
    assert error[len(kept)] == " ", f"cut mid-word: {row!r}"


class _ToolThenStoppedThenStopped:
    """Round 1 streams a sentence and calls a tool (kept: the loop acts on it); round 2
    streams text and is stopped for repeating itself; then the user stops the run while
    the model is asked again, before it writes anything (DR-030)."""

    def __init__(self, stop, retry_writes="", retry_empty=False, discards=1):
        self._stop = stop
        self._discards = discards
        self._retry_writes = retry_writes
        self._retry_empty = retry_empty
        self.calls = 0

    @property
    def model(self) -> str:
        return _MODEL.name

    def complete(self, messages, **kwargs):  # pragma: no cover - streaming only
        raise AssertionError("the terminal streams")

    def stream(self, messages, **kwargs):
        from logic.errors import MalformedToolCallError
        from logic.inference.types import StreamChunk
        from tests.support.fakes import calls, tool_call

        self.calls += 1
        if self.calls == 1:
            yield StreamChunk(content="Let me look at VERSION first.")
            yield StreamChunk(
                result=calls(
                    tool_call("read_file", path="VERSION"),
                    content="Let me look at VERSION first.",
                )
            )
            return
        if self.calls <= 1 + self._discards:
            yield StreamChunk(content=f"x{self.calls} = check(1)\nx{self.calls} = check(1)")
            raise MalformedToolCallError(_REPEATING, reason="it kept repeating itself")
        if self._retry_empty:
            from tests.support.fakes import answer

            yield StreamChunk(result=answer(""))
            return
        if self._retry_writes:
            yield StreamChunk(content=self._retry_writes)
        self._stop()
        yield StreamChunk(content="never shown")


def test_a_stop_after_a_discarded_reply_does_not_call_it_the_answer(tmp_path):
    """#112 review: the run is stopped right after the notice. The text directly above the
    stop panel is the reply the notice marked as discarded, so the panel must not say
    "what is above is as far as it got": it points at the text before that reply."""
    (tmp_path / "VERSION").write_text("1.0\n")
    holder: list = []
    model = _ToolThenStoppedThenStopped(lambda: holder[0].session.request_stop())
    app, _ = _stopped_reply_app(tmp_path, [], model=model)
    holder.append(app)

    app._turn("what version is this?")

    # The panel wraps its text inside a border: read it without the border.
    shown = " ".join(app.console.file.getvalue().replace("│", " ").split())
    assert model.calls == 3
    assert app.session.history[-1].answer == "Let me look at VERSION first."
    assert "the text above was discarded" in shown
    assert "Stopped by you" in shown
    assert "what is above is as far as it got" not in shown
    assert (
        "the replies marked as discarded above are not part of the answer. As far as it "
        "got: Let me look at VERSION first." in shown
    )
    assert "never shown" not in shown


def test_a_stop_after_the_retry_wrote_text_still_points_at_the_text_above(tmp_path):
    """Unchanged: once the retry has streamed text, what is directly above is that text, so
    the panel says "what is above is as far as it got", as for any stop mid-reply (DR-030)."""
    (tmp_path / "VERSION").write_text("1.0\n")
    holder: list = []
    model = _ToolThenStoppedThenStopped(
        lambda: holder[0].session.request_stop(), retry_writes="Use a"
    )
    app, _ = _stopped_reply_app(tmp_path, [], model=model)
    holder.append(app)

    app._turn("what version is this?")

    shown = " ".join(app.console.file.getvalue().replace("│", " ").split())
    assert model.calls == 3
    assert "the text above was discarded" in shown
    assert "Use a" in shown
    assert "Stopped at your request — what is above is as far as it got." in shown
    assert "marked as discarded above are not part" not in shown


def test_only_a_word_longer_than_half_the_row_is_cut_inside():
    """DR-039.c10: the cut backs off to the start of the word it falls in, unless that word
    is longer than half the row."""
    from tui.activity import _clip_at_word

    assert _clip_at_word("aaaaaaaaaa bbbbbbbbb cc", 20) == "aaaaaaaaaa…"
    assert _clip_at_word("ab " + "c" * 30, 20) == "ab " + "c" * 16 + "…"
    assert _clip_at_word("x" * 40, 10) == "x" * 9 + "…"
    assert _clip_at_word("short", 10) == "short"


def test_the_runtime_s_error_is_cut_at_a_word_in_wide_characters_too():
    """#112 review: the cut counts terminal cells, so an error in wide characters (two
    cells each) is also cut at a word, with nothing cut again after it."""
    from rich.cells import cell_len

    console = Console(file=io.StringIO(), width=30, force_terminal=False, color_system=None)
    indicator = ActivityIndicator(console)
    indicator.start()
    error = "错误错误 错误错误 错误错误 错误错误 错误错误"
    indicator.emit(Event("tool_call_malformed", error, {"attempt": 1}))
    rows = [line for line in console.file.getvalue().splitlines() if "错" in line]
    assert len(rows) == 1, "one row, not wrapped"
    row = rows[0].rstrip()
    assert cell_len(row) <= 29
    kept = row.strip()[:-1]
    assert row.endswith("…") and error.startswith(kept)
    assert error[len(kept)] == " ", f"cut mid-word: {row!r}"


def test_a_turn_that_ends_on_a_discarded_reply_shows_the_answer_again(tmp_path):
    """#112 review: the retry comes back empty, so the turn answers with round 1's text, and
    the last text on screen is the discarded reply. The answer is shown again under it, so
    the screen does not end on text marked as discarded (DR-039.c13)."""
    (tmp_path / "VERSION").write_text("1.0\n")
    model = _ToolThenStoppedThenStopped(lambda: None, retry_empty=True)
    app, _ = _stopped_reply_app(tmp_path, [], model=model)

    app._turn("what version is this?")

    out = app.console.file.getvalue()
    assert model.calls == 3
    assert app.session.history[-1].answer == "Let me look at VERSION first."
    notice = out.index("the text above was discarded")
    after = out[notice:]
    assert "the replies marked as discarded above are not part of the answer; the answer is:" in after
    assert "Let me look at VERSION first." in after


def test_a_message_the_loop_capped_is_cut_at_a_word_on_a_wide_terminal():
    """#112 review: the loop caps the message at 240 characters, which can fall inside a
    word. On a terminal wider than that the row is still at most 200 cells, so the text is
    cut again here, at a word, with "…"."""
    console = Console(file=io.StringIO(), width=260, force_terminal=False, color_system=None)
    indicator = ActivityIndicator(console)
    indicator.start()
    error = ("the runtime could not understand at all what the model wrote " * 5)[:240]
    assert not error.endswith(" ")
    indicator.emit(Event("tool_call_malformed", error, {"attempt": 1}))
    lines = console.file.getvalue().splitlines()
    notice = next(i for i, line in enumerate(lines) if "discarded" in line)
    row = lines[notice + 1].strip()
    assert row.endswith("…")
    kept = row[:-1]
    assert error.startswith(kept) and error[len(kept)] == " "


def test_a_stop_after_two_discarded_replies_shows_the_answer_it_kept(tmp_path):
    """#112 review: two replies in a row are discarded, then the run is stopped. The text
    just before the last discarded reply is the first discarded one, so the panel cannot
    point at "the text before it": it shows the text the run kept (DR-039.c11)."""
    (tmp_path / "VERSION").write_text("1.0\n")
    holder: list = []
    model = _ToolThenStoppedThenStopped(lambda: holder[0].session.request_stop(), discards=2)
    app, _ = _stopped_reply_app(tmp_path, [], model=model)
    holder.append(app)

    app._turn("what version is this?")

    shown = " ".join(app.console.file.getvalue().replace("│", " ").split())
    assert model.calls == 4
    assert "asking the model again (2/3)" in shown
    panel = shown[shown.index("Stopped by you"):]
    assert "the replies marked as discarded above are not part of the answer" in panel
    assert "As far as it got: Let me look at VERSION first." in panel
    assert "x2 = check(1)" not in panel and "x3 = check(1)" not in panel


@pytest.mark.parametrize("ending", ["stopped", "empty retry"])
def test_a_reply_discarded_before_any_text_does_not_repeat_the_kept_answer(tmp_path, ending):
    """#112 review: round 2 is rejected before it streams any text (a runtime parse error),
    so nothing on screen was discarded and the kept text is still the last text above. The
    stop panel points at it as usual, and a turn that answers with it does not print it
    again."""
    from logic.errors import MalformedToolCallError
    from logic.inference.types import StreamChunk
    from tests.support.fakes import answer, calls, tool_call

    holder: list = []

    class _Model(_ToolThenStoppedThenStopped):
        def stream(self, messages, **kwargs):
            self.calls += 1
            if self.calls == 1:
                yield StreamChunk(content="Let me look at VERSION first.")
                yield StreamChunk(result=calls(tool_call("read_file", path="VERSION"),
                                               content="Let me look at VERSION first."))
                return
            if self.calls == 2:
                raise MalformedToolCallError("ollama: XML syntax error on line 3")
            if ending == "stopped":
                holder[0].session.request_stop()
                yield StreamChunk(content="never shown")
                return
            yield StreamChunk(result=answer(""))

    (tmp_path / "VERSION").write_text("1.0\n")
    model = _Model(lambda: None)
    app, _ = _stopped_reply_app(tmp_path, [], model=model)
    holder.append(app)

    app._turn("what version is this?")

    shown = " ".join(app.console.file.getvalue().replace("│", " ").split())
    assert "the model's reply was discarded" in shown
    assert "replies marked as discarded" not in shown
    assert shown.count("Let me look at VERSION first.") == 1
    if ending == "stopped":
        assert "Stopped at your request — what is above is as far as it got." in shown


def test_an_abort_in_the_history_summary_says_the_turn_was_kept(tmp_path):
    """#129: a second ctrl-c that lands in the history summary request comes after the turn was
    recorded, so the terminal says /undo can reach it; an abort before that still says not."""
    from logic.tuning import SessionTuning, Tuning
    from tui.app import App

    script = [answer("First."), answer("Second."), KeyboardInterrupt(), KeyboardInterrupt()]
    register_provider(
        Provider(
            name="test-tui-129",
            chat_model=lambda settings: ScriptedChatModel(script),
            catalog=lambda settings: SimpleNamespace(list_models=lambda: (_MODEL,)),
            is_local=True,
        ),
        replace=True,
    )
    console = _console()
    activity = ActivityIndicator(console)
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model=_MODEL.name, provider="test-tui-129"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=_MODEL,
        auto_classify=False,
        default_tier=SPARK,
        events=activity,
        tuning=Tuning(session=SessionTuning(max_history_exchanges=1)),
    )
    app = App(session, console=console, approval_gate=TerminalApprovalGate(console),
              activity=activity)
    app._turn("one")
    app._turn("two")  # its answer streams, then the summary of "one" is interrupted
    assert len(session.history) == 2
    said = console.file.getvalue()
    assert "this turn was kept, so /undo can revert what it changed" in said
    assert "Could not summarise older history (interrupted); dropped 1 exchange" in " ".join(
        line.strip() for line in said.splitlines()
    )
    assert "not recorded" not in said
    app._turn("three")  # interrupted in its own model call, before it is recorded
    assert len(session.history) == 2
    assert "this turn was not recorded" in console.file.getvalue()
