"""Regression tests for the context-window divergences the Lean model found.

Each test asserts what the Decision Record says. They fail today, so each is marked
`xfail(strict=True)`: a fix turns it into an unexpected pass, which fails the suite until the
marker is removed. The Lean witness is named in each docstring; details are in
`spec/findings/Context.md`.
"""

from __future__ import annotations

import pytest

from logic.inference.catalog import ModelInfo
from logic.inference.context_advice import advise_context, window_choices
from logic.session import _capability_warnings

from .test_differential_context import scan_source

#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#29', 2: 'nitheesh-me/autose#30', 3: 'nitheesh-me/autose#60', 4: 'nitheesh-me/autose#60', 5: 'nitheesh-me/autose#122', 6: 'nitheesh-me/autose#180'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Context-{n} ({REPORTS.get(n, 'not filed')})")


@pytest.mark.parametrize("provider,adjustable", [("ollama", False), ("ollama", True),
                                                 ("vllm", False)])
def test_blocking_remedy_is_not_the_window_in_use(provider, adjustable):
    """DR-034.c6, fixed by nitheesh-me/autose#29 — `AutoSE.Context.Advice.remedy_never_current`."""
    info = ModelInfo("m", context_length=4096, context_length_measured=True,
                     max_context_length=4096)
    advice = advise_context(info, provider=provider, min_usable=8192, adjustable=adjustable)
    assert advice.level == "blocking"
    assert advice.recommended != info.context_length


def test_choices_reach_the_model_maximum():
    """DR-035.c11, fixed by nitheesh-me/autose#30 — `AutoSE.Context.Advice.choices_are_the_powers_of_two`."""
    info = ModelInfo("m", context_length=32768, context_length_measured=True,
                     max_context_length=524288)
    offered = [choice.tokens for choice in window_choices(info, min_usable=8192)]
    assert 524288 in offered


@finding(3)
def test_capped_window_warns_with_both_numbers_and_the_command():
    """DR-022.c4 — `AutoSE.Context.Advice.capped_window_no_warning`."""
    info = ModelInfo("m", context_length=32768, max_context_length=262144)
    assert info.is_context_capped
    warnings = _capability_warnings(info, "ollama", floor=8192)
    assert any("32,768" in w and "262,144" in w
               and "OLLAMA_CONTEXT_LENGTH=32768 ollama serve" in w for w in warnings)


@finding(4)
def test_adopt_context_window_is_the_one_place_the_window_is_decided():
    """DR-035.c4 — `AutoSE.Context.Facts.two_places_decide_the_window`."""
    assert scan_source()["window_sites"] == ["logic.session.adopt_context_window"]


def test_a_window_below_the_minimum_is_not_labelled_the_minimum():
    """DR-035.c14, fixed by nitheesh-me/autose#122 — `AutoSE.Context.Advice.notes_say_what_the_window_means`.

    Served at 4,096 with an 8,192 floor, the dashboard's CTX panel says the window is below what
    AutoSE needs, and lists 4,096 (in use) as "AutoSE's minimum".
    """
    info = ModelInfo("m", context_length=4096, context_length_measured=True,
                     max_context_length=4096)
    assert advise_context(info, provider="ollama", min_usable=8192).level == "blocking"
    note = {c.tokens: c.note for c in window_choices(info, min_usable=8192)}[4096]
    assert "minimum" not in note or "below" in note, note


def test_the_ctx_panel_judges_against_the_floor_the_session_refuses_at(tmp_path):
    """CODE.advice-floor, fixed by nitheesh-me/autose#180 — `AutoSE.Context.Facts.shown_verdict_uses_configured_floor`.

    With `tuning.context.min_usable_context_tokens: 65536`, a model served at 32,768 is refused
    by the session, and the dashboard's CTX panel, which judged it against the constant 8,192 and
    said the window was fine, now judges it at the same 65,536.
    """
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    from gui.bridge import SessionBridge
    from logic.config import AutoSEConfig
    from logic.errors import ConfigurationError
    from logic.inference.registry import Provider, register_provider
    from logic.inference.settings import InferenceSettings
    from logic.tuning import ContextTuning, Tuning
    from tests.support.fakes import ScriptedChatModel, answer

    info = ModelInfo("m", context_length=32768, context_length_measured=True,
                     max_context_length=131072, supports_tools=True, gpu_fraction=1.0)

    class _Catalog:
        def __init__(self, settings):
            pass

        def list_models(self):
            return (info,)

    register_provider(Provider(name="test-floor", catalog=_Catalog, is_local=True,
                               chat_model=lambda settings: ScriptedChatModel([answer("ok")]),
                               serves_requested_window=True), replace=True)
    config = AutoSEConfig(
        inference=InferenceSettings(base_url="http://test/v1", model="m", provider="test-floor"),
        workspace_root=tmp_path,
        tuning=Tuning(context=ContextTuning(min_usable_context_tokens=65536)),
    )
    bridge = SessionBridge(config, default_tier="spark")
    session = next(iter(bridge._open.values())).session
    with pytest.raises(ConfigurationError, match="below the 65,536 AutoSE needs"):
        session._require_usable_context()
    assert bridge.snapshot()["context_advice"]["level"] == "blocking"


def test_with_the_floor_off_the_choices_start_at_the_default_minimum(tmp_path):
    """#180, review: `min_usable_context_tokens: -1` turns the floor off (0), so no verdict calls
    the window too small; the CTX panel's choices still start at AutoSE's default minimum, not at
    one token, with the 4,096 in use added."""
    pytest.importorskip("gui", reason="the GUI adapter is a Pro-edition build")
    from gui.bridge import SessionBridge
    from logic.config import AutoSEConfig
    from logic.inference.registry import Provider, register_provider
    from logic.inference.settings import InferenceSettings
    from logic.tuning import ContextTuning, Tuning
    from tests.support.fakes import ScriptedChatModel, answer

    info = ModelInfo("m", context_length=4096, context_length_measured=True,
                     max_context_length=131072, supports_tools=True)

    class _Catalog:
        def __init__(self, settings):
            pass

        def list_models(self):
            return (info,)

    register_provider(Provider(name="test-floor-off", catalog=_Catalog, is_local=True,
                               chat_model=lambda settings: ScriptedChatModel([answer("ok")]),
                               serves_requested_window=True), replace=True)
    config = AutoSEConfig(
        # The window in use is 4,096, chosen in the config, as the behaviour table's row says.
        inference=InferenceSettings(base_url="http://test/v1", model="m", provider="test-floor-off",
                                    context_limit=4096),
        workspace_root=tmp_path,
        tuning=Tuning(context=ContextTuning(min_usable_context_tokens=-1)),
    )
    bridge = SessionBridge(config, default_tier="spark")
    session = next(iter(bridge._open.values())).session
    session._require_usable_context()  # the floor is off: no refusal
    advice = bridge.snapshot()["context_advice"]
    assert advice["served"] == 4096
    assert advice["level"] == "warning"  # "works, but": not judged too small
    # Without the fallback, `window_choices(min_usable=0)` offered 1, 2, 4, … tokens.
    assert [c["tokens"] for c in advice["choices"]] == [4096, 8192, 16384, 32768, 65536, 131072]
