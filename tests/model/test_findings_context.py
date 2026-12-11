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


def test_a_too_small_window_warns_and_a_deliberate_cap_does_not():
    """DR-022.c4, fixed by nitheesh-me/autose#60 (DR amended) —
    `AutoSE.Context.Advice.too_small_window_warns`."""
    capped = ModelInfo("m", context_length=32768, max_context_length=262144)
    assert capped.is_context_capped
    assert _capability_warnings(capped, "ollama") == ()
    small = _capability_warnings(ModelInfo("m", context_length=16384, max_context_length=262144),
                                 "ollama")
    assert len(small) == 1 and "CTX panel" in small[0] and "inference.context_limit" in small[0]


def test_the_window_is_decided_in_two_named_places():
    """DR-035.c4, fixed by nitheesh-me/autose#60 (DR amended) —
    `AutoSE.Context.Facts.window_decided_in_two_named_places`."""
    assert sorted(scan_source()["window_sites"]) == [
        "logic.session.Session.match_loaded_window", "logic.session.adopt_context_window"]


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


@finding(6)
def test_the_ctx_panel_judges_against_the_floor_the_session_refuses_at(tmp_path):
    """CODE.advice-floor — `AutoSE.Context.Facts.shown_verdict_ignores_configured_floor`.

    With `tuning.context.min_usable_context_tokens: 65536`, a model served at 32,768 is refused
    by the session, while the dashboard's CTX panel judges it against the constant 8,192 and
    says the window is fine.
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
