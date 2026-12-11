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
REPORTS = {1: 'nitheesh-me/autose#29', 2: 'nitheesh-me/autose#30', 3: 'nitheesh-me/autose#60', 4: 'nitheesh-me/autose#60', 5: 'nitheesh-me/autose#122', 6: 'nitheesh-me/autose#180', 7: 'nitheesh-me/autose#197', 8: 'nitheesh-me/autose#198'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Context-{n} ({REPORTS.get(n, 'not filed')})")


def seen_in_a_review(n: int):
    """A finding from a review or the running dashboard, with no Lean witness."""
    return pytest.mark.xfail(strict=True, reason=f"review finding, Context-{n} ({REPORTS.get(n, 'not filed')})")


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
    assert _capability_warnings(capped, "ollama", floor=8192) == ()
    small = _capability_warnings(ModelInfo("m", context_length=16384, max_context_length=262144),
                                 "ollama", floor=8192)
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
    # DR-035.c17: the 4,096 in use is below the default minimum the list starts at, not below a
    # floor that is off (before, it was noted "below AutoSE's minimum — too small …").
    notes = {c["tokens"]: c["note"] for c in advice["choices"]}
    assert notes[4096] == "below AutoSE's default minimum — the floor is off, so a run goes ahead"
    assert not any(n.startswith("below AutoSE's minimum") for n in notes.values())


def test_a_floor_that_is_not_a_power_of_two_is_offered_and_suggested():
    """DR-035.c16 — `AutoSE.Context.Advice.choices_are_the_powers_of_two_and_the_floor`.

    With the floor at 50,000, the blocking verdict suggests 50,000; the choices offer it among the
    powers of two, and mark it as the suggested one.
    """
    info = ModelInfo("m", context_length=32768, context_length_measured=True,
                     max_context_length=131072)
    advice = advise_context(info, provider="ollama", min_usable=50000, adjustable=True)
    assert advice.level == "blocking" and advice.recommended == 50000
    choices = window_choices(info, min_usable=50000)
    assert [(c.tokens, c.recommended) for c in choices] == [
        (32768, False), (50000, True), (65536, False), (131072, False)]


@seen_in_a_review(7)
def test_the_floor_among_the_choices_is_noted_as_the_minimum():
    """DR-035: `window_choices()` offers windows "each with a note about what it means here: the
    minimum, tight, room for every stage, or more room …" — Context-7.

    The notes are chosen against the comfortable window (32,768), not the floor. With a floor of
    65,536 (or any floor above 32,768), the floor is offered and marked suggested, but noted
    "more room for long runs", like 128k, though it is the least AutoSE will run in.
    """
    info = ModelInfo("m", context_length=32768, context_length_measured=True,
                     max_context_length=131072, gpu_fraction=1.0)
    notes = {choice.tokens: (choice.note, choice.recommended)
             for choice in window_choices(info, min_usable=65536)}
    note, suggested = notes[65536]
    assert suggested
    assert "more room" not in note and "minimum" in note, note


@seen_in_a_review(8)
def test_the_suggested_window_is_among_the_choices():
    """DR-035: "The dashboard's context panel shows them, marks the one in use and the suggested
    one" — Context-8.

    A model whose maximum is below 32,768 and not a power of two (20,000), served at 8,192: the
    verdict suggests 20,000 and `window_choices` marks 20,000 as the suggested one, but offers only
    the powers of two up to it (8,192 and 16,384), so the panel has no suggested row and no way to
    pick the window it recommends.
    """
    info = ModelInfo("m", context_length=8192, context_length_measured=True,
                     max_context_length=20000, gpu_fraction=1.0)
    assert advise_context(info, min_usable=8192, adjustable=True).recommended == 20000
    choices = window_choices(info, min_usable=8192)
    assert [choice.tokens for choice in choices if choice.recommended] == [20000]
