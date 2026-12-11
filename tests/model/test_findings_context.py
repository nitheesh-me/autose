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
REPORTS = {1: 'nitheesh-me/autose#29', 2: 'nitheesh-me/autose#30', 3: 'nitheesh-me/autose#60', 4: 'nitheesh-me/autose#60', 5: 'nitheesh-me/autose#122'}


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
    warnings = _capability_warnings(info, "ollama")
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
