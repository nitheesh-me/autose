"""DR-034: one verdict about a served context window, with a computed remedy."""

from __future__ import annotations

import io
import json

import pytest

from logic.common.context import MIN_USABLE_CONTEXT_TOKENS
from logic.inference.catalog import ModelInfo
from logic.inference.context_advice import advise_context, context_remedy
from logic.inference.ollama import OllamaCatalog
from logic.inference.settings import InferenceSettings


def _model(served, maximum=262_144, *, gpu=None, measured=True) -> ModelInfo:
    return ModelInfo(
        name="qwen3.5:9b",
        context_length=served,
        context_length_measured=measured,
        max_context_length=maximum,
        gpu_fraction=gpu,
    )


def _advise(info: ModelInfo, provider: str = "ollama"):
    return advise_context(info, provider=provider, min_usable=MIN_USABLE_CONTEXT_TOKENS)


def test_a_deliberate_cap_on_a_model_that_spills_to_cpu_is_not_a_warning():
    """The case that prompted DR-034: 32k of 262k, 42% on the CPU.

    That is the right setting for the machine. Raising it would make the model
    slower, so the advice is to keep it — and it must not offer a command.
    """
    advice = _advise(_model(32_768, gpu=0.58))
    assert advice.level == "info"
    assert not advice.needs_attention
    assert advice.recommended is None
    assert advice.remedy == ""
    assert "42%" in advice.detail


def test_a_cap_on_a_model_that_fits_the_gpu_offers_more_room_without_alarm():
    advice = _advise(_model(32_768, gpu=1.0))
    assert advice.level == "info"
    assert advice.recommended == 65_536
    assert advice.remedy == "OLLAMA_CONTEXT_LENGTH=65536 ollama serve"


def test_a_small_but_usable_window_is_a_warning_with_a_computed_target():
    advice = _advise(_model(16_384))
    assert advice.level == "warning"
    assert advice.needs_attention
    assert advice.recommended == 32_768
    assert "32768" in advice.remedy


def test_a_window_below_the_floor_blocks_and_never_suggests_the_value_in_use():
    advice = _advise(_model(4_096))
    assert advice.level == "blocking"
    assert advice.recommended == 32_768
    assert "4096" not in advice.remedy


def test_the_target_never_exceeds_what_the_model_supports():
    advice = _advise(_model(4_096, maximum=16_384))
    assert advice.recommended == 16_384


def test_the_full_window_needs_no_advice():
    advice = _advise(_model(262_144))
    assert advice.level == "ok"
    assert advice.remedy == ""


def test_an_unknown_runtime_gets_a_target_but_no_borrowed_command():
    advice = _advise(_model(16_384), provider="openai-compatible")
    assert advice.recommended == 32_768
    assert advice.remedy == ""


def test_an_assumed_window_says_so():
    advice = _advise(_model(4_096, measured=False))
    assert "assumed" in advice.summary


def test_each_runtime_gets_its_own_command():
    assert context_remedy("vllm", 32_768).endswith("--max-model-len 32768")
    assert context_remedy("llama-cpp", 32_768).endswith("-c 32768")
    assert context_remedy("nobody", 32_768) == ""


def test_ollama_reports_how_much_of_a_loaded_model_is_on_the_gpu(monkeypatch):
    routes = {
        "http://localhost:11434/api/tags": {
            "models": [
                {
                    "name": "qwen3.5:9b",
                    "details": {"context_length": 262_144},
                    "capabilities": ["tools"],
                }
            ]
        },
        "http://localhost:11434/api/ps": {
            "models": [
                {
                    "name": "qwen3.5:9b",
                    "size": 6_918_347_157,
                    "size_vram": 4_045_951_465,
                    "context_length": 32_768,
                }
            ]
        },
    }

    def fake_urlopen(request, timeout=None):
        url = getattr(request, "full_url", request)
        return io.BytesIO(json.dumps(routes[url]).encode("utf-8"))

    monkeypatch.setattr("urllib.request.urlopen", fake_urlopen)
    (model,) = OllamaCatalog(InferenceSettings()).list_models()
    assert model.context_length == 32_768
    assert model.gpu_fraction is not None
    assert round(model.gpu_fraction, 2) == 0.58


def test_an_unknown_gpu_share_is_not_reported_as_fitting():
    """Right after the window changes, the GPU share is unknown — not "fits"."""
    advice = _advise(_model(65_536, gpu=None))
    assert advice.level == "info"
    assert "on the GPU" in advice.detail
    assert "whole model" not in advice.detail
    assert advice.recommended is None


def test_where_autose_chooses_the_window_the_remedy_keeps_the_current_one():
    advice = advise_context(
        _model(65_536, gpu=None),
        provider="ollama",
        min_usable=MIN_USABLE_CONTEXT_TOKENS,
        adjustable=True,
    )
    assert advice.remedy == "inference:\n  context_limit: 65536"



def test_a_model_whose_maximum_is_below_the_floor_gets_no_setting_to_raise():
    """#29: a 4,096-token model served at 4,096 cannot be raised to anything.

    The advice used to recommend `min(32k, model max)` = 4,096, the window
    already in use, with a remedy that set it again.
    """
    for provider, adjustable in (("ollama", False), ("ollama", True), ("vllm", False)):
        advice = advise_context(
            _model(4_096, maximum=4_096),
            provider=provider,
            min_usable=MIN_USABLE_CONTEXT_TOKENS,
            adjustable=adjustable,
        )
        assert advice.level == "blocking"
        assert advice.recommended is None
        assert advice.remedy == ""
        assert "pick a model with a larger window" in advice.detail


def test_a_blocking_target_is_never_below_a_tuned_floor():
    """#29: with `min_usable` tuned above 32k the target was 32k, a window the
    run would still be refused at (and, served at 32k, the window in use)."""
    advice = advise_context(_model(32_768), provider="ollama", min_usable=65_536)
    assert advice.level == "blocking"
    assert advice.recommended == 65_536
    assert advice.remedy == "OLLAMA_CONTEXT_LENGTH=65536 ollama serve"


def test_a_blocking_target_with_an_unknown_maximum_still_clears_the_floor():
    advice = advise_context(
        _model(4_096, maximum=None), provider="vllm", min_usable=65_536
    )
    assert advice.recommended == 65_536


def test_the_warning_for_a_model_too_small_to_raise_says_to_pick_another():
    from logic.session import _capability_warnings

    warnings = _capability_warnings(_model(4_096, maximum=4_096), "vllm", floor=8_192)
    text = " ".join(warnings)
    assert "--max-model-len 4096" not in text
    assert "pick a model with a larger window" in text


def test_a_capped_model_too_small_to_raise_does_not_blame_the_runtime():
    """Review of #29: served 2,048 of a 4,096 maximum is capped, but raising it
    to 4,096 would still be refused, so the runtime is not what to change."""
    from logic.session import _capability_warnings

    text = " ".join(_capability_warnings(_model(2_048, maximum=4_096), "vllm", floor=8_192))
    assert "the runtime is what caps it" not in text
    assert "pick a model with a larger window" in text


def test_the_suggested_window_choice_is_the_blocking_target():
    """Review of #29: `window_choices` marked `min(32k, model max)` as suggested,
    the window in use for a 4k model and below a tuned floor for a large one."""
    from logic.inference.context_advice import window_choices

    small = window_choices(_model(4_096, maximum=4_096), min_usable=MIN_USABLE_CONTEXT_TOKENS)
    assert not any(choice.recommended for choice in small)
    tuned = window_choices(_model(32_768, maximum=131_072), min_usable=65_536)
    assert [c.tokens for c in tuned if c.recommended] == [65_536]


@pytest.mark.parametrize("maximum", [524_288, 1_048_576])
def test_the_choices_reach_the_model_maximum(maximum):
    """#30: every power of two from the minimum to the model's maximum, not only up to 262,144."""
    from logic.inference.context_advice import window_choices

    offered = [c.tokens for c in window_choices(_model(32_768, maximum=maximum), min_usable=8_192)]
    expected = [2**k for k in range(13, 21) if 2**k <= maximum]
    assert offered == expected


def test_a_minimum_that_is_no_power_of_two_is_offered_then_the_powers_above_it():
    """#30: the powers of two start at the first one at or above the minimum passed. Since #180
    (DR-035.c16) the minimum itself is offered too when it is not a power of two."""
    from logic.inference.context_advice import window_choices

    offered = [c.tokens for c in window_choices(_model(32_768, maximum=131_072), min_usable=4_096)]
    assert offered[0] == 4_096
    offered = [c.tokens for c in window_choices(_model(32_768, maximum=131_072), min_usable=10_000)]
    assert offered == [10_000, 16_384, 32_768, 65_536, 131_072]


def test_an_unknown_maximum_still_stops_at_131072():
    """#30 leaves the cap for a model with no published maximum as it was."""
    from logic.inference.context_advice import window_choices

    offered = [c.tokens for c in window_choices(_model(32_768, maximum=None), min_usable=8_192)]
    assert offered == [8_192, 16_384, 32_768, 65_536, 131_072]


@pytest.mark.parametrize("floor,note", [
    (4_096, "AutoSE's minimum — multi-stage runs will drop earlier reads"),
    (20_000, "AutoSE's minimum — multi-stage runs will drop earlier reads"),
    (32_768, "AutoSE's minimum, as configured — no run here goes ahead in less"),
    (65_536, "AutoSE's minimum, as configured — no run here goes ahead in less"),
])
def test_the_floor_s_row_is_the_minimum_and_the_rows_above_it_are_not(floor, note):
    """#197 (DR-035.c18): the floor's own row is the minimum whatever its size; a window above
    it is tight, room or more room against 32,768, never the minimum."""
    from logic.inference.context_advice import window_choices

    notes = {c.tokens: c.note for c in window_choices(_model(32_768, maximum=131_072),
                                                         min_usable=floor)}
    assert notes[floor] == note
    assert [t for t, n in notes.items() if n.startswith("AutoSE's minimum")] == [floor]
    if floor == 4_096:
        assert notes[8_192].startswith("tight")  # above the floor: no longer "the minimum"


def test_with_the_floor_off_the_default_minimum_is_the_minimum():
    """#197: with the floor off, the list starts at 8,192, and that row is the minimum."""
    from logic.inference.context_advice import window_choices

    notes = {c.tokens: c.note for c in window_choices(_model(4_096, maximum=131_072),
                                                         min_usable=0, lowest=8_192)}
    assert notes[8_192].startswith("AutoSE's minimum")
    assert notes[4_096].startswith("below AutoSE's default minimum")


@pytest.mark.parametrize("maximum,served,floor,lowest", [
    (20_000, 8_192, 8_192, None),
    (24_576, 16_384, 8_192, None),
    (6_000, 2_048, 0, 8_192),  # floor off: the maximum is below the default minimum
])
def test_the_suggested_window_is_offered_and_marked(maximum, served, floor, lowest):
    """#198 (DR-035.c16): a maximum below 32,768 that is not a power of two is the suggested
    window, and it is offered and marked, with the verdict suggesting the same."""
    from logic.inference.context_advice import advise_context, window_choices

    info = _model(served, maximum=maximum)
    choices = window_choices(info, min_usable=floor, lowest=lowest)
    assert [c.tokens for c in choices if c.recommended] == [maximum]
    advice = advise_context(info, min_usable=floor, adjustable=True)
    assert advice.recommended == maximum
    # The row and the verdict agree (review of #201): the most this model holds, not "room".
    note = next(c.note for c in choices if c.recommended)
    if lowest is None:
        assert note == "tight for craft and forge, but the most this model holds"
        assert "the model's maximum" in advice.detail and "every craft" not in advice.detail
    else:
        assert note.startswith("below AutoSE's default minimum")
