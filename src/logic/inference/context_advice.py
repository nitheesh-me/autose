"""Whether the context window a model is served in is a problem, and what to do.

DR-022 made the gap between a model's maximum window and the window the runtime
actually serves visible. Visible is not the same as actionable: reported the
same way whether the window is a crippling 4k or a deliberate 32k chosen to fit
a small GPU, and always with the same fixed remedy, the warning trains people to
ignore it. :func:`advise_context` turns the facts into one verdict with a level,
a reason, and a remedy computed for this model on this runtime (DR-034).

Pure functions over :class:`ModelInfo`: no I/O, so every adapter shows the same
verdict and the rules are pinned by plain unit tests.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Literal

from logic.inference.catalog import ModelInfo

from ..settings import DEFAULT, Default, setting

__all__ = [
    "COMFORTABLE_CONTEXT_TOKENS",
    "ContextAdvice",
    "WindowChoice",
    "advise_context",
    "context_remedy",
    "window_choices",
]

#: A window in which every stage of `craft` and `forge` has room to read a few
#: files and still answer. Below it work is possible but evicts history often;
#: above it more room buys longer runs, not correctness.
COMFORTABLE_CONTEXT_TOKENS = 32_768

#: Below this share of the model resident on the GPU, a larger window is a
#: slower model rather than a better one: the KV cache grows on the same card
#: and pushes more layers onto the CPU.
_FULLY_ON_GPU = 0.999

Level = Literal["ok", "info", "warning", "blocking"]

#: How each runtime is told to serve a larger window. A provider without an
#: entry gets advice without a command rather than a wrong one.
_REMEDIES: dict[str, str] = {
    "ollama": "OLLAMA_CONTEXT_LENGTH={window} ollama serve",
    "vllm": "vllm serve <model> --max-model-len {window}",
    "llama-cpp": "llama-server -m <model.gguf> -c {window}",
    "lm-studio": "set Context Length to {window} in the model's load settings",
}


@dataclass(frozen=True)
class ContextAdvice:
    """One verdict about one model's served window."""

    level: Level
    served: int | None
    maximum: int | None
    #: The window worth moving to, or ``None`` when the current one should stay.
    recommended: int | None
    #: One line for a status bar or a banner.
    summary: str
    #: The reasoning behind the level, for whoever asks why.
    detail: str
    #: A runtime-specific way to serve ``recommended``; empty when there is none.
    remedy: str = ""
    #: True when AutoSE itself chooses the window (DR-035), so the remedy is
    #: AutoSE's own setting and an adapter can offer the change directly.
    adjustable: bool = False

    @property
    def needs_attention(self) -> bool:
        """True for the levels a standing warning is worth showing for."""
        return self.level in ("warning", "blocking")

    def to_dict(self) -> dict[str, Any]:
        return {
            "level": self.level,
            "served": self.served,
            "maximum": self.maximum,
            "recommended": self.recommended,
            "summary": self.summary,
            "detail": self.detail,
            "remedy": self.remedy,
            "adjustable": self.adjustable,
        }


def context_remedy(provider: str, window: int, *, adjustable: bool = False) -> str:
    """How to serve ``window`` tokens on ``provider``, or ``""`` if unknown.

    Where AutoSE requests the window itself (DR-035) the remedy is AutoSE's
    own setting; restarting the server would change nothing it sends.
    """
    if adjustable:
        # A YAML snippet for `.autose/config.yaml`, ready to paste.
        return f"inference:\n  context_limit: {window}"
    template = _REMEDIES.get(provider)
    return template.format(window=window) if template else ""


def advise_context(
    info: ModelInfo,
    *,
    provider: str = "",
    min_usable: int,
    comfortable: int | Default = DEFAULT,
    adjustable: bool = False,
) -> ContextAdvice:
    """Judge ``info``'s served window for AutoSE's needs (DR-034).

    ``min_usable`` is the floor below which the session refuses to run
    (``tuning.context.min_usable_context_tokens``), passed in so the advice and
    the refusal can never disagree about where it is.
    """
    comfortable = setting(
        "inference.comfortable_context_tokens", COMFORTABLE_CONTEXT_TOKENS, comfortable
    )
    served = info.context_length
    maximum = info.max_context_length
    if served is None:
        return ContextAdvice(
            level="ok",
            served=None,
            maximum=maximum,
            recommended=None,
            summary="The runtime does not report its context window.",
            detail="AutoSE budgets against the configured context_limit instead.",
        )

    ceiling = maximum or max(served, comfortable)
    gpu = info.gpu_fraction
    on_cpu = gpu is not None and gpu < _FULLY_ON_GPU
    spill = (
        f" {round((1 - gpu) * 100)}% of the model already runs on the CPU, so a "
        "larger window will also be slower."
        if on_cpu and gpu is not None
        else ""
    )
    assumed = (
        ""
        if info.context_length_measured
        else " (assumed: the model is not loaded, so the runtime has not said)"
    )

    if served < min_usable:
        # The way out is a window of at least `min_usable` (#29): never the
        # window in use, never one the run would still be refused at. A model
        # that cannot be served that large has no setting to recommend.
        target = max(min_usable, min(comfortable, ceiling))
        reachable = not (maximum and maximum < min_usable)
        return ContextAdvice(
            level="blocking",
            served=served,
            maximum=maximum,
            recommended=target if reachable else None,
            summary=(
                f"{served:,} tokens{assumed} is below the {min_usable:,} AutoSE "
                "needs to work."
            ),
            detail=(
                "Tool schemas and the stage prompt fill most of the window before "
                "the request is counted, so each round would evict the files the "
                f"previous one read.{spill}"
                + (
                    ""
                    if reachable
                    else f" The model supports at most {maximum:,} tokens, so no "
                    "setting makes it usable: pick a model with a larger window."
                )
            ),
            remedy=(
                context_remedy(provider, target, adjustable=adjustable)
                if reachable
                else ""
            ),
            adjustable=adjustable,
        )

    if served < comfortable and served < ceiling:
        target = min(comfortable, ceiling)
        return ContextAdvice(
            level="warning",
            served=served,
            maximum=maximum,
            recommended=target,
            summary=(
                f"{served:,} tokens{assumed} works, but multi-stage runs will "
                "keep dropping earlier reads."
            ),
            detail=(
                (
                    f"{target:,} gives every craft and forge stage room to read and "
                    f"still answer.{spill}"
                )
                if target >= comfortable
                # A model whose maximum is below the comfortable window (#201
                # review): its maximum is the most room it has, not "room".
                else (
                    f"{target:,}, the model's maximum, gives craft and forge stages "
                    f"more room to read and answer.{spill}"
                )
            ),
            remedy=context_remedy(provider, target, adjustable=adjustable),
            adjustable=adjustable,
        )

    # Where AutoSE chooses the window (DR-035) the only useful remedy at these
    # levels is how to keep the current choice; nothing needs raising.
    keep = context_remedy(provider, served, adjustable=True) if adjustable else ""
    budgeted = (
        "AutoSE budgets every request to fit the served window, so nothing is "
        "silently dropped."
    )
    if maximum is not None and served < maximum:
        summary = f"Serving {served:,} of the model's {maximum:,} tokens — enough for AutoSE"
        if on_cpu:
            return ContextAdvice(
                level="info",
                served=served,
                maximum=maximum,
                recommended=None,
                summary=f"{summary}, and the right cap for this machine.",
                detail=f"{budgeted}{spill} Keep it.",
                remedy=keep,
                adjustable=adjustable,
            )
        if gpu is None:
            # Unknown is not "fits": right after a change, or on a runtime that
            # does not say, the cost of more room cannot be judged yet.
            return ContextAdvice(
                level="info",
                served=served,
                maximum=maximum,
                recommended=None,
                summary=f"{summary}.",
                detail=(
                    f"{budgeted} How much of the model sits on the GPU at this "
                    "size is known once a request has loaded it."
                ),
                remedy=keep,
                adjustable=adjustable,
            )
        larger = min(served * 2, maximum)
        return ContextAdvice(
            level="info",
            served=served,
            maximum=maximum,
            recommended=larger,
            summary=f"{summary}.",
            detail=(
                f"{budgeted} The whole model is on the GPU, so a larger window is "
                "an option for longer runs if memory allows."
            ),
            remedy=keep or context_remedy(provider, larger),
            adjustable=adjustable,
        )

    return ContextAdvice(
        level="ok",
        served=served,
        maximum=maximum,
        recommended=None,
        summary=f"Serving {served:,} tokens{assumed}.",
        detail="The full window the model supports, or more than AutoSE needs.",
        remedy=keep,
        adjustable=adjustable,
    )


#: The windows offered for choosing (DR-035) are powers of two from AutoSE's
#: minimum up to the model's maximum, which is how runtimes and model cards
#: talk about windows. 2**63 is far past any window, so this is no cap (#30).
_POWERS_OF_TWO = tuple(2**k for k in range(64))

#: Without a published maximum, no offer goes past this.
_UNKNOWN_MAXIMUM_CAP = 131_072


@dataclass(frozen=True)
class WindowChoice:
    """One window an adapter can offer, with what choosing it means."""

    tokens: int
    note: str
    current: bool = False
    recommended: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "tokens": self.tokens,
            "note": self.note,
            "current": self.current,
            "recommended": self.recommended,
        }


def window_choices(
    info: ModelInfo,
    *,
    min_usable: int,
    comfortable: int | Default = DEFAULT,
    lowest: int | None = None,
) -> tuple[WindowChoice, ...]:
    """The windows worth offering for *info*, each explained (DR-035).

    The note is what a person deciding needs: whether it is enough for
    AutoSE, and what it costs on this machine. The cost can only be judged
    from what the runtime said about the window the model is loaded at.

    Every power of two from *lowest* (the floor, *min_usable*, unless given)
    up to the model's maximum, plus the floor itself and the suggested window
    when they are not one, and the window in use. *lowest* is only for the
    floor off (*min_usable* 0): the caller passes AutoSE's default minimum, so
    the list does not start at one token, and a window under it is noted as
    below that default.

    The notes are tied to the floor: the floor's own row (or, with the floor
    off, the default minimum's) is AutoSE's minimum, whatever its size (#197);
    a window above it is tight, room for every stage, or more room, against
    *comfortable*.
    """
    comfortable = setting(
        "inference.comfortable_context_tokens", COMFORTABLE_CONTEXT_TOKENS, comfortable
    )
    ceiling = info.max_context_length or setting(
        "inference.unknown_maximum_cap", _UNKNOWN_MAXIMUM_CAP
    )
    gpu = info.gpu_fraction
    larger_note = (
        "more room for long runs, but slower — the model already spills to the CPU"
        if gpu is not None and gpu < _FULLY_ON_GPU
        else "more room for long runs; may push part of the model onto the CPU"
        if gpu is not None
        else "more room for long runs; uses more memory"
    )
    start = min_usable if lowest is None else lowest
    # The window the verdict suggests (#29), and the one marked here.
    suggested = max(min_usable, min(comfortable, ceiling))
    offered = sorted(
        {t for t in _POWERS_OF_TWO if start <= t <= ceiling}
        # A floor that is not a power of two is offered too: it is the
        # window the verdict suggests (#180).
        | ({min_usable} if 0 < min_usable <= ceiling else set())
        # So is the suggested window, such as a model's maximum below the
        # comfortable window that is not a power of two (#198).
        | ({suggested} if 0 < suggested <= ceiling else set())
        | ({info.context_length} if info.context_length else set())
    )
    choices = []
    for tokens in offered:
        if tokens < min_usable:
            # Only the window in use is offered below the floor (#122).
            note = "below AutoSE's minimum — too small for AutoSE to work in"
        elif tokens < start:
            # The floor is off, and the list starts at the default minimum:
            # only the window in use can be below it (#180).
            note = "below AutoSE's default minimum — the floor is off, so a run goes ahead"
        elif tokens == start:
            # The floor's own row is the minimum, whatever its size (#197).
            note = (
                "AutoSE's minimum — multi-stage runs will drop earlier reads"
                if tokens < comfortable
                else "AutoSE's minimum, as configured — no run here goes ahead in less"
            )
        elif tokens < comfortable:
            note = (
                # The model's own maximum, below the comfortable window: still
                # tight, but the most it holds (#198, #201 review).
                "tight for craft and forge, but the most this model holds"
                if tokens == info.max_context_length
                else "tight for craft and forge; fine for quick questions"
            )
        elif tokens == comfortable:
            note = "room for every stage to read and answer"
        else:
            note = larger_note
        choices.append(
            WindowChoice(
                tokens=tokens,
                note=note,
                current=tokens == info.context_length,
                # The blocking verdict's target (#29): never below the floor.
                recommended=tokens == suggested,
            )
        )
    return tuple(choices)
