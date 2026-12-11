"""Deriving a validation verdict, fail-closed (DR-005).

The verifying stage says what it found. It does **not** get to decide whether
the workflow is done — the runner decides that, by independently re-parsing the
ledger. A claimed pass with any requirement unverified becomes a loopback
carrying the specific unmet IDs, which is what makes "is this actually done"
objectively checkable rather than a matter of trusting the model's self-report.

The verdict is read from the report's own text plus the parsed ledger, with no
second model call. The reference implementation this replaces made a separate
JSON-mode request purely to restate a conclusion already present in the report
— a whole extra generation, which on local hardware is the single most
expensive thing available to spend, for information the runner has to re-derive
anyway.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass, field

from ..requirements import Requirement, unverified_ids

__all__ = ["Verdict", "LOOPBACK_TARGETS", "derive_verdict"]

#: Stages a verdict may send work back to. A validator may still name
#: `design` (the Pro edition's `forge` tier has that stage); a runner without
#: it falls back to Execute.
LOOPBACK_TARGETS: tuple[str, ...] = ("design", "plan", "execute")

_VERDICT_LINE = re.compile(
    r"^\s*VERDICT:\s*(?P<outcome>PASS|FAIL)\b\s*(?P<rest>.*)$",
    re.MULTILINE | re.IGNORECASE,
)
#: The stage slot: the first word after FAIL, as in ``VERDICT: FAIL plan — …``.
#: Only that word names a stage (#2): a stage mentioned later, in the reason,
#: is prose ("the test for the plan parser fails"). Whatever a model puts
#: before the word is skipped, as long as it is not a word itself: markdown,
#: quotes, brackets, arrows, dashes, colons (``FAIL **plan**``, ``FAIL “plan”``,
#: ``FAIL → plan``, ``FAIL: plan``). So is a ``stage`` or ``target`` label
#: (``FAIL **Stage:** plan``). The stage must be the whole word: ``plan_parser``,
#: ``planning``, ``plan.md`` and ``execute.py`` are not a stage. Closing marks
#: and a colon right after it are part of the slot (``“plan”``, ``**plan**``,
#: ``plan:missing tests``); ``plan's`` keeps its ``'s``. A PASS line has no slot.
_TARGET = re.compile(
    r"^\W*(?:(?:stage|target)\b\W*)?(design|plan|execute)(?!\w|[./]\w)"
    r"(?:[*`\"')\]}>~“”‘’»›]+(?!\w))?:?",
    re.IGNORECASE,
)
#: Separators between the slot and the reason: spaces and long dashes, and a run
#: of ``-:.,;|`` only when a space follows it, so the validator's ``-1``,
#: ``--force``, ``.gitignore`` or ``|x|`` keeps its first character.
_LEAD = re.compile(r"^(?:\s|[—–]|[-:.,;|]+(?=\s|$))+")
#: Whether the validator's leftover text says anything (not just punctuation).
_SAYS_SOMETHING = re.compile(r"\w")


@dataclass(frozen=True)
class Verdict:
    """The runner's decision about a validation round."""

    passed: bool
    #: Which stage to re-enter when not passed.
    target: str = "execute"
    feedback: str = ""
    #: Requirement IDs that blocked a pass, when the runner overrode one.
    unmet: tuple[str, ...] = ()
    #: True when the stage claimed a pass and the runner refused it. Surfaced
    #: so a user can see the gate did something, not just that it failed.
    overridden: bool = False
    issues: tuple[str, ...] = field(default_factory=tuple)
    #: True when something is unmet and every unmet requirement is
    #: `Unverified`: the validator did not get to check them, whatever its
    #: verdict line says (DR-068, #7).
    #: Re-checking is the remedy, not another implementation pass.
    unchecked_only: bool = False
    #: What the validator wrote after an explicit ``VERDICT: FAIL`` while
    #: requirements were unmet, kept apart from ``feedback`` so that a re-check
    #: can pass it on (#7). Empty for a PASS line or no line.
    reason: str = ""

    def describe(self) -> str:
        if self.passed:
            return "passed"
        if self.overridden:
            return (
                f"claimed pass overridden — unverified: {', '.join(self.unmet)}"
            )
        return f"sent back to {self.target}"


def derive_verdict(
    report: str,
    requirements: Sequence[Requirement],
    *,
    available_targets: Sequence[str] = LOOPBACK_TARGETS,
) -> Verdict:
    """Decide the outcome from the report text and the canonical ledger.

    The ledger is necessary but not sufficient: a validator may legitimately
    fail a round on quality or architecture grounds while every requirement is
    verified, so an explicit ``VERDICT: FAIL`` is honoured even then.
    """
    unmet = tuple(unverified_ids(requirements))
    claimed_pass, stated_target, stated_feedback = _read_verdict_line(report)
    target = _resolve_target(stated_target, available_targets)
    if not _SAYS_SOMETHING.search(stated_feedback):
        # Only punctuation left after the slot ("FAIL plan."): nothing said.
        stated_feedback = ""

    if unmet:
        # DR-005: a claimed pass is not accepted at face value, and the
        # loopback names the unmet IDs whatever the line says (#1). The
        # validator's own words follow, as what it said, not as the reason.
        feedback = "These requirements are not verified: " + ", ".join(unmet) + "."
        if stated_feedback:
            feedback += " The validator said: " + stated_feedback
        return Verdict(
            passed=False,
            target=target,
            feedback=feedback,
            unmet=unmet,
            overridden=claimed_pass is True,
            issues=(f"unverified requirement(s): {', '.join(unmet)}",),
            unchecked_only=all(
                item.status == "Unverified"
                for item in requirements
                if not item.is_verified
            ),
            reason=stated_feedback if claimed_pass is False else "",
        )

    if claimed_pass is False:
        return Verdict(
            passed=False,
            target=target,
            feedback=stated_feedback or "The validator rejected this attempt.",
            issues=(stated_feedback,) if stated_feedback else (),
        )

    if claimed_pass is None:
        # Every requirement verified but no readable verdict line. Fail closed:
        # an unreadable gate is not a passed gate.
        return Verdict(
            passed=False,
            target=target,
            feedback=(
                "The validation report had no readable 'VERDICT: PASS' or "
                "'VERDICT: FAIL <stage>' line. End the report with exactly one."
            ),
            issues=("missing verdict line",),
        )

    return Verdict(passed=True)


def _read_verdict_line(report: str) -> tuple[bool | None, str, str]:
    """Return ``(claimed_pass, target, feedback)`` from the last VERDICT line."""
    matches = list(_VERDICT_LINE.finditer(report or ""))
    if not matches:
        return None, "", ""
    match = matches[-1]
    passed = match.group("outcome").upper() == "PASS"
    rest = match.group("rest").strip()
    # Only a FAIL line has a stage slot (DR-017: ``VERDICT: PASS`` /
    # ``VERDICT: FAIL <stage> — <reason>``); after PASS every word is prose.
    target_match = None if passed else _TARGET.match(rest)
    target = target_match.group(1).lower() if target_match else ""
    feedback = rest[target_match.end() :] if target_match else rest
    return passed, target, _LEAD.sub("", feedback).strip()


def _resolve_target(stated: str, available: Sequence[str]) -> str:
    """Pick a loopback target this workflow actually has.

    A `craft` run has no Design stage, so a validator asking for one is routed
    to Execute (or the first stage there is) rather than crashing the runner.
    """
    if stated and stated in available:
        return stated
    if "execute" in available:
        return "execute"
    return available[0] if available else "execute"
