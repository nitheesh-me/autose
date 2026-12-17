"""DR-005/DR-017: the verdict is derived by the runner, fail-closed."""

from __future__ import annotations

import pytest

from logic.requirements import Requirement
from logic.workflows.verdict import LOOPBACK_TARGETS, derive_verdict


def _reqs(*statuses):
    return [
        Requirement(id=f"R{i}", description=f"req {i}", status=status)
        for i, status in enumerate(statuses, start=1)
    ]


def test_a_pass_with_everything_verified_passes():
    verdict = derive_verdict("VERDICT: PASS", _reqs("Verified", "Verified"))
    assert verdict.passed
    assert verdict.describe() == "passed"


def test_a_claimed_pass_with_an_unverified_requirement_is_overridden():
    """The core DR-005 guarantee."""
    verdict = derive_verdict("VERDICT: PASS", _reqs("Verified", "Failed"))
    assert not verdict.passed
    assert verdict.overridden
    assert verdict.unmet == ("R2",)
    assert "R2" in verdict.feedback
    assert "overridden" in verdict.describe()


def test_an_explicit_failure_is_honoured_with_everything_verified():
    """The ledger is necessary but not sufficient."""
    verdict = derive_verdict(
        "VERDICT: FAIL execute — it breaks existing callers", _reqs("Verified")
    )
    assert not verdict.passed
    assert not verdict.overridden
    assert verdict.target == "execute"
    assert verdict.feedback == "it breaks existing callers"


def test_a_missing_verdict_line_fails_closed():
    """An unreadable gate is not a passed gate."""
    verdict = derive_verdict("Everything looks fine to me.", _reqs("Verified"))
    assert not verdict.passed
    assert "VERDICT: PASS" in verdict.feedback


def test_the_last_verdict_line_wins():
    verdict = derive_verdict(
        "VERDICT: FAIL plan — draft\n\nOn reflection:\n\nVERDICT: PASS", _reqs("Verified")
    )
    assert verdict.passed


@pytest.mark.parametrize("target", LOOPBACK_TARGETS)
def test_each_loopback_target_is_read(target):
    verdict = derive_verdict(f"VERDICT: FAIL {target} — reason", _reqs("Verified"))
    assert verdict.target == target


def test_a_target_the_tier_does_not_have_is_routed_to_one_it_does():
    verdict = derive_verdict(
        "VERDICT: FAIL design — wrong approach",
        _reqs("Verified"),
        available_targets=("plan", "execute"),
    )
    assert verdict.target == "execute"


def test_an_unnamed_target_defaults_to_execute():
    assert derive_verdict("VERDICT: FAIL", _reqs("Verified")).target == "execute"


def test_the_verdict_line_is_case_insensitive():
    assert derive_verdict("verdict: pass", _reqs("Verified")).passed


def test_an_overridden_pass_reports_the_unmet_ids_not_the_stages_feedback():
    verdict = derive_verdict(
        "VERDICT: PASS", _reqs("Failed", "Failed")
    )
    assert set(verdict.unmet) == {"R1", "R2"}
    assert "R1" in verdict.feedback and "R2" in verdict.feedback


def test_an_empty_report_fails_closed():
    assert not derive_verdict("", _reqs("Verified")).passed


def test_only_unverified_gaps_are_flagged_as_unchecked():
    """No defect was observed, so the remedy is checking, not changing code."""
    verdict = derive_verdict("VERDICT: FAIL execute", _reqs("Verified", "Unverified"))
    assert not verdict.passed
    assert verdict.unchecked_only


def test_any_observed_failure_is_not_unchecked_only():
    verdict = derive_verdict(
        "VERDICT: FAIL execute", _reqs("Failed", "Unverified", "Verified")
    )
    assert not verdict.unchecked_only


# -- #7: an explicit FAIL's reason is kept apart for a re-check ---------------


@pytest.mark.parametrize(
    ("line", "statuses", "reason"),
    [
        ("VERDICT: FAIL execute — returns None on empty input", ("Verified", "Unverified"),
         "returns None on empty input"),
        ("VERDICT: FAIL — returns None", ("Unverified",), "returns None"),
        ("VERDICT: FAIL execute", ("Verified", "Unverified"), ""),
        ("VERDICT: FAIL execute.", ("Unverified",), ""),
        # A claimed pass gives no reason to fail; its words stay in the feedback only.
        ("VERDICT: PASS — all good", ("Verified", "Unverified"), ""),
        ("no verdict line at all", ("Unverified",), ""),
        # Nothing unmet: the reason is the feedback itself, no re-check is possible.
        ("VERDICT: FAIL execute — too slow", ("Verified",), ""),
    ],
)
def test_the_reason_is_what_an_explicit_fail_said_with_something_unmet(line, statuses, reason):
    assert derive_verdict(line, _reqs(*statuses)).reason == reason


# -- #1: the unmet IDs lead the feedback whatever the line says ---------------


def test_a_claimed_pass_with_words_still_names_the_unmet_ids():
    """#1: "VERDICT: PASS — all good" used to become the whole feedback."""
    verdict = derive_verdict("VERDICT: PASS — all good", _reqs("Verified", "Failed"))
    assert verdict.feedback == (
        "These requirements are not verified: R2. The validator said: all good"
    )


def test_an_explicit_failure_with_unmet_ids_keeps_both():
    verdict = derive_verdict("VERDICT: FAIL execute — R2 crashes", _reqs("Verified", "Failed"))
    assert verdict.feedback == (
        "These requirements are not verified: R2. The validator said: R2 crashes"
    )


def test_unmet_ids_with_no_words_are_the_whole_feedback():
    verdict = derive_verdict("VERDICT: FAIL execute", _reqs("Failed", "Unverified"))
    assert verdict.feedback == "These requirements are not verified: R1, R2."


# -- #2: the stage is read from its slot only ---------------------------------


@pytest.mark.parametrize(
    "line",
    [
        "VERDICT: FAIL — the test for the plan parser fails",
        "VERDICT: FAIL — the design is fine, the code is not",
        "VERDICT: FAIL plan_parser crashes on empty input",
        "VERDICT: FAIL the design step misses R2",
    ],
)
def test_a_stage_named_in_the_reason_is_not_the_target(line):
    verdict = derive_verdict(line, _reqs("Verified"))
    assert verdict.target == "execute"
    assert verdict.feedback.split()[0] in {"the", "plan_parser"}


@pytest.mark.parametrize(
    "line",
    [
        "VERDICT: FAIL plan — the approach is wrong",
        "VERDICT: FAIL: plan — the approach is wrong",
        "VERDICT: FAIL (plan) the approach is wrong",
        "VERDICT: FAIL [plan] — the approach is wrong",
        "VERDICT: FAIL **plan** — the approach is wrong",
        "VERDICT: FAIL Plan — the approach is wrong",
        "VERDICT: FAIL `plan` — the approach is wrong",
        'VERDICT: FAIL "plan" — the approach is wrong',
        "VERDICT: FAIL <plan> — the approach is wrong",
        "VERDICT: FAIL “plan” — the approach is wrong",
        "VERDICT: FAIL ~~plan~~ the approach is wrong",
        "VERDICT: FAIL **Stage:** plan — the approach is wrong",
        "VERDICT: FAIL target: plan — the approach is wrong",
        "VERDICT: FAIL ⟶ plan — the approach is wrong",
        "VERDICT: FAIL - plan: the approach is wrong",
        "VERDICT: FAIL plan:the approach is wrong",
        "VERDICT: FAIL → plan — the approach is wrong",
        "VERDICT: FAIL -> plan — the approach is wrong",
        "VERDICT: FAIL, plan: the approach is wrong",
        "VERDICT: FAIL stage: plan — the approach is wrong",
    ],
)
def test_the_stage_slot_tolerates_punctuation_around_it(line):
    verdict = derive_verdict(line, _reqs("Verified"))
    assert verdict.target == "plan"
    assert verdict.feedback == "the approach is wrong"


@pytest.mark.parametrize(
    "line", ["VERDICT: FAIL planning is off", "VERDICT: FAIL design_doc is missing"]
)
def test_a_stage_word_inside_a_longer_word_is_not_the_slot(line):
    verdict = derive_verdict(line, _reqs("Verified"))
    assert verdict.target == "execute"
    assert verdict.feedback == line.removeprefix("VERDICT: FAIL ")


def test_a_possessive_after_the_stage_keeps_its_s():
    verdict = derive_verdict("VERDICT: FAIL plan's step 3 is wrong", _reqs("Verified"))
    assert verdict.target == "plan"
    assert verdict.feedback == "'s step 3 is wrong"


def test_only_punctuation_after_the_stage_is_no_reason():
    verdict = derive_verdict("VERDICT: FAIL plan.", _reqs("Verified"))
    assert verdict.target == "plan"
    assert verdict.feedback == "The validator rejected this attempt."
    assert verdict.issues == ()


def test_a_long_label_line_is_read_in_linear_time():
    """A degenerate line must not stall the runner (review of #85)."""
    import time

    started = time.monotonic()
    derive_verdict("VERDICT: FAIL stage" + " " * 50_000 + "x", _reqs("Verified"))
    assert time.monotonic() - started < 1.0


@pytest.mark.parametrize("line", ["VERDICT: FAIL execute.", "VERDICT: FAIL **", "VERDICT: FAIL → execute"])
def test_punctuation_left_after_the_slot_is_not_quoted_as_what_the_validator_said(line):
    verdict = derive_verdict(line, _reqs("Verified", "Failed"))
    assert verdict.feedback == "These requirements are not verified: R2."


@pytest.mark.parametrize(
    "line",
    ["VERDICT: PASS — plan looks good", "VERDICT: PASS — design matches all requirements"],
)
def test_a_pass_line_has_no_stage_slot(line):
    verdict = derive_verdict(line, _reqs("Verified", "Failed"), available_targets=("design", "plan", "execute"))
    assert verdict.target == "execute"
    assert verdict.feedback.endswith("The validator said: " + line.removeprefix("VERDICT: PASS — "))


@pytest.mark.parametrize(
    ("line", "reason"),
    [
        ("VERDICT: FAIL .NET build breaks", ".NET build breaks"),
        ("VERDICT: FAIL execute .gitignore is missing", ".gitignore is missing"),
        ("VERDICT: FAIL execute; .env committed", ".env committed"),
        ("VERDICT: FAIL |x| > 1 for negative inputs", "|x| > 1 for negative inputs"),
        ("VERDICT: FAIL plan.md is incomplete", "plan.md is incomplete"),
        ("VERDICT: FAIL execute.py crashes", "execute.py crashes"),
        ("VERDICT: FAIL execute -1 returned for zero", "-1 returned for zero"),
        ("VERDICT: FAIL execute: --force flag missing", "--force flag missing"),
        ("VERDICT: FAIL execute :param x: undocumented", ":param x: undocumented"),
        # A stage joined to the next word by a dot is one token, like plan.md.
        ("VERDICT: FAIL plan.the approach is wrong", "plan.the approach is wrong"),
    ],
)
def test_the_reason_keeps_its_first_character(line, reason):
    verdict = derive_verdict(line, _reqs("Verified"))
    assert verdict.target == "execute"
    assert verdict.feedback == reason
