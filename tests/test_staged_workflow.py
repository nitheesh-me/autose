"""DR-003/005/008/009: the craft pipeline end to end, with fakes."""

from __future__ import annotations

import itertools

import pytest

from logic.common.events import RecordingEventSink
from logic.common.workspace import Workspace
from logic.errors import IterationBudgetExhausted, TimeBudgetExhausted
from logic.inference.types import CompletionResult, ToolCall, Usage
from logic.limits import UNLIMITED
from logic.tiers import CRAFT
from logic.workflows import WorkflowRequest
from logic.workflows.craft import CraftWorkflow
from logic.workflows.forge import ForgeWorkflow
from logic.workflows.staged import DEFAULT_BOUNDS, StagedWorkflow, WorkflowBounds
from logic.workflows.stages import DESIGN, EXECUTE, PLAN, STAGES, VALIDATE
from tests.support.fakes import RecordingApprovalGate, ScriptedChatModel

# -- artifact builders --------------------------------------------------------


def _validating() -> StagedWorkflow:
    """The Validate machinery no tier runs since DR-083, kept until that is
    confirmed on a local model; these tests cover it directly."""
    return StagedWorkflow(CRAFT, (PLAN, EXECUTE, VALIDATE))


def plan(*ids: str) -> str:
    lines = [f"- {rid} [Not Started] — Requirement {rid}" for rid in ids]
    return "The plan.\n\n## REQUIREMENTS STATUS\n" + "\n".join(lines)


def execute(*ids: str, status: str = "Implemented") -> str:
    lines = [
        f"- {rid} [{status}] — Requirement {rid} — Evidence: src/{rid}.py"
        for rid in ids
    ]
    return "Did the work.\n\n## REQUIREMENTS STATUS\n" + "\n".join(lines)


def validate(*ids: str, status: str = "Verified", verdict: str = "VERDICT: PASS") -> str:
    lines = [
        f"- {rid} [{status}] — Requirement {rid} — Evidence: read src/{rid}.py"
        for rid in ids
    ]
    return "Checked it.\n\n## REQUIREMENTS STATUS\n" + "\n".join(lines) + f"\n\n{verdict}"


def _answer(text: str, tokens: int = 5) -> CompletionResult:
    return CompletionResult(
        content=text, finish_reason="stop", usage=Usage(prompt_tokens=tokens, completion_tokens=1)
    )


def _request(tmp_path, script, *, events=None, gate=None) -> WorkflowRequest:
    return WorkflowRequest(
        prompt="add a retry helper",
        workspace=Workspace.at(tmp_path),
        model=ScriptedChatModel([_answer(item) for item in script]),
        events=events or RecordingEventSink(),
        approval_gate=gate or RecordingApprovalGate(default=True),
    )


# -- the happy path -------------------------------------------------------------


def test_craft_runs_plan_then_execute_and_completes(tmp_path):
    """DR-083: no Validate stage — the run ends once Execute reports."""
    request = _request(tmp_path, [plan("R1", "R2"), execute("R1", "R2")])
    outcome = CraftWorkflow().run(request)
    assert outcome.succeeded
    assert outcome.stop_reason == "completed"
    assert set(outcome.artifacts) == {"plan", "execution_summary"}
    assert [step["stage"] for step in outcome.route] == ["plan", "execute"]
    assert "2 implemented" in outcome.answer


def test_a_validation_stage_still_runs_when_a_workflow_lists_it(tmp_path):
    request = _request(
        tmp_path, [plan("R1", "R2"), execute("R1", "R2"), validate("R1", "R2")]
    )
    outcome = _validating().run(request)
    assert outcome.succeeded
    assert set(outcome.artifacts) == {"plan", "execution_summary", "validation_report"}


def test_usage_is_accumulated_across_every_stage(tmp_path):
    request = _request(tmp_path, [plan("R1"), execute("R1"), validate("R1")])
    outcome = _validating().run(request)
    assert outcome.usage.total_tokens == 3 * (5 + 1)


def test_the_ledger_is_stripped_from_the_stored_artifact(tmp_path):
    """DR-004: RequestMemory owns the ledger; a second textual copy could drift."""
    request = _request(tmp_path, [plan("R1"), execute("R1"), validate("R1")])
    outcome = _validating().run(request)
    assert "REQUIREMENTS STATUS" not in outcome.artifacts["plan"]
    assert "The plan." in outcome.artifacts["plan"]


def test_each_stage_receives_the_prior_stages_artifacts(tmp_path):
    model = ScriptedChatModel(
        [_answer(t) for t in (plan("R1"), execute("R1"), validate("R1"))]
    )
    _validating().run(
        WorkflowRequest(
            prompt="p",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    execute_prompt = model.requests[1]["messages"][-1]["content"]
    assert "Implementation plan" in execute_prompt
    assert "Requirements ledger" in execute_prompt


def test_craft_never_mentions_a_design_document_it_has_no_stage_for(tmp_path):
    model = ScriptedChatModel(
        [_answer(t) for t in (plan("R1"), execute("R1"), validate("R1"))]
    )
    _validating().run(
        WorkflowRequest(
            prompt="p",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    assert "Design decision" not in model.requests[1]["messages"][-1]["content"]


# -- DR-005: the ledger is a contract -------------------------------------------


def test_a_claimed_pass_with_an_unverified_requirement_is_overridden(tmp_path):
    """The core DR-005 property: 'passed' is not accepted at face value."""
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1", "R2"),
            execute("R1", "R2"),
            # Says PASS while R2 is Failed.
            "Checked.\n\n## REQUIREMENTS STATUS\n"
            "- R1 [Verified] — Requirement R1 — Evidence: x\n"
            "- R2 [Failed] — Requirement R2 — Evidence: broken\n\nVERDICT: PASS",
            execute("R1", "R2"),
            validate("R1", "R2"),
        ],
        events=events,
    )
    outcome = _validating().run(request)
    assert outcome.succeeded

    verdicts = events.of_type("validation_verdict")
    assert verdicts[0].data["overridden"] is True
    assert verdicts[0].data["unmet"] == ["R2"]
    assert "R2" in verdicts[0].data["feedback"]


def test_a_round_that_only_left_requirements_unchecked_is_re_validated(tmp_path):
    """Nothing was found broken, so execute is not asked to fix anything.

    A stalled validator once sent five unchecked requirements back to execute
    with the feedback "re-run these checks" — work only validation can do.
    """
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1", "R2"),
            execute("R1", "R2"),
            "Ran out.\n\n## REQUIREMENTS STATUS\n"
            "- R1 [Verified] — Requirement R1 — Evidence: ran it\n"
            "- R2 [Unverified] — Requirement R2 — Evidence: no check ran\n\n"
            "VERDICT: FAIL execute — R2 was not checked",
            validate("R1", "R2"),
        ],
        events=events,
    )
    outcome = _validating().run(request)

    assert outcome.succeeded
    loopbacks = events.of_type("loopback")
    assert [event.data["target"] for event in loopbacks] == [VALIDATE]
    assert "R2" in loopbacks[0].data["feedback"]
    starts = [event.data["stage"] for event in events.of_type("stage_started")]
    assert starts == [PLAN, EXECUTE, VALIDATE, VALIDATE]


def test_a_second_unchecked_round_in_a_row_goes_to_execute(tmp_path):
    """Re-checking is offered once; a requirement that still cannot be checked
    may need the implementation to change."""
    unchecked = (
        "Ran out.\n\n## REQUIREMENTS STATUS\n"
        "- R1 [Unverified] — Requirement R1 — Evidence: no check ran\n\n"
        "VERDICT: FAIL execute — R1 was not checked"
    )
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [plan("R1"), execute("R1"), unchecked, unchecked, execute("R1"), validate("R1")],
        events=events,
    )
    outcome = _validating().run(request)

    assert outcome.succeeded
    assert [event.data["target"] for event in events.of_type("loopback")] == [
        VALIDATE,
        EXECUTE,
    ]


RECHECK = (
    "The previous validation pass stopped before it confirmed these requirements: R2. "
    "Run a check for each of them first."
)


def _unchecked_r2(verdict: str) -> str:
    return (
        "Checked.\n\n## REQUIREMENTS STATUS\n"
        "- R1 [Verified] — Requirement R1 — Evidence: ran it\n"
        "- R2 [Unverified] — Requirement R2 — Evidence: no check ran\n\n" + verdict
    )


def test_a_re_check_is_told_the_defect_an_explicit_fail_named(tmp_path):
    """#7: the pass that checked nothing is run again (DR-068), and is told what
    it said; once the re-check confirms the defect, Execute gets it."""
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1", "R2"),
            execute("R1", "R2"),
            _unchecked_r2("VERDICT: FAIL execute — returns None on empty input"),
            "Ran it.\n\n## REQUIREMENTS STATUS\n"
            "- R1 [Verified] — Requirement R1 — Evidence: ran it\n"
            "- R2 [Failed] — Requirement R2 — Evidence: f('') is None\n\n"
            "VERDICT: FAIL execute — returns None on empty input",
            execute("R1", "R2"),
            validate("R1", "R2"),
        ],
        events=events,
    )
    model = request.model
    outcome = _validating().run(request)

    assert outcome.succeeded
    loopbacks = events.of_type("loopback")
    assert [event.data["target"] for event in loopbacks] == [VALIDATE, EXECUTE]
    assert loopbacks[0].data["feedback"] == (
        RECHECK + " That pass also failed the work, saying: returns None on empty input. "
        "If that describes a defect in the work, check whether the work really has it, "
        "and fail the round on that ground only if it does."
    )
    # The second Validate pass (the fourth call) is the one told it, as the
    # reason it was sent back, not under "do not repeat these approaches".
    prompt = str(model.requests[3]["messages"])
    assert "returns None on empty input" in prompt.split("# Why this was sent back")[1]
    earlier = prompt.split("# Earlier attempts")[1].split("# Why this was sent back")[0]
    assert "returns None on empty input" not in earlier
    assert "returns None on empty input" in loopbacks[1].data["feedback"]


def _two_unchecked(tmp_path, first: str, second: str):
    """Two Validate passes in a row that leave R2 unchecked, then Execute and a passing
    Validate. Returns the loopback events and the model."""
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1", "R2"),
            execute("R1", "R2"),
            _unchecked_r2(first),
            _unchecked_r2(second),
            execute("R1", "R2"),
            validate("R1", "R2"),
        ],
        events=events,
    )
    assert _validating().run(request).succeeded
    loopbacks = events.of_type("loopback")
    assert [event.data["target"] for event in loopbacks] == [VALIDATE, EXECUTE]
    return loopbacks, request.model


def test_a_re_check_that_also_checked_nothing_hands_on_the_first_reason(tmp_path):
    """#159: the defect the first pass named reaches Execute, marked as unconfirmed, after
    the re-check's own feedback; it is still kept out of every "do not repeat" list."""
    loopbacks, model = _two_unchecked(
        tmp_path,
        "VERDICT: FAIL execute — returns None on empty input",
        "VERDICT: FAIL execute — ran out of time",
    )
    assert loopbacks[1].data["feedback"] == (
        "These requirements are not verified: R2. The validator said: ran out of time."
        "\n\nThe validation pass before it also failed the work, saying: returns None on "
        "empty input. Neither pass checked whether that is so."
    )
    for request in model.requests:
        prompt = str(request["messages"])
        if "# Earlier attempts" in prompt:
            earlier = prompt.split("# Earlier attempts")[1].split("# Why this was sent back")[0]
            assert "returns None on empty input" not in earlier


@pytest.mark.parametrize(
    ("first", "second"),
    [
        ("VERDICT: FAIL execute", "VERDICT: FAIL execute — ran out of time"),
        ("VERDICT: FAIL execute — ran out of time", "VERDICT: FAIL execute — ran out of time"),
        ("VERDICT: FAIL execute — ran out of time.", "VERDICT: FAIL execute — ran out of time"),
    ],
)
def test_a_second_unchecked_pass_adds_nothing_new_when_there_is_nothing_new(
    tmp_path, first, second
):
    """#159, unchanged: no reason from the first pass, or the same reason again, adds no
    line; Execute gets the re-check's feedback as before."""
    loopbacks, _ = _two_unchecked(tmp_path, first, second)
    assert loopbacks[1].data["feedback"] == (
        "These requirements are not verified: R2. The validator said: ran out of time"
    )


def test_a_re_check_that_verified_part_of_it_says_what_it_verified(tmp_path):
    """#159 (review): the re-check verified R2, the requirement the first pass's reason was
    about, and left only R3 unchecked. Execute is not told that neither pass checked it."""
    events = RecordingEventSink()
    unchecked_both = (
        "Checked.\n\n## REQUIREMENTS STATUS\n"
        "- R1 [Verified] — Requirement R1 — Evidence: ran it\n"
        "- R2 [Unverified] — Requirement R2 — Evidence: no check ran\n"
        "- R3 [Unverified] — Requirement R3 — Evidence: no check ran\n\n"
        "VERDICT: FAIL execute — R2: returns None on empty input"
    )
    checked_r2 = (
        "Checked.\n\n## REQUIREMENTS STATUS\n"
        "- R1 [Verified] — Requirement R1 — Evidence: ran it\n"
        "- R2 [Verified] — Requirement R2 — Evidence: ran it\n"
        "- R3 [Unverified] — Requirement R3 — Evidence: no check ran\n\n"
        "VERDICT: FAIL execute — ran out of time before R3"
    )
    request = _request(
        tmp_path,
        [
            plan("R1", "R2", "R3"),
            execute("R1", "R2", "R3"),
            unchecked_both,
            checked_r2,
            execute("R1", "R2", "R3"),
            validate("R1", "R2", "R3"),
        ],
        events=events,
    )
    assert _validating().run(request).succeeded
    feedback = events.of_type("loopback")[1].data["feedback"]
    assert "Neither pass checked" not in feedback
    assert feedback.endswith(
        "saying: R2: returns None on empty input. The re-check has since verified R2, "
        "and did not check R3."
    )


def test_a_cap_reached_on_the_re_check_keeps_the_first_pass_s_defect(tmp_path):
    """#159 (review): with `max_validation_iterations: 1` the run ends on the re-check (the
    first pass's send-back is the one allowed, #8); the message the person reads still carries
    the defect the first pass named."""
    request = _request(
        tmp_path,
        [
            plan("R1", "R2"),
            execute("R1", "R2"),
            _unchecked_r2("VERDICT: FAIL execute — returns None on empty input"),
            _unchecked_r2("VERDICT: FAIL execute — ran out of time"),
        ],
    )
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=WorkflowBounds(max_validation_iterations=1)
    ).run(request)
    assert outcome.stop_reason == "attempts_exhausted"
    assert "returns None on empty input" in outcome.answer
    assert "Neither pass checked whether that is so." in outcome.answer


def test_a_re_check_is_recorded_as_a_fact_not_an_instruction(tmp_path):
    """#160: under "Do not repeat these approaches" the re-check reads only that the pass
    did not check R2, neither the instruction it is given nor the reason."""
    _, model = _two_unchecked(
        tmp_path,
        "VERDICT: FAIL execute — returns None on empty input",
        "VERDICT: FAIL execute — ran out of time",
    )
    prompt = str(model.requests[3]["messages"])
    earlier = prompt.split("# Earlier attempts")[1].split("# Why this was sent back")[0]
    assert "Attempt 1 at validate: It did not check R2." in earlier
    assert "Run a check" not in earlier


@pytest.mark.parametrize(
    "verdict",
    ["VERDICT: FAIL execute", "VERDICT: PASS — all good", "VERDICT: FAIL execute."],
)
def test_a_re_check_with_no_reason_to_fail_is_told_only_the_ids(tmp_path, verdict):
    """A bare FAIL and a claimed pass give no reason: the re-check feedback is
    what it was before #7."""
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [plan("R1", "R2"), execute("R1", "R2"), _unchecked_r2(verdict), validate("R1", "R2")],
        events=events,
    )
    assert _validating().run(request).succeeded
    loopbacks = events.of_type("loopback")
    assert [event.data["target"] for event in loopbacks] == [VALIDATE]
    assert loopbacks[0].data["feedback"] == RECHECK


@pytest.mark.parametrize(
    ("reason", "said"),
    [
        ("returns None on empty input.", "returns None on empty input."),
        ("returns None on empty input;", "returns None on empty input."),
        ("returns None (empty input)", "returns None (empty input)."),
        ("does divide(0) raise?", "does divide(0) raise?"),
        ("R2 never ran!", "R2 never ran!"),
        ('"returns None."', '"returns None."'),
        ("returns None (see test.)", "returns None (see test.)"),
        ("**returns None.**", "**returns None.**"),
        ("returns None\u2026", "returns None\u2026"),
        ("returns None -", "returns None."),
    ],
)
def test_a_reason_reads_as_one_sentence(tmp_path, reason, said):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [plan("R1", "R2"), execute("R1", "R2"),
         _unchecked_r2("VERDICT: FAIL execute — " + reason),
         validate("R1", "R2")],
        events=events,
    )
    assert _validating().run(request).succeeded
    feedback = events.of_type("loopback")[0].data["feedback"]
    assert "saying: " + said + " If that describes" in feedback


def test_the_cap_reached_on_an_unchecked_round_reports_the_reason(tmp_path):
    """With a cap of one, spent on an earlier send-back, the round that would be re-checked
    ends the run; its message still carries what the validator said."""
    failing = validate("R1", "R2", status="Failed", verdict="VERDICT: FAIL execute — nope")
    request = _request(
        tmp_path,
        [plan("R1", "R2"), execute("R1", "R2"), failing, execute("R1", "R2"),
         _unchecked_r2("VERDICT: FAIL execute — returns None on empty input")],
    )
    workflow = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=WorkflowBounds(max_validation_iterations=1)
    )
    outcome = workflow.run(request)
    assert outcome.stop_reason == "attempts_exhausted"
    assert "returns None on empty input" in outcome.answer


def test_an_observed_failure_still_goes_to_execute(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1", "R2"),
            execute("R1", "R2"),
            "Checked.\n\n## REQUIREMENTS STATUS\n"
            "- R1 [Failed] — Requirement R1 — Evidence: crashes\n"
            "- R2 [Unverified] — Requirement R2 — Evidence: no check ran\n\n"
            "VERDICT: FAIL execute — R1 crashes",
            execute("R1", "R2"),
            validate("R1", "R2"),
        ],
        events=events,
    )
    outcome = _validating().run(request)

    assert outcome.succeeded
    assert [event.data["target"] for event in events.of_type("loopback")] == [EXECUTE]


def test_every_requirement_verified_but_no_verdict_line_fails_closed(tmp_path):
    """An unreadable gate is not a passed gate."""
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1"),
            execute("R1"),
            validate("R1", verdict="I think it is fine"),
            execute("R1"),
            validate("R1"),
        ],
        events=events,
    )
    outcome = _validating().run(request)
    assert outcome.succeeded
    assert "VERDICT: PASS" in events.of_type("validation_verdict")[0].data["feedback"]


def test_a_validator_may_fail_a_round_with_every_requirement_verified(tmp_path):
    """The ledger is necessary but not sufficient (DR-005)."""
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1"),
            execute("R1"),
            validate("R1", verdict="VERDICT: FAIL execute — it breaks existing callers"),
            execute("R1"),
            validate("R1"),
        ],
        events=events,
    )
    outcome = _validating().run(request)
    assert outcome.succeeded
    first = events.of_type("validation_verdict")[0]
    assert first.data["passed"] is False
    assert first.data["overridden"] is False
    assert "breaks existing callers" in first.data["feedback"]


def test_a_stage_that_invents_a_requirement_is_rejected_and_repaired(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1"),
            execute("R1", "R9"),  # invented R9
            execute("R1"),
            validate("R1"),
        ],
        events=events,
    )
    outcome = _validating().run(request)
    assert outcome.succeeded
    retries = events.of_type("stage_repaired")
    assert retries and "invented R9" in retries[0].data["reason"]


def test_a_stage_that_drops_a_requirement_is_rejected_and_repaired(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [plan("R1", "R2"), execute("R1"), execute("R1", "R2"), validate("R1", "R2")],
        events=events,
    )
    assert _validating().run(request).succeeded
    assert "dropped R2" in events.of_type("stage_repaired")[0].data["reason"]


def test_a_malformed_ledger_is_repaired_with_the_parser_complaint(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        ["a plan with no ledger", plan("R1"), execute("R1"), validate("R1")],
        events=events,
    )
    assert _validating().run(request).succeeded
    assert "REQUIREMENTS STATUS" in events.of_type("stage_repaired")[0].data["reason"]


def test_an_execute_report_without_a_ledger_keeps_the_work(tmp_path):
    """DR-085: re-running Execute for a missing ledger redid work already in
    the user's files; the requirements are kept as In Progress instead."""
    from logic.inference.types import ToolCall

    (tmp_path / "agent.py").write_text("old\n", encoding="utf-8")
    edit = CompletionResult(
        tool_calls=(
            ToolCall(
                id="c1",
                name="edit_file",
                arguments={"path": "agent.py", "edits": [{"old_str": "old", "new_str": "new"}]},
                raw_arguments="{}",
            ),
        )
    )
    events = RecordingEventSink()
    request = WorkflowRequest(
        prompt="add a retry helper",
        workspace=Workspace.at(tmp_path),
        model=ScriptedChatModel(
            [
                _answer(plan("R1", "R2")),
                edit,
                _answer("I changed agent.py."),
                _answer("Still no ledger, sorry."),
            ]
        ),
        events=events,
        approval_gate=RecordingApprovalGate(default=True),
    )
    outcome = CraftWorkflow().run(request)
    assert outcome.succeeded
    assert [step["stage"] for step in outcome.route] == ["plan", "execute"]
    assert not events.of_type("stage_retry")
    assert "Kept the work" in events.of_type("stage_repaired")[0].data["reason"]
    assert "2 in progress" in outcome.answer.lower()
    assert "I changed agent.py." in outcome.answer


def test_an_execute_that_changed_nothing_and_lost_its_ledger_runs_again(tmp_path):
    """With no file changed there is no work to keep: Execute is retried."""
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [plan("R1", "R2"), "I changed agent.py.", "Still no ledger, sorry.", execute("R1", "R2")],
        events=events,
    )
    outcome = CraftWorkflow().run(request)
    assert outcome.succeeded
    assert events.of_type("stage_retry")
    assert not any("Kept the work" in e.data["reason"] for e in events.of_type("stage_repaired"))


def test_a_plan_without_a_ledger_is_still_retried(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        ["a plan with no ledger", "still none", plan("R1"), execute("R1")],
        events=events,
    )
    assert CraftWorkflow().run(request).succeeded
    assert events.of_type("stage_retry")


def test_a_stage_that_cannot_produce_a_valid_output_fails_the_workflow(tmp_path):
    """Giving up on a stage needs a configured retry cap now (DR-030).

    Without one the runner keeps handing the parser's complaint back for as
    long as the user lets it, which is what `test_format_retries_are_unlimited`
    covers in tests/test_limits.py.
    """
    # Each attempt is followed by one in-place repair, so twice the replies.
    request = _request(tmp_path, ["no ledger"] * 6)
    workflow = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=WorkflowBounds(max_format_retries=2)
    )
    outcome = workflow.run(request)
    assert not outcome.succeeded
    assert outcome.stop_reason == "stage_failed"
    assert "plan stage failed" in outcome.answer
    assert "after 3 attempt(s)" in outcome.answer


def test_a_rejected_stage_output_never_becomes_canonical_state(tmp_path):
    request = _request(
        tmp_path,
        ["bad plan text with no ledger", plan("R1"), execute("R1"), validate("R1")],
    )
    outcome = _validating().run(request)
    assert "bad plan text" not in outcome.artifacts["plan"]


# -- DR-009: bounds -------------------------------------------------------------


def test_the_loopback_cap_stops_the_workflow_and_is_not_a_success(tmp_path):
    failing = validate("R1", status="Failed", verdict="VERDICT: FAIL execute — nope")
    request = _request(
        tmp_path,
        [plan("R1"), execute("R1"), failing, execute("R1"), failing, execute("R1"), failing,
         execute("R1"), failing],
    )
    workflow = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=WorkflowBounds(max_validation_iterations=3)
    )
    outcome = workflow.run(request)
    assert not outcome.succeeded
    assert outcome.stop_reason == "attempts_exhausted"
    # A cap of 3 is three send-backs (DR-009, #8): four validation rounds, then a stop.
    assert "rejected the work 4 time(s)" in outcome.answer
    assert "the cap allows 3 send-back(s)" in outcome.answer
    assert len(request.events.of_type("loopback")) == 3
    assert "NOT complete" in outcome.answer


@pytest.mark.parametrize("cap", [1, 2, 3, 4])
def test_the_cap_is_the_number_of_send_backs(tmp_path, cap):
    """#8, DR-009: "how many times the verifying stage may send work back". A cap of N sends
    work back N times; the next rejection stops the run."""
    failing = validate("R1", status="Failed", verdict="VERDICT: FAIL execute — nope")
    script = [plan("R1"), execute("R1")] + [failing, execute("R1")] * cap + [failing]
    request = _request(tmp_path, script)
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=WorkflowBounds(max_validation_iterations=cap)
    ).run(request)
    assert outcome.stop_reason == "attempts_exhausted"
    assert len(request.events.of_type("loopback")) == cap
    assert f"rejected the work {cap + 1} time(s)" in outcome.answer


def test_only_the_rejection_at_the_cap_ends_the_run(tmp_path):
    """#191: the verdict that ends the run at the cap says so; the ones before it do not."""
    failing = validate("R1", status="Failed", verdict="VERDICT: FAIL execute — nope")
    request = _request(tmp_path, [plan("R1"), execute("R1"), failing, execute("R1"), failing])
    StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=WorkflowBounds(max_validation_iterations=1)
    ).run(request)
    verdicts = request.events.of_type("validation_verdict")
    assert [v.data["ends_run"] for v in verdicts] == [False, True]
    assert verdicts[1].message == "rejected; the send-back cap is reached"


def test_a_pass_within_the_cap_completes(tmp_path):
    """One send-back with a cap of 1, then a pass: completed (before #8 it stopped)."""
    failing = validate("R1", status="Failed", verdict="VERDICT: FAIL execute — nope")
    request = _request(tmp_path, [plan("R1"), execute("R1"), failing, execute("R1"),
                                  validate("R1")])
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE, VALIDATE), bounds=WorkflowBounds(max_validation_iterations=1)
    ).run(request)
    assert outcome.succeeded, outcome.answer


def _timed(tmp_path, script, durations, budget):
    """A run whose stages take *durations* seconds on a fake clock, one model call each."""
    now = [0.0]
    replies = list(zip(script, durations, strict=True))

    class Timed(ScriptedChatModel):
        def _next(self, messages, tools, max_output_tokens, reasoning_effort=None):
            self.requests.append({})
            text, duration = replies.pop(0)
            now[0] += duration
            return _answer(text)

    request = WorkflowRequest(prompt="add a retry helper", workspace=Workspace.at(tmp_path),
                              model=Timed([]), events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True))
    workflow = StagedWorkflow(CRAFT, (PLAN, EXECUTE, VALIDATE),
                              bounds=WorkflowBounds(time_budget_seconds=budget),
                              clock=lambda: now[0])
    return workflow.run(request)


def test_a_last_stage_that_overruns_the_budget_does_not_complete(tmp_path):
    """#4 (DR-009.c4): a 600 s budget, and a Validate that takes 3600 s and passes. The run
    used to end `completed` at 3620 s; it ends `time_budget_exhausted` when Validate returns."""
    outcome = _timed(tmp_path, [plan("R1"), execute("R1"), validate("R1")], [10, 10, 3600], 600.0)
    assert not outcome.succeeded
    assert outcome.stop_reason == "time_budget_exhausted"
    assert "ran out during the validate stage" in outcome.answer


def test_the_same_run_within_the_budget_completes(tmp_path):
    """#4, unchanged: the same stages within the budget complete."""
    outcome = _timed(tmp_path, [plan("R1"), execute("R1"), validate("R1")], [10, 10, 500], 600.0)
    assert outcome.stop_reason == "completed"


def test_a_last_stage_that_overruns_with_craft_s_shipped_stages_does_not_complete(tmp_path):
    """#4 with craft's shipped stages since DR-083 (Plan, Execute): Execute is the last stage, and
    one that overruns no longer ends `completed`."""
    now = [0.0]
    replies = [(plan("R1"), 10), (execute("R1"), 3600)]

    class Timed(ScriptedChatModel):
        def _next(self, messages, tools, max_output_tokens, reasoning_effort=None):
            self.requests.append({})
            text, duration = replies.pop(0)
            now[0] += duration
            return _answer(text)

    request = WorkflowRequest(prompt="add a retry helper", workspace=Workspace.at(tmp_path),
                              model=Timed([]), events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True))
    outcome = StagedWorkflow(CRAFT, (PLAN, EXECUTE),
                             bounds=WorkflowBounds(time_budget_seconds=600.0),
                             clock=lambda: now[0]).run(request)
    assert outcome.stop_reason == "time_budget_exhausted"


def test_the_time_budget_stops_the_workflow_and_is_not_a_success(tmp_path):
    ticks = itertools.count(0, 1000)  # every check advances 1000 seconds
    request = _request(tmp_path, [plan("R1"), execute("R1"), validate("R1")])
    workflow = StagedWorkflow(
        CRAFT,
        (PLAN, EXECUTE, VALIDATE),
        bounds=WorkflowBounds(time_budget_seconds=1.0),
        clock=lambda: next(ticks),
    )
    outcome = workflow.run(request)
    assert not outcome.succeeded
    assert outcome.stop_reason == "time_budget_exhausted"
    assert "time budget" in outcome.answer


def test_the_two_bounds_are_reported_distinctly(tmp_path):
    assert IterationBudgetExhausted("x").__class__ is not TimeBudgetExhausted
    assert issubclass(IterationBudgetExhausted, Exception)


def test_the_bounds_are_announced_when_the_workflow_starts(tmp_path):
    """DR-030: an Adapter is told there is no bound, not shown the -1 sentinel."""
    events = RecordingEventSink()
    request = _request(
        tmp_path, [plan("R1"), execute("R1"), validate("R1")], events=events
    )
    _validating().run(request)
    started = events.of_type("workflow_started")[0].data
    assert started["max_validation_iterations"] is None
    assert started["time_budget_seconds"] is None
    assert started["unlimited"] is True


def test_configured_bounds_are_announced_as_numbers(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path, [plan("R1"), execute("R1"), validate("R1")], events=events
    )
    StagedWorkflow(
        CRAFT,
        (PLAN, EXECUTE, VALIDATE),
        bounds=WorkflowBounds(max_validation_iterations=3, time_budget_seconds=60.0),
    ).run(request)
    started = events.of_type("workflow_started")[0].data
    assert started["max_validation_iterations"] == 3
    assert started["time_budget_seconds"] == 60.0
    assert started["unlimited"] is False


def test_every_tier_is_unbounded_by_default_and_bounded_per_tier(tmp_path):
    """DR-030: the per-tier sections stay, the per-tier default numbers go."""
    from logic.tuning import TierBounds, Tuning

    assert DEFAULT_BOUNDS.unlimited
    for tier in ("spark", "craft", "forge"):
        assert Tuning().bounds(tier) == TierBounds()

    # And a repo can still bound one tier without touching the other.
    tuning = Tuning.from_mapping({"craft": {"max_tool_rounds": 7}})
    assert tuning.bounds("craft").max_tool_rounds == 7
    assert tuning.bounds("spark").max_tool_rounds == UNLIMITED


def test_forge_has_no_validation_stage_either(tmp_path):
    model = ScriptedChatModel([_answer(t) for t in ("Use a decorator.", plan("R1"), execute("R1"))])
    outcome = ForgeWorkflow().run(
        WorkflowRequest(
            prompt="restructure retries",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    assert outcome.succeeded
    assert [step["stage"] for step in outcome.route] == ["design", "plan", "execute"]


# -- loopback routing -------------------------------------------------------------


def test_loopback_returns_to_the_named_stage(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1"),
            execute("R1"),
            validate("R1", verdict="VERDICT: FAIL plan — the plan is wrong"),
            plan("R1"),
            execute("R1"),
            validate("R1"),
        ],
        events=events,
    )
    assert _validating().run(request).succeeded
    assert events.of_type("loopback")[0].data["target"] == PLAN


def test_craft_routes_a_design_loopback_to_a_stage_it_actually_has(tmp_path):
    events = RecordingEventSink()
    request = _request(
        tmp_path,
        [
            plan("R1"),
            execute("R1"),
            validate("R1", verdict="VERDICT: FAIL design — architecture is wrong"),
            execute("R1"),
            validate("R1"),
        ],
        events=events,
    )
    assert _validating().run(request).succeeded
    assert events.of_type("loopback")[0].data["target"] == EXECUTE


def test_a_retried_stage_is_told_what_it_already_tried(tmp_path):
    model = ScriptedChatModel(
        [
            _answer(t)
            for t in (
                plan("R1"),
                execute("R1"),
                validate("R1", verdict="VERDICT: FAIL execute — missing the error path"),
                execute("R1"),
                validate("R1"),
            )
        ]
    )
    _validating().run(
        WorkflowRequest(
            prompt="p",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    retried_prompt = model.requests[3]["messages"][-1]["content"]
    assert "Why this was sent back" in retried_prompt
    assert "missing the error path" in retried_prompt
    assert "Earlier attempts" in retried_prompt


# -- DR-008: stage permissions ------------------------------------------------------


def test_the_validation_stage_has_no_edit_tool_in_its_schema(tmp_path):
    """Validate may write scratch scripts (confined, see
    test_the_validation_stage_writes_only_scratch_scripts) but never edit."""
    model = ScriptedChatModel(
        [_answer(t) for t in (plan("R1"), execute("R1"), validate("R1"))]
    )
    _validating().run(
        WorkflowRequest(
            prompt="p",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    validate_tools = {
        entry["function"]["name"] for entry in model.requests[2]["tools"]
    }
    assert "edit_file" not in validate_tools
    assert "read_file" in validate_tools


def test_the_planning_stage_is_read_only(tmp_path):
    assert not STAGES[PLAN].can_write


def test_the_planning_stage_cannot_write_through_the_shell(tmp_path):
    """Plan once rewrote agent.py with `cat > agent.py` (DR-085)."""
    from logic.common.workspace import Workspace
    from logic.workflows.stages import StageAgent

    (tmp_path / "agent.py").write_text("old\n", encoding="utf-8")
    stage = StageAgent(
        STAGES[PLAN], workspace=Workspace.at(tmp_path), model=ScriptedChatModel([])
    )
    run = stage._tools["run_command"].fn
    refused = run(
        command="cat > agent.py << 'EOF'\nnew\nEOF", workspace=Workspace.at(tmp_path)
    )
    assert refused.startswith("Refused: Plan does not change files")
    assert (tmp_path / "agent.py").read_text(encoding="utf-8") == "old\n"
    assert "old" in run(command="cat agent.py", workspace=Workspace.at(tmp_path))


def test_design_is_told_its_note_is_its_reply(tmp_path):
    """Design wrote its note to DESIGN.md six times over (DR-085)."""
    from logic.workflows.stages import StageAgent

    stage = StageAgent(
        STAGES[DESIGN], workspace=Workspace.at(tmp_path), model=ScriptedChatModel([])
    )
    refused = stage._tools["run_command"].fn(
        command="cat > DESIGN.md << 'EOF'\nnote\nEOF", workspace=Workspace.at(tmp_path)
    )
    assert "Your design note is your reply" in refused
    assert not (tmp_path / "DESIGN.md").exists()


def test_files_changed_are_tracked_through_the_write_tools(tmp_path):
    """The runner instruments its own cloned registry (DR-008)."""
    target = tmp_path / "thing.py"
    target.write_text("old\n", encoding="utf-8")

    from logic.inference.types import ToolCall

    editing = ScriptedChatModel(
        [
            _answer(plan("R1")),
            # The execute stage edits the file, then reports.
            CompletionResult(
                tool_calls=(
                    ToolCall(
                        id="c1",
                        name="edit_file",
                        arguments={
                            "path": "thing.py",
                            "edits": [{"old_str": "old", "new_str": "new"}],
                        },
                        raw_arguments="{}",
                    ),
                )
            ),
            _answer(execute("R1")),
            _answer(validate("R1")),
        ]
    )
    outcome = _validating().run(
        WorkflowRequest(
            prompt="p",
            workspace=Workspace.at(tmp_path),
            model=editing,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    assert target.read_text() == "new\n"
    assert outcome.files_changed == ("thing.py",)


def test_changed_files_are_structured_data_not_answer_prose(tmp_path):
    """Rendered once, by the Adapter, from the outcome field — and kept out of
    session history, which would otherwise replay a file listing every turn."""
    target = tmp_path / "thing.py"
    target.write_text("old\n", encoding="utf-8")
    from logic.inference.types import ToolCall

    model = ScriptedChatModel(
        [
            _answer(plan("R1")),
            CompletionResult(
                tool_calls=(
                    ToolCall(
                        id="c1",
                        name="edit_file",
                        arguments={
                            "path": "thing.py",
                            "edits": [{"old_str": "old", "new_str": "new"}],
                        },
                        raw_arguments="{}",
                    ),
                )
            ),
            _answer(execute("R1")),
            _answer(validate("R1")),
        ]
    )
    outcome = _validating().run(
        WorkflowRequest(
            prompt="p",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    assert outcome.files_changed == ("thing.py",)
    assert "Files changed" not in outcome.answer
    assert "thing.py" not in outcome.answer


def test_validate_scratch_scripts_are_removed_and_not_reported(tmp_path):
    from logic.inference.types import ToolCall
    from logic.workflows.stages import VALIDATE_SCRATCH_DIRECTORY

    script_call = CompletionResult(
        content="",
        finish_reason="tool_calls",
        tool_calls=(
            ToolCall(
                id="w",
                name="write_file",
                arguments={
                    "path": f"{VALIDATE_SCRATCH_DIRECTORY}/check.py",
                    "content": "print('ok')\n",
                },
            ),
        ),
        usage=Usage(prompt_tokens=1, completion_tokens=1),
    )
    request = WorkflowRequest(
        prompt="add a retry helper",
        workspace=Workspace.at(tmp_path),
        model=ScriptedChatModel(
            [
                _answer(plan("R1")),
                _answer(execute("R1")),
                script_call,
                _answer(validate("R1")),
            ]
        ),
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
    )
    outcome = _validating().run(request)

    assert outcome.succeeded
    assert not (tmp_path / VALIDATE_SCRATCH_DIRECTORY).exists()
    assert not any(VALIDATE_SCRATCH_DIRECTORY in str(f) for f in outcome.files_changed)


def test_a_later_validation_pass_reruns_earlier_checks(tmp_path):
    from logic.inference.types import ToolCall
    from logic.workflows.staged import EARLIER_CHECKS_NOTICE
    from logic.workflows.stages import VALIDATE_SCRATCH_DIRECTORY

    script_call = CompletionResult(
        content="",
        finish_reason="tool_calls",
        tool_calls=(
            ToolCall(
                id="w",
                name="write_file",
                arguments={
                    "path": f"{VALIDATE_SCRATCH_DIRECTORY}/check_rows.py",
                    "content": "print('two spans in one row')\n",
                },
            ),
        ),
        usage=Usage(prompt_tokens=1, completion_tokens=1),
    )
    seen: list[bool] = []
    model = ScriptedChatModel(
        [
            _answer(plan("R1")),
            _answer(execute("R1")),
            script_call,
            _answer(
                validate(
                    "R1", status="Failed", verdict="VERDICT: FAIL execute — misses a rule"
                )
            ),
            _answer(execute("R1")),
            _answer(validate("R1")),
        ]
    )
    original = model._next

    def recording_next(*args, **kwargs):
        seen.append(
            (tmp_path / VALIDATE_SCRATCH_DIRECTORY / "earlier_check_rows.py").exists()
        )
        return original(*args, **kwargs)

    model._next = recording_next
    request = WorkflowRequest(
        prompt="add a retry helper",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
    )
    outcome = _validating().run(request)

    assert outcome.succeeded
    # Absent while the first pass ran, back for the pass after the loopback.
    assert seen == [False, False, False, False, False, True]
    last_prompt = str(model.requests[-1]["messages"])
    assert EARLIER_CHECKS_NOTICE.split(".")[0] in last_prompt
    assert not (tmp_path / VALIDATE_SCRATCH_DIRECTORY).exists()


def test_one_approving_validation_ends_the_run(tmp_path):
    """DR-068: no second, confirming validation pass after an approval."""
    events = RecordingEventSink()
    request = _request(
        tmp_path, [plan("R1"), execute("R1"), validate("R1")], events=events
    )
    outcome = _validating().run(request)

    assert outcome.succeeded
    starts = [event.data["stage"] for event in events.of_type("stage_started")]
    assert starts == [PLAN, EXECUTE, VALIDATE]


# -- DR-038: the outcome carries the final ledger ------------------------------


def test_the_outcome_carries_the_ledger_as_the_validator_left_it(tmp_path):
    """DR-038: what a reviewer reads to see why a run counts as done."""
    request = _request(
        tmp_path, [plan("R1", "R2"), execute("R1", "R2"), validate("R1", "R2")]
    )
    outcome = _validating().run(request)
    assert [item["id"] for item in outcome.requirements] == ["R1", "R2"]
    assert {item["status"] for item in outcome.requirements} == {"Verified"}


# -- DR-045: a person reviews the plan before anything is changed ---------------


class _ScriptedReviewer:
    """A PlanReviewGate that answers from a script and records what it saw."""

    def __init__(self, *decisions):
        from logic.workflows.review import PlanDecision  # noqa: F401

        self._decisions = list(decisions)
        self.seen = []

    def review(self, review):
        self.seen.append(review)
        return self._decisions.pop(0)


def _reviewed(tmp_path, script, reviewer):
    from dataclasses import replace

    return replace(_request(tmp_path, script), plan_review=reviewer)


def test_an_approved_plan_goes_on_to_execute(tmp_path):
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(PlanDecision.approve())
    outcome = _validating().run(
        _reviewed(tmp_path, [plan("R1"), execute("R1"), validate("R1")], reviewer)
    )
    assert outcome.succeeded
    (seen,) = reviewer.seen
    assert "REQUIREMENTS STATUS" in seen.plan
    assert [item["id"] for item in seen.requirements] == ["R1"]


def test_a_plan_sent_back_is_planned_again_with_the_reviewer_s_words(tmp_path):
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(
        PlanDecision.revise("use a dataclass, not a dict"), PlanDecision.approve()
    )
    request = _reviewed(
        tmp_path, [plan("R1"), plan("R1"), execute("R1"), validate("R1")], reviewer
    )
    outcome = _validating().run(request)
    assert outcome.succeeded
    assert [seen.pass_number for seen in reviewer.seen] == [1, 2]
    second_plan_prompt = request.model.requests[1]["messages"][-1]["content"]
    assert "use a dataclass, not a dict" in second_plan_prompt


def test_an_edited_plan_is_adopted_after_the_same_checks(tmp_path):
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(PlanDecision.edit(plan("R1", "R2")))
    request = _reviewed(
        tmp_path, [plan("R1"), execute("R1", "R2"), validate("R1", "R2")], reviewer
    )
    outcome = _validating().run(request)
    assert outcome.succeeded
    assert [item["id"] for item in outcome.requirements] == ["R1", "R2"]


def test_an_edit_without_a_ledger_is_refused_and_asked_again(tmp_path):
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(
        PlanDecision.edit("just do it"), PlanDecision.approve()
    )
    outcome = _validating().run(
        _reviewed(tmp_path, [plan("R1"), execute("R1"), validate("R1")], reviewer)
    )
    assert outcome.succeeded
    assert reviewer.seen[1].problem
    assert reviewer.seen[0].problem == ""


def test_stopping_at_plan_review_changes_nothing_and_is_not_a_success(tmp_path):
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(PlanDecision.stop("not this approach"))
    outcome = _validating().run(
        _reviewed(tmp_path, [plan("R1")], reviewer)
    )
    assert outcome.stop_reason == "cancelled"
    assert not outcome.succeeded
    assert outcome.files_changed == ()


def _replanned_after_execute_wrote(tmp_path, *decisions, **request_fields):
    """Plan review on; Execute writes retry.py; Validate sends the work back to
    Plan, so the plan is reviewed a second time with the file on disk (#37)."""
    reviewer = _ScriptedReviewer(*decisions)
    model = ScriptedChatModel(
        [
            _answer(plan("R1")),
            CompletionResult(
                content="",
                finish_reason="tool_calls",
                usage=Usage(),
                tool_calls=(
                    ToolCall(
                        id="w",
                        name="write_file",
                        arguments={"path": "retry.py", "content": "def retry(): pass\n"},
                    ),
                ),
            ),
            _answer(execute("R1")),
            _answer(
                validate("R1", status="Failed", verdict="VERDICT: FAIL plan — the approach is wrong")
            ),
            _answer(plan("R1")),
        ]
    )
    request = WorkflowRequest(
        prompt="add retry",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        plan_review=reviewer,
        **request_fields,
    )
    return _validating().run(request), reviewer


def test_a_stop_at_a_re_plan_review_names_the_files_already_changed(tmp_path):
    """DR-045.c10 (#37), c17: after a loopback, Execute has written; the stop says so."""
    from logic.workflows.review import PlanDecision

    outcome, _ = _replanned_after_execute_wrote(
        tmp_path, PlanDecision.approve(), PlanDecision.stop("not this")
    )
    assert outcome.stop_reason == "cancelled"
    assert not outcome.succeeded
    assert outcome.files_changed == ("retry.py",)
    assert (tmp_path / "retry.py").exists()
    assert "before anything was changed" not in outcome.answer
    assert "retry.py" in outcome.answer
    assert "Files a shell command changed are not listed" in outcome.answer
    assert "Review them with /diff; /undo puts back what it can." in outcome.answer
    assert "not this" in outcome.answer


def test_a_stop_says_how_to_review_in_the_adapter_s_own_words(tmp_path):
    """DR-045.c15/c16 (#105): the files, then the driving Adapter's words, not /diff."""
    from logic.workflows.review import PlanDecision

    words = 'Review them with "See the diff" below.'
    outcome, _ = _replanned_after_execute_wrote(
        tmp_path, PlanDecision.approve(), PlanDecision.stop("not this"), review_changes=words
    )
    assert outcome.stop_reason == "cancelled"
    assert f"1 file(s) were already changed: retry.py. {words}" in outcome.answer
    assert "/diff" not in outcome.answer and "/undo" not in outcome.answer


def test_a_stop_with_no_words_for_review_still_names_the_files(tmp_path):
    """#105: an Adapter that gives no words (empty) still gets the file list."""
    from logic.workflows.review import PlanDecision

    outcome, _ = _replanned_after_execute_wrote(
        tmp_path, PlanDecision.approve(), PlanDecision.stop("not this"), review_changes=""
    )
    assert "1 file(s) were already changed: retry.py. Files a shell command" in outcome.answer
    assert "/diff" not in outcome.answer and "/undo" not in outcome.answer


def test_a_stop_between_stages_says_the_adapter_s_words(tmp_path, monkeypatch):
    """DR-045.c16 (#105) for `_check_cancelled`: the stop is asked for once Execute
    has finished, so the runner, not the agent, ends the run."""
    from logic.common.cancel import CancelToken

    cancel = CancelToken()

    class StopsWhenExecuteFinishes(RecordingEventSink):
        def emit(self, event):
            super().emit(event)
            if event.type == "stage_finished" and event.data.get("stage") == EXECUTE:
                cancel.request("stopped from the test")

    checked: list[str] = []
    original = StagedWorkflow._check_cancelled

    def spy(request, stage, memory):
        try:
            original(request, stage, memory)
        except Exception:
            checked.append(stage)
            raise

    monkeypatch.setattr(StagedWorkflow, "_check_cancelled", staticmethod(spy))
    model = ScriptedChatModel(
        [
            _answer(plan("R1")),
            CompletionResult(
                content="",
                finish_reason="tool_calls",
                usage=Usage(),
                tool_calls=(
                    ToolCall(
                        id="w",
                        name="write_file",
                        arguments={"path": "retry.py", "content": "def retry(): pass\n"},
                    ),
                ),
            ),
            _answer(execute("R1")),
        ]
    )
    request = WorkflowRequest(
        prompt="add retry",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=StopsWhenExecuteFinishes(),
        approval_gate=RecordingApprovalGate(default=True),
        cancel=cancel,
        review_changes="Use the Changes panel.",
    )
    outcome = CraftWorkflow().run(request)
    assert checked, "the stop did not come from _check_cancelled"
    assert outcome.stop_reason == "cancelled"
    assert "1 file(s) were already changed: retry.py. Use the Changes panel." in outcome.answer
    assert "/diff" not in outcome.answer and "/undo" not in outcome.answer


def test_the_re_plan_review_shows_the_files_already_changed(tmp_path):
    """The card reads `files_changed`: none for the first plan, retry.py after a loopback."""
    from logic.workflows.review import PlanDecision

    _, reviewer = _replanned_after_execute_wrote(
        tmp_path, PlanDecision.approve(), PlanDecision.stop()
    )
    assert [seen.files_changed for seen in reviewer.seen] == [(), ("retry.py",)]
    assert [seen.pass_number for seen in reviewer.seen] == [1, 2]


def test_a_re_plan_sent_back_after_execute_tells_the_model_what_is_on_disk(tmp_path):
    """#37: the reviewer's words go to Plan with the files already changed, not
    "before anything is done"."""
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(
        PlanDecision.approve(), PlanDecision.revise("keep it small"), PlanDecision.stop()
    )
    model = ScriptedChatModel(
        [
            _answer(plan("R1")),
            CompletionResult(
                content="",
                finish_reason="tool_calls",
                usage=Usage(),
                tool_calls=(
                    ToolCall(id="w", name="write_file",
                             arguments={"path": "retry.py", "content": "x = 1\n"}),
                ),
            ),
            _answer(execute("R1")),
            _answer(validate("R1", status="Failed", verdict="VERDICT: FAIL plan — wrong approach")),
            _answer(plan("R1")),
            _answer(plan("R1")),
        ]
    )
    request = WorkflowRequest(
        prompt="add retry",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        plan_review=reviewer,
    )
    _validating().run(request)
    third_plan_prompt = model.requests[-1]["messages"][-1]["content"]
    assert "keep it small" in third_plan_prompt
    assert "before anything is done" not in third_plan_prompt
    assert "already changed by this run: retry.py" in third_plan_prompt
    assert "Files a shell command changed are not listed" in third_plan_prompt


def test_a_stop_after_execute_ran_a_command_never_says_nothing_changed(tmp_path):
    """#37, round 6: a shell command's changes are not tracked, so "Execute has run"
    decides, not the list of files written."""
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(PlanDecision.approve(), PlanDecision.stop("not this"))
    model = ScriptedChatModel(
        [
            _answer(plan("R1")),
            CompletionResult(
                content="",
                finish_reason="tool_calls",
                usage=Usage(),
                tool_calls=(
                    ToolCall(id="c", name="run_command",
                             arguments={"command": "echo hi > made.txt"}),
                ),
            ),
            _answer(execute("R1")),
            _answer(validate("R1", status="Failed", verdict="VERDICT: FAIL plan — wrong approach")),
            _answer(plan("R1")),
        ]
    )
    request = WorkflowRequest(
        prompt="run the build, without changing any files",
        workspace=Workspace.at(tmp_path),
        model=model,
        events=RecordingEventSink(),
        approval_gate=RecordingApprovalGate(default=True),
        plan_review=reviewer,
    )
    outcome = _validating().run(request)
    assert (tmp_path / "made.txt").exists()
    assert outcome.files_changed == ()
    assert outcome.stop_reason == "cancelled"
    assert "before anything was changed" not in outcome.answer
    assert "Execute has already run, so files may have changed" in outcome.answer
    assert "Files a shell command changed are not listed" not in outcome.answer
    assert [seen.after_execute for seen in reviewer.seen] == [False, True]


def test_the_revise_feedback_says_execute_ran_when_no_file_is_listed():
    from logic.common.memory import RequestMemory
    from logic.workflows.staged import _revision_feedback

    memory = RequestMemory("p")
    assert "before anything is done" in _revision_feedback("smaller", memory, executed=False)
    after = _revision_feedback("smaller", memory, executed=True)
    assert "before anything is done" not in after
    assert "Execute has already run" in after and "smaller" in after


def test_a_stop_at_the_first_plan_review_still_says_nothing_changed(tmp_path):
    from logic.workflows.review import PlanDecision

    reviewer = _ScriptedReviewer(PlanDecision.stop("not this approach"))
    outcome = _validating().run(_reviewed(tmp_path, [plan("R1")], reviewer))
    assert outcome.answer == (
        "Stopped at plan review, before anything was changed. not this approach"
    )
    assert reviewer.seen[0].files_changed == ()


def test_without_a_reviewer_nothing_waits(tmp_path):
    outcome = _validating().run(
        _request(tmp_path, [plan("R1"), execute("R1"), validate("R1")])
    )
    assert outcome.succeeded


def test_the_outcome_records_the_route_with_every_loopback(tmp_path):
    """A finished run's card draws this: which stages ran, and each send-back."""
    model = ScriptedChatModel(
        [
            _answer(t)
            for t in (
                plan("R1"),
                execute("R1"),
                validate("R1", status="Failed", verdict="VERDICT: FAIL execute — R1 is untested"),
                execute("R1"),
                validate("R1"),
            )
        ]
    )
    outcome = _validating().run(
        WorkflowRequest(
            prompt="p",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    steps = [(item["kind"], item["stage"]) for item in outcome.route]
    assert steps == [
        ("stage", "plan"),
        ("stage", "execute"),
        ("stage", "validate"),
        ("loopback", "execute"),
        ("stage", "execute"),
        ("stage", "validate"),
    ]
    loopback = outcome.route[3]
    assert "untested" in loopback["detail"]
    assert loopback["unmet"] == "R1"


# -- forge: the same runner with a Design stage in front (DR-054) -----------------


def test_forge_runs_design_first_and_hands_its_note_to_the_later_stages(tmp_path):
    model = ScriptedChatModel(
        [
            _answer(t)
            for t in ("Use a decorator.", plan("R1"), execute("R1"), validate("R1"))
        ]
    )
    outcome = ForgeWorkflow().run(
        WorkflowRequest(
            prompt="restructure retries",
            workspace=Workspace.at(tmp_path),
            model=model,
            events=RecordingEventSink(),
            approval_gate=RecordingApprovalGate(default=True),
        )
    )
    assert outcome.succeeded
    assert outcome.artifacts["design_doc"] == "Use a decorator."
    for later in (1, 2):
        assert "Use a decorator." in model.requests[later]["messages"][-1]["content"]


def test_forge_writes_no_decision_record(tmp_path):
    request = _request(
        tmp_path,
        ["Use a decorator.", plan("R1"), execute("R1"), validate("R1")],
    )
    ForgeWorkflow().run(request)
    assert not (tmp_path / "docs").exists()


# -- a request to change nothing (DR-085) -----------------------------------------


def test_a_request_to_change_nothing_is_recognised():
    from logic.workflows.staged import asks_for_no_changes

    assert asks_for_no_changes("Explain how agent.py works. Do not change any files.")
    assert asks_for_no_changes("what does it do? don't modify the code")
    assert asks_for_no_changes("No changes please, just tell me")
    assert not asks_for_no_changes("Don't edit anything in harness/ or run.py")
    assert not asks_for_no_changes("Make it cleaner without changing what it answers")
    assert not asks_for_no_changes("make it use less energy")


def test_execute_is_not_pushed_to_change_files_it_was_told_to_leave(
    tmp_path, monkeypatch
):
    from logic.workflows import stages

    monkeypatch.setattr(stages, "EXECUTE_REQUIRES_CHANGES", True)
    events = RecordingEventSink()
    request = _request(tmp_path, [plan("R1"), execute("R1")], events=events)
    request = WorkflowRequest(
        prompt="Explain how agent.py works. Do not change any files.",
        workspace=request.workspace,
        model=request.model,
        events=events,
        approval_gate=request.approval_gate,
    )
    assert CraftWorkflow().run(request).succeeded
    assert not [
        e for e in events.of_type("agent_nudged") if "none were made" in e.message
    ]


# -- #4 part 2: the time budget stops a stage in the middle -----------------


class _Clocked(ScriptedChatModel):
    """Replays *script*; each reply costs its seconds on the shared fake clock, spread over its
    streamed pieces, so a deadline can fall in the middle of a reply."""

    def __init__(self, script, now, *, on_reply=None):
        super().__init__([reply for reply, _ in script])
        self._costs = [cost for _, cost in script]
        self._now = now
        self.pieces = 0
        self._on_reply = on_reply

    def stream(self, messages, *, tools=None, max_output_tokens=None, reasoning_effort=None):
        from logic.inference.types import StreamChunk

        result = self._next(messages, tools, max_output_tokens, reasoning_effort)
        cost = self._costs.pop(0)
        if self._on_reply is not None:
            self._on_reply(len(self.requests))
        pieces = [result.content[i:i + 10] for i in range(0, len(result.content), 10)] or [""]
        for piece in pieces:
            self._now[0] += cost / len(pieces)
            self.pieces += 1
            if piece:
                yield StreamChunk(content=piece)
        yield StreamChunk(result=result)


def _budget_run(tmp_path, script, budget, *, on_reply=None, stages=(PLAN, EXECUTE)):
    from logic.common.changes import ChangeJournal

    now = [0.0]
    model = _Clocked(script, now, on_reply=on_reply)
    events = RecordingEventSink()
    workspace = Workspace.at(tmp_path)
    request = WorkflowRequest(prompt="add a retry helper", workspace=workspace, model=model,
                              events=events, approval_gate=RecordingApprovalGate(default=True),
                              journal=ChangeJournal(workspace))
    if on_reply is not None:
        model._on_reply = lambda n: on_reply(n, request)
    outcome = StagedWorkflow(CRAFT, stages, bounds=WorkflowBounds(time_budget_seconds=budget),
                             clock=lambda: now[0]).run(request)
    return outcome, model, events


def _write(cid: str, path: str) -> CompletionResult:
    from logic.inference.types import ToolCall

    return CompletionResult(content="", finish_reason="tool_calls", usage=Usage(),
                            tool_calls=(ToolCall(id=cid, name="write_file",
                                                 arguments={"path": path, "content": "x = 1\n"}),))


def _read(cid: str, path: str) -> CompletionResult:
    from logic.inference.types import ToolCall

    return CompletionResult(content="", finish_reason="tool_calls", usage=Usage(),
                            tool_calls=(ToolCall(id=cid, name="read_file", arguments={"path": path}),))


def test_the_time_budget_stops_a_stage_between_rounds(tmp_path):
    """#4 (DR-009.c3, CODE.time-budget-in-stage): a 10 s budget; Execute's first two rounds take
    6 s each. The stage stops before its third round, as a person's stop stops it, and the run
    ends `time_budget_exhausted`, naming what was kept and the file already changed."""
    outcome, model, events = _budget_run(
        tmp_path,
        [(_answer(plan("R1")), 1), (_write("e1", "a.py"), 6), (_read("e2", "a.py"), 6),
         (_answer(execute("R1")), 1)],
        10.0,
    )
    assert outcome.stop_reason == "time_budget_exhausted"
    assert len(model.requests) == 3  # the third Execute round is never asked for
    assert "ran out during the execute stage" in outcome.answer
    assert "Kept so far: plan." in outcome.answer
    assert "1 file(s) were already changed: a.py." in outcome.answer
    (stopped,) = events.of_type("agent_cancelled")
    assert stopped.data["cause"] == "time_budget"
    assert stopped.data["reason"] == "the time budget ran out"
    assert stopped.message == "the time budget ran out"


def test_the_time_budget_abandons_a_streaming_reply(tmp_path):
    """#4: a reply still streaming when the budget runs out is abandoned there, as for a person's
    stop. Execute streams one long reply over 100 s against a 10 s budget."""
    long = execute("R1") + "\n\n" + "More detail. " * 200
    outcome, model, events = _budget_run(
        tmp_path, [(_answer(plan("R1")), 1), (_answer(long), 100)], 10.0)
    total = 1 + -(-len(long) // 10)
    assert outcome.stop_reason == "time_budget_exhausted"
    assert model.pieces < total  # the stream was not read to its end
    (stopped,) = events.of_type("agent_cancelled")
    assert stopped.data["cause"] == "time_budget" and stopped.data["kept"] is False


def test_a_person_s_stop_wins_over_the_time_budget(tmp_path):
    """#4: when the person asks to stop and the budget runs out in the same stage, the stop is
    the person's: `cancelled`, with their reason."""
    def stop_during_execute(n, request):
        if n == 2:
            request.cancel.request("you stopped this run from the dashboard")

    outcome, _, events = _budget_run(
        tmp_path,
        [(_answer(plan("R1")), 1), (_write("e1", "a.py"), 20), (_answer(execute("R1")), 1)],
        10.0, on_reply=stop_during_execute)
    assert outcome.stop_reason == "cancelled"
    (stopped,) = events.of_type("agent_cancelled")
    assert stopped.data["cause"] == ""


def test_a_stage_within_the_budget_runs_as_before(tmp_path):
    """#4, unchanged: the same rounds within the budget complete."""
    outcome, model, events = _budget_run(
        tmp_path,
        [(_answer(plan("R1")), 1), (_write("e1", "a.py"), 6), (_read("e2", "a.py"), 6),
         (_answer(execute("R1")), 1)],
        100.0,
    )
    assert outcome.stop_reason == "completed"
    assert len(model.requests) == 4
    assert not events.of_type("agent_cancelled")


def test_a_stage_the_budget_stopped_keeps_nothing_of_that_stage(tmp_path):
    """#4, Discussion #179 (3, as decided): like a person's stop in a staged run, the budget's
    stop keeps nothing of the stopped stage, neither its last finished reply nor the reply cut
    off mid-stream; the message names the finished stages' artifacts and the changed files."""
    from logic.inference.types import ToolCall

    first = CompletionResult(content="Looking at a.py first.", finish_reason="tool_calls",
                             usage=Usage(), tool_calls=(ToolCall(id="e1", name="write_file",
                                                                 arguments={"path": "a.py", "content": "x = 1\n"}),))
    outcome, _, events = _budget_run(
        tmp_path,
        [(_answer(plan("R1")), 1), (first, 6), (_answer("Cut off " * 300), 100)],
        10.0,
    )
    assert outcome.stop_reason == "time_budget_exhausted"
    assert "Looking at a.py first." not in outcome.answer
    assert "Cut off" not in outcome.answer
    assert outcome.answer == (
        "The time budget (10 seconds) ran out during the execute stage. The task is not complete. "
        "Kept so far: plan. 1 file(s) were already changed: a.py. "
        "Review them with /diff; /undo puts back what it can."
    )
    (stopped,) = events.of_type("agent_cancelled")
    assert stopped.data["kept"] is False


def test_a_call_that_ends_incomplete_past_the_budget_is_not_retried(tmp_path):
    """#4 (review): the budget runs out during a tool call, and the call then ends incomplete
    (here at `max_tool_rounds: 1`). The run ends `time_budget_exhausted` at once: no
    `stage_retry`, no pause."""
    from logic.common.changes import ChangeJournal

    now = [0.0]

    class Slow(RecordingEventSink):
        def emit(self, event):
            super().emit(event)
            if event.type == "tool_called":
                now[0] += 20

    model = _Clocked([(_answer(plan("R1")), 1), (_write("e1", "a.py"), 1)], now)
    events = Slow()
    workspace = Workspace.at(tmp_path)
    request = WorkflowRequest(prompt="add a retry helper", workspace=workspace, model=model,
                              events=events, approval_gate=RecordingApprovalGate(default=True),
                              journal=ChangeJournal(workspace))
    outcome = StagedWorkflow(
        CRAFT, (PLAN, EXECUTE),
        bounds=WorkflowBounds(time_budget_seconds=10.0, max_tool_rounds=1),
        clock=lambda: now[0], pause=lambda cancel, seconds: None,
    ).run(request)
    assert outcome.stop_reason == "time_budget_exhausted"
    assert not events.of_type("stage_retry")


def test_whose_stop_it_is_is_decided_once():
    """#4 (review): the stage's stop says whose it is the first time it reads as requested, so a
    person's stop arriving after the budget stopped the stage does not change the cause."""
    from logic.common.cancel import CancelToken
    from logic.workflows.staged import TIME_BUDGET_REASON, _StageStop

    parent, expired = CancelToken(), [False]
    stop = _StageStop(parent, lambda: expired[0])
    assert not stop.requested and stop.cause == "" and stop.reason == ""
    expired[0] = True
    assert stop.requested and stop.cause == "time_budget" and stop.reason == TIME_BUDGET_REASON
    parent.request("ctrl-c")
    assert stop.cause == "time_budget" and stop.reason == TIME_BUDGET_REASON

    both = _StageStop(parent, lambda: True)
    assert both.requested and both.cause == "" and both.reason == "ctrl-c"


# -- #6: the plan's requirement text is the run's ------------------------------------


def _rewritten_execute() -> str:
    return (
        "Did the work.\n\n## REQUIREMENTS STATUS\n"
        "- R1 [Implemented] — documented that it may fail — Evidence: src/R1.py\n"
        "- R2 [Implemented] — Requirement R2 — Evidence: src/R2.py"
    )


def test_execute_cannot_rewrite_what_a_requirement_says(tmp_path):
    """DR-005.c5 (#6): Execute's status and evidence are adopted, its text is not; the
    difference is noted in its feedback, and the stage is not refused over it."""
    events = RecordingEventSink()
    request = _request(tmp_path, [plan("R1", "R2"), _rewritten_execute()], events=events)
    outcome = CraftWorkflow().run(request)
    assert outcome.succeeded
    assert [(r["id"], r["description"], r["status"], r["evidence"])
            for r in outcome.requirements] == [
        ("R1", "Requirement R1", "Implemented", "src/R1.py"),
        ("R2", "Requirement R2", "Implemented", "src/R2.py"),
    ]
    assert not events.of_type("stage_retry")
    finished = {e.data["stage"]: e.data for e in events.of_type("stage_finished")}
    assert finished["plan"]["feedback"] == ""
    assert finished["execute"]["feedback"] == (
        "requirement text is fixed by the plan: kept the planned text of R1"
    )
    assert [r["description"] for r in finished["execute"]["requirements"]] == [
        "Requirement R1", "Requirement R2"]


def test_validate_checks_the_planned_text_not_executes(tmp_path):
    """#6: what Validate is asked to check is the plan's promise."""
    model = ScriptedChatModel([_answer(t) for t in (
        plan("R1", "R2"), _rewritten_execute(), validate("R1", "R2"))])
    request = WorkflowRequest(
        prompt="add a retry helper", workspace=Workspace.at(tmp_path), model=model,
        events=RecordingEventSink(), approval_gate=RecordingApprovalGate(default=True))
    outcome = _validating().run(request)
    assert outcome.succeeded
    validate_prompt = str(model.requests[-1]["messages"])
    assert "R1 [Implemented] — Requirement R1" in validate_prompt
    assert "documented that it may fail" not in validate_prompt


def test_a_plan_run_again_may_reword_its_own_requirements(tmp_path):
    """The text is the plan's: Plan, sent back to, writes it anew (only later stages are held)."""
    reworded = plan("R1").replace("Requirement R1", "Requirement R1, reworded")
    request = _request(tmp_path, [
        plan("R1"), execute("R1"),
        validate("R1", status="Failed", verdict="VERDICT: FAIL plan — the plan missed a case"),
        reworded, execute("R1"), validate("R1")])
    outcome = _validating().run(request)
    assert outcome.succeeded
    assert outcome.requirements[0]["description"] == "Requirement R1, reworded"
