"""Regression tests for the divergences the Lean model found.

Each test asserts what the Decision Record says should happen. They fail today, so each is
marked `xfail(strict=True)` with its issue: a fix turns it into an unexpected pass, which fails
the suite until the marker is removed. The matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import io
import json
import urllib.error

import pytest

from logic.common.changes import ChangeJournal
from logic.common.context import ContextBudget
from logic.common.tools.editing import edit_file
from logic.common.workspace import Workspace
from logic.errors import ProviderContextLengthError
from logic.inference.ollama_chat import OllamaChatModel
from logic.persistence import FileSessionStore
from logic.requirements import Requirement, RequirementsFormatError, require_same_ids
from logic.workflows.verdict import derive_verdict


def finding(issue: str):
    return pytest.mark.xfail(strict=True, reason=f"model finding, nitheesh-me/autose{issue}")


LEDGER = [Requirement("R1", "divide() raises ValueError on zero", "Verified"),
          Requirement("R2", "a test covers the zero case", "Failed")]


def test_refused_pass_names_unmet_ids():
    """DR-005.c3 / DR-017.c8, fixed by nitheesh-me/autose#1 — `AutoSE.unmet_feedback_names_ids`."""
    verdict = derive_verdict("VERDICT: PASS — all good", LEDGER, available_targets=("plan", "execute"))
    assert not verdict.passed
    assert "R2" in verdict.feedback


def test_stage_is_read_from_its_slot_only():
    """DR-017.c13, fixed by nitheesh-me/autose#2 — `AutoSE.target_from_slot_only`."""
    verdict = derive_verdict("VERDICT: FAIL — the test for the plan parser fails", LEDGER,
                             available_targets=("plan", "execute"))
    assert verdict.target == "execute"


@finding("#3")
def test_missing_stage_goes_to_earliest():
    """DR-017.c12 — `AutoSE.craft_design_goes_to_execute`."""
    verdict = derive_verdict("VERDICT: FAIL design — rethink it", LEDGER,
                             available_targets=("plan", "execute"))
    assert verdict.target == "plan"


@finding("#6")
def test_downstream_cannot_rewrite_a_requirement():
    """DR-005.c5 — `AutoSE.description_rewrite_accepted`."""
    with pytest.raises(RequirementsFormatError):
        require_same_ids(
            [Requirement("R1", "divide() raises ValueError on zero", "Not Started")],
            [Requirement("R1", "documented that divide() may fail", "Implemented")],
        )


def test_overlapping_old_str_is_ambiguous(tmp_path):
    """DR-007.c3, fixed by nitheesh-me/autose#15 — `AutoSE.Tools.accepted_only_when_exactly_once`."""
    (tmp_path / "a.txt").write_text("}\n}\n}")
    result = edit_file("a.txt", [{"old_str": "}\n}", "new_str": "X"}], workspace=Workspace(tmp_path))
    assert result.startswith("Error")
    assert (tmp_path / "a.txt").read_text() == "}\n}\n}"


def test_undo_never_overwrites_a_mid_turn_edit(tmp_path):
    """DR-024.c7, fixed by nitheesh-me/autose#14 — `AutoSE.Session.Journal.mid_turn_edit_not_overwritten`."""
    path = tmp_path / "u.txt"
    path.write_text("X")
    journal = ChangeJournal(Workspace(tmp_path))

    def write(target: str, content: str, workspace=None) -> str:
        (tmp_path / target).write_text(content)
        return "Wrote"

    observed = journal.observe(write, tool="write_file")
    observed("u.txt", "Y")
    path.write_text("U")  # the person edits the file while the turn runs
    observed("u.txt", "Z")
    report = journal.revert()
    # Undo leaves the file as the turn ended instead of putting X back over the edit.
    assert report.restored == () and len(report.skipped) == 1
    assert path.read_text() == "Z"


def test_ollama_rate_limit_is_not_an_overflow():
    """DR-079.c1, fixed by nitheesh-me/autose#13 — `AutoSE.Retry.rate_limit_auth_server_never_overflow`."""
    exc = urllib.error.HTTPError("http://x", 429, "Too Many Requests", {},  # type: ignore[arg-type]
                                 io.BytesIO(b'{"error":"rate limit exceeded"}'))
    try:
        OllamaChatModel._raise_for_http_error(exc)
    except ProviderContextLengthError:
        pytest.fail("a 429 was read as a context overflow")


def test_one_malformed_session_costs_only_itself(tmp_path):
    """DR-026.c2, fixed by nitheesh-me/autose#11 — `AutoSE.Outcome.corruption_costs_one`."""
    (tmp_path / "bad.json").write_text(json.dumps({"version": 1, "id": "bad", "turns": [1]}))
    assert FileSessionStore(tmp_path).list() == ()


class _Chars:
    def estimate(self, messages):
        if isinstance(messages, dict):
            messages = [messages]
        return sum(len(str(m.get("content", ""))) for m in messages) // 4 + 1

    __call__ = estimate


def test_fit_keeps_the_newest_round_that_fits():
    """CODE.context-fit, fixed by nitheesh-me/autose#10 — `AutoSE.Context.follow_up_keeps_newest_round`."""
    budget = ContextBudget(context_limit=4000, reserved_output_tokens=0, safety_factor=1.0,
                           estimator=_Chars())
    messages = [
        {"role": "system", "content": "sys"},
        {"role": "user", "content": "old question"},
        {"role": "assistant", "content": "old answer"},
        {"role": "user", "content": "current request"},
        {"role": "assistant", "content": "", "tool_calls": [{"id": "1"}]},
        {"role": "tool", "content": "x" * 20000, "tool_call_id": "1"},
        {"role": "assistant", "content": "", "tool_calls": [{"id": "2"}]},
        {"role": "tool", "content": "small result", "tool_call_id": "2"},
    ]
    kept = [m["content"] for m in budget.prepare(messages).messages]
    assert "small result" in kept
