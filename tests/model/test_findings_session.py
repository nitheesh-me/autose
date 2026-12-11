"""Regression tests for the divergences the Session cluster's Lean model found.

Each asserts what the Decision Record says. They fail today, so each is a strict xfail: a fix
turns it into an unexpected pass, which fails the suite until the marker is removed. The
matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import time
from unittest.mock import patch

import pytest

from logic import persistence
from logic.common.changes import ChangeJournal, FileChange
from logic.common.memory import SessionMemory
from logic.common.workspace import Workspace
from logic.followups import suggest_follow_ups
from logic.inference.catalog import ModelInfo
from logic.inference.registry import Provider, register_provider
from logic.inference.settings import InferenceSettings
from logic.persistence import SessionRecord, SessionStoreError, TurnRecord
from logic.session import Session, Turn
from logic.tiers import SPARK
from logic.workflows import spark as spark_module
from tests.support import fakes

#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#50', 2: 'nitheesh-me/autose#51', 3: 'nitheesh-me/autose#52', 4: 'nitheesh-me/autose#53', 5: 'nitheesh-me/autose#54', 7: 'nitheesh-me/autose#56', 8: 'nitheesh-me/autose#66', 9: 'nitheesh-me/autose#101', 10: 'nitheesh-me/autose#102'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Session-{n} ({REPORTS.get(n, 'not filed')})")


def _writer(root):
    def write(path: str, content: bytes, workspace=None) -> str:
        (root / path).write_bytes(content)
        return "Wrote"

    return write


def test_round_trip_of_an_oversize_file_leaves_no_change(tmp_path):
    """DR-024.c5, fixed by nitheesh-me/autose#50 — `AutoSE.Session.Journal.back_to_start_leaves_nothing_past_the_cap`."""
    (tmp_path / "big.txt").write_bytes(b"ABCDEFGH")
    journal = ChangeJournal(Workspace(tmp_path), max_snapshot_bytes=4)
    write = journal.observe(_writer(tmp_path), tool="write_file")
    write("big.txt", b"ZZZZZZZZ")
    write("big.txt", b"ABCDEFGH")
    assert journal.changes == ()


def test_file_past_the_tracked_cap_is_reported(tmp_path):
    """DR-024.c12, fixed by nitheesh-me/autose#51 — `AutoSE.Session.Journal.past_file_cap_reported_not_restorable`."""
    for name in ("a", "b"):
        (tmp_path / name).write_bytes(b"old")
    journal = ChangeJournal(Workspace(tmp_path), max_tracked_files=1)
    write = journal.observe(_writer(tmp_path), tool="write_file")
    write("a", b"new")
    write("b", b"new")
    held = {change.path: change for change in journal.changes}
    assert "b" in held and not held["b"].restorable
    assert not journal.revert().complete


def test_ids_are_chronological_across_daylight_saving(monkeypatch):
    """DR-026.c4, fixed by nitheesh-me/autose#52 — `AutoSE.Session.Store.utc_ids_chronological`
    (before: `local_time_ids_not_chronological_before`). Both clocks are pinned to each instant,
    so the test reads the same whichever one `new_session_id` stamps with."""
    import calendar

    monkeypatch.setenv("TZ", "America/New_York")
    time.tzset()
    try:
        local, utc = time.localtime, time.gmtime
        start = calendar.timegm((2026, 11, 1, 0, 0, 0))
        earlier, later = start + 5 * 3600 + 30 * 60, start + 6 * 3600 + 10 * 60
        monkeypatch.setattr(time, "localtime", lambda *a: local(earlier))
        monkeypatch.setattr(time, "gmtime", lambda *a: utc(earlier))
        first = persistence.new_session_id()
        monkeypatch.setattr(time, "localtime", lambda *a: local(later))
        monkeypatch.setattr(time, "gmtime", lambda *a: utc(later))
        second = persistence.new_session_id()
    finally:
        monkeypatch.undo()
        time.tzset()
    assert first < second


@pytest.mark.parametrize("version", ["2.0", 0, -3, None])
def test_version_not_understood_is_refused(version):
    """DR-026.c7, fixed by nitheesh-me/autose#53 — `AutoSE.Session.Store.only_format_one_parsed`
    (before: `odd_versions_parsed_optimistically_before`)."""
    with pytest.raises(SessionStoreError):
        SessionRecord.from_dict({"version": version, "id": "x"})


def test_undone_content_is_capped():
    """DR-026.c11, fixed by nitheesh-me/autose#54 — `AutoSE.Session.Store.stored_content_capped`."""
    big = FileChange(path="bundle.js", before=b"a" * (300 * 1024), after=None)
    record = SessionRecord(
        id="x", turns=(TurnRecord(prompt="p", answer="a", tier="spark", undone=(big,)),)
    )
    kept = record.bounded().turns[0].undone[0]
    assert len(kept.before or b"") + len(kept.after or b"") <= (
        persistence.DEFAULT_MAX_STORED_CHANGE_BYTES
    )


def test_minus_one_session_history_means_no_limit():
    """DR-030.c1, fixed by nitheesh-me/autose#55: `-1` means no bound, not a crash or the default."""
    compressed: list[str] = []

    def compress(summary: str, exchange: str) -> str:
        compressed.append(exchange)
        return summary

    memory = SessionMemory(compress=compress, max_verbatim=-1, max_summary_chars=-1)
    six = [(f"q{i}", f"a{i}") for i in range(6)]  # more than the default of 4
    for prompt, answer in six:
        memory.record(prompt, answer)
    assert [(e.prompt, e.answer) for e in memory.exchanges] == six
    assert compressed == []  # nothing was folded into the summary

    long_summary = "s" * 2_500  # longer than the default cap of 2,000
    memory.restore(long_summary, six)
    assert memory.summary == long_summary
    assert [(e.prompt, e.answer) for e in memory.exchanges] == six


def test_change_past_the_cap_keeps_its_kind(tmp_path):
    """DR-026.c17, fixed by nitheesh-me/autose#101 — `AutoSE.Session.Store.dropped_content_keeps_kind`."""
    edited = FileChange(path="bundle.js", before=b"a" * 150_000, after=b"b" * 150_000)
    removed = FileChange(path="old.js", before=b"c" * 300_000, after=None)
    turn = TurnRecord(prompt="p", answer="a", tier="craft", changes=(edited, removed))
    store = persistence.FileSessionStore(tmp_path)
    store.save(SessionRecord(id="s1", turns=(turn,)))
    loaded = store.load("s1")
    assert loaded is not None
    assert [change.kind for change in loaded.turns[0].changes] == ["modified", "deleted"]


def test_explain_offered_for_a_tests_only_run():
    """DR-063.c4, fixed by nitheesh-me/autose#56 — `AutoSE.Session.FollowUps.explain_whatever_the_ending`."""
    turn = Turn(prompt="add a test for the parser", answer="Added one.", tier="craft",
                stop_reason="completed",
                changes=(FileChange(path="tests/test_parser.py", before=None, after=b"x"),))
    labels = [item.label for item in suggest_follow_ups(turn)]
    assert any(label.startswith("Explain what you changed in") for label in labels)


def test_unchecked_completed_run_suggests_only_unfinished_requirements():
    """DR-063.c3, fixed by nitheesh-me/autose#66 (DR amended) —
    `AutoSE.Session.FollowUps.unchecked_run_suggests_unfinished`."""
    def labels(status: str) -> list[str]:
        turn = Turn(prompt="add a date parser", answer="Done.", tier="craft",
                    stop_reason="completed",
                    requirements=({"id": "R1", "status": status,
                                   "description": "parse dates", "evidence": ""},))
        return [item.label for item in suggest_follow_ups(turn)]

    assert "Finish R1: parse dates" not in labels("Implemented")
    assert "Finish R1: parse dates" in labels("In Progress")


def _edit(path: str, old: str, new: str, call_id: str = "c1"):
    return fakes.tool_call("edit_file", call_id, path=path, edits=[{"old_str": old, "new_str": new}])


def test_undoing_the_later_run_first_makes_the_earlier_undo_possible(tmp_path):
    """DR-061.c10, fixed by nitheesh-me/autose#102 — `AutoSE.Session.Journal.later_advice_can_be_followed`.

    Run 2 grows `notes.txt` past the 2 MiB snapshot cap, so its change can never be undone. The
    refusal for run 1's change used to say to undo run 2's change first, which could never
    succeed, and every `/undo` picked run 2 again. Now the refusal says run 2's change cannot be
    undone, and `/undo` passes run 2 over and reaches run 1 (DR-024 as amended).
    """
    (tmp_path / "todo.txt").write_text("todo: v1\n")
    (tmp_path / "notes.txt").write_text("notes: v1\n")
    big = "notes: v2\n" + "x" * (3 * 1024 * 1024)
    model = fakes.ScriptedChatModel([
        fakes.calls(_edit("todo.txt", "v1", "v2"), _edit("notes.txt", "v1", "v2", "c2")),
        fakes.answer("Run 1 done."),
        fakes.calls(_edit("notes.txt", "notes: v2\n", big)),
        fakes.answer("Run 2 done."),
    ])
    register_provider(
        Provider(
            name="test-findings-undo",
            chat_model=lambda settings: model,
            catalog=type("_C", (), {"__init__": lambda s, x: None, "list_models": lambda s: ()}),
            is_local=True,
        ),
        replace=True,
    )
    session = Session(
        inference=InferenceSettings(
            base_url="http://test/v1", model="m", provider="test-findings-undo"
        ),
        workspace=Workspace.at(tmp_path),
        model_info=ModelInfo(name="m", context_length=262144, supports_tools=True),
        auto_classify=False,
        default_tier=SPARK,
    )
    # A spark turn changes one file (DR-003, #36); run 1 here changes two.
    with patch.object(spark_module, "SPARK_MAX_FILES", 2):
        session.run("bump todo.txt and notes.txt")
    session.run("append the log to notes.txt")
    too_large = "it is larger than the 2048 KiB AutoSE keeps for undo"
    ((_, why),) = session.undo_file(0, "notes.txt").skipped
    # No advice that can never be followed: run 2's own undo is refused for good.
    assert "first" not in why
    assert why == f"run 2 changed it afterwards, and that change cannot be undone: {too_large}"
    assert session.undo_file(1, "notes.txt").skipped == (("notes.txt", too_large),)
    # The whole-run undo is no longer stuck on run 2: it reaches run 1.
    report = session.undo_last_change()
    assert report is not None and report.turn == 0
    assert report.restored == ("todo.txt",)
    assert (tmp_path / "todo.txt").read_text() == "todo: v1\n"
