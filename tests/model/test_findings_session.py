"""Regression tests for the divergences the Session cluster's Lean model found.

Each asserts what the Decision Record says. They fail today, so each is a strict xfail: a fix
turns it into an unexpected pass, which fails the suite until the marker is removed. The
matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import time

import pytest

from logic import persistence
from logic.common.changes import ChangeJournal, FileChange
from logic.common.memory import SessionMemory
from logic.common.workspace import Workspace
from logic.followups import suggest_follow_ups
from logic.persistence import SessionRecord, SessionStoreError, TurnRecord
from logic.session import Turn

#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'nitheesh-me/autose#50', 2: 'nitheesh-me/autose#51', 3: 'nitheesh-me/autose#52', 4: 'nitheesh-me/autose#53', 5: 'nitheesh-me/autose#54', 7: 'nitheesh-me/autose#56', 8: 'nitheesh-me/autose#66', 9: 'nitheesh-me/autose#101'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Session-{n} ({REPORTS.get(n, 'not filed')})")


def _writer(root):
    def write(path: str, content: bytes, workspace=None) -> str:
        (root / path).write_bytes(content)
        return "Wrote"

    return write


@finding(1)
def test_round_trip_of_an_oversize_file_leaves_no_change(tmp_path):
    """DR-024.c5 — `AutoSE.Session.Journal.oversize_round_trip_leaves_change`."""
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


@finding(3)
def test_ids_are_chronological_across_daylight_saving(monkeypatch):
    """DR-026.c4 — `AutoSE.Session.Store.local_time_ids_not_chronological`."""
    import calendar

    monkeypatch.setenv("TZ", "America/New_York")
    time.tzset()
    try:
        real = time.localtime
        start = calendar.timegm((2026, 11, 1, 0, 0, 0))
        earlier, later = start + 5 * 3600 + 30 * 60, start + 6 * 3600 + 10 * 60
        monkeypatch.setattr(time, "localtime", lambda *a: real(earlier))
        first = persistence.new_session_id()
        monkeypatch.setattr(time, "localtime", lambda *a: real(later))
        second = persistence.new_session_id()
    finally:
        monkeypatch.undo()
        time.tzset()
    assert first < second


@finding(4)
@pytest.mark.parametrize("version", ["2.0", 0, -3, None])
def test_version_not_understood_is_refused(version):
    """DR-026.c7 — `AutoSE.Session.Store.odd_versions_parsed_optimistically`."""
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


@finding(9)
def test_change_past_the_cap_keeps_its_kind(tmp_path):
    """DR-026.c17 — `AutoSE.Session.Store.dropped_content_reads_as_created`."""
    edited = FileChange(path="bundle.js", before=b"a" * 150_000, after=b"b" * 150_000)
    removed = FileChange(path="old.js", before=b"c" * 300_000, after=None)
    turn = TurnRecord(prompt="p", answer="a", tier="craft", changes=(edited, removed))
    store = persistence.FileSessionStore(tmp_path)
    store.save(SessionRecord(id="s1", turns=(turn,)))
    loaded = store.load("s1")
    assert loaded is not None
    assert [change.kind for change in loaded.turns[0].changes] == ["modified", "deleted"]


@finding(7)
def test_explain_offered_for_a_tests_only_run():
    """DR-063.c4 — `AutoSE.Session.FollowUps.tests_only_run_gets_no_explain`."""
    turn = Turn(prompt="add a test for the parser", answer="Added one.", tier="craft",
                stop_reason="completed",
                changes=(FileChange(path="tests/test_parser.py", before=None, after=b"x"),))
    labels = [item.label for item in suggest_follow_ups(turn)]
    assert any(label.startswith("Explain what you changed in") for label in labels)


@finding(8)
def test_completed_run_suggests_an_unverified_requirement():
    """DR-063.c3 — `AutoSE.Session.FollowUps.implemented_never_verified_not_suggested`."""
    turn = Turn(prompt="add a date parser", answer="Done.", tier="craft",
                stop_reason="completed",
                requirements=({"id": "R1", "status": "Implemented",
                               "description": "parse dates", "evidence": ""},))
    labels = [item.label for item in suggest_follow_ups(turn)]
    assert "Finish R1: parse dates" in labels
