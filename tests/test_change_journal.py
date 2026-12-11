"""The workspace change journal and undo (DR-024)."""

from __future__ import annotations

import pytest

from logic.common.changes import (
    CHANGED_DURING_RUN,
    ChangeJournal,
    FileChange,
    track_changes,
)
from logic.common.tools.editing import edit_file
from logic.common.tools.filesystem import write_file


@pytest.fixture
def journal(workspace) -> ChangeJournal:
    return ChangeJournal(workspace)


def _write(journal, workspace):
    return journal.observe(write_file, tool="write_file")


def _edit(journal, workspace):
    return journal.observe(edit_file, tool="edit_file")


# -- recording ---------------------------------------------------------------


def test_a_new_file_is_recorded_as_created(journal, workspace):
    _write(journal, workspace)("fresh.py", "print(1)\n", workspace=workspace)

    (change,) = journal.changes
    assert change.path == "fresh.py"
    assert change.kind == "created"
    assert change.before is None
    assert change.after == b"print(1)\n"


def test_an_existing_file_is_recorded_as_modified(journal, workspace):
    (workspace.root / "m.py").write_text("one\n", encoding="utf-8", newline="")

    _write(journal, workspace)("m.py", "two\n", workspace=workspace)

    (change,) = journal.changes
    assert change.kind == "modified"
    assert change.before == b"one\n"
    assert change.after == b"two\n"


def test_a_refused_write_is_not_a_change(journal, workspace):
    """A handler that returned an error changed nothing, so nothing is recorded."""

    def refusing(path, *args, **kwargs):
        return "Error: the design stage may only write decision records."

    journal.observe(refusing, tool="write_file")("src/thing.py", "x", workspace=workspace)

    assert journal.changes == ()


def test_a_write_that_changes_nothing_is_not_a_change(journal, workspace):
    (workspace.root / "same.py").write_text("one\n", encoding="utf-8", newline="")

    _write(journal, workspace)("same.py", "one\n", workspace=workspace)

    assert journal.changes == ()


def test_repeated_edits_to_one_file_coalesce_to_the_net_change(journal, workspace):
    """The *before* is where the turn started, not the previous intermediate."""
    (workspace.root / "m.py").write_text("one\n", encoding="utf-8", newline="")
    handler = _write(journal, workspace)

    handler("m.py", "two\n", workspace=workspace)
    handler("m.py", "three\n", workspace=workspace)
    handler("m.py", "four\n", workspace=workspace)

    (change,) = journal.changes
    assert change.before == b"one\n"
    assert change.after == b"four\n"


def test_editing_a_file_back_to_where_it_started_leaves_no_change(journal, workspace):
    (workspace.root / "m.py").write_text("one\n", encoding="utf-8", newline="")
    handler = _write(journal, workspace)

    handler("m.py", "two\n", workspace=workspace)
    handler("m.py", "one\n", workspace=workspace)

    assert journal.changes == ()


def test_a_path_escaping_the_workspace_is_never_journalled(journal, workspace):
    _write(journal, workspace)("../outside.py", "x", workspace=workspace)
    assert journal.changes == ()


def test_the_tracked_file_count_is_bounded(workspace):
    """Past the cap no content is held, but every file is still reported (DR-024, #51)."""
    journal = ChangeJournal(workspace, max_tracked_files=2)
    handler = journal.observe(write_file, tool="write_file")

    for index in range(5):
        handler(f"f{index}.py", "x\n", workspace=workspace)

    assert journal.paths == ("f0.py", "f1.py", "f2.py", "f3.py", "f4.py")
    assert [change.restorable for change in journal.changes] == [True, True, False, False, False]
    assert journal.overflowed == 3
    for change in journal.changes[2:]:
        assert change.before is None and change.after is None
        assert change.reason == "it came after the 2 files AutoSE keeps for undo in one turn"
        assert change.tool == "write_file"


def test_undo_past_the_file_cap_is_not_complete(workspace):
    """#51: the file past the cap keeps the run's bytes, and undo says so."""
    for name in ("a.py", "b.py"):
        (workspace.root / name).write_text("old\n", encoding="utf-8")
    journal = ChangeJournal(workspace, max_tracked_files=1)
    handler = journal.observe(write_file, tool="write_file")
    handler("a.py", "new\n", workspace=workspace)
    handler("b.py", "new\n", workspace=workspace)

    report = journal.revert()

    assert not report.complete
    assert report.restored == ("a.py",)
    assert report.skipped == (
        ("b.py", "it came after the 1 files AutoSE keeps for undo in one turn"),
    )
    assert (workspace.root / "a.py").read_text(encoding="utf-8") == "old\n"
    assert (workspace.root / "b.py").read_text(encoding="utf-8") == "new\n"
    assert journal.paths == ("b.py",)


def test_a_file_past_the_cap_holds_no_content_through_later_writes(workspace):
    (workspace.root / "b.py").write_text("0\n", encoding="utf-8")
    journal = ChangeJournal(workspace, max_tracked_files=1)
    handler = journal.observe(write_file, tool="write_file")
    handler("a.py", "1\n", workspace=workspace)
    handler("b.py", "1\n", workspace=workspace)
    handler("b.py", "2\n", workspace=workspace)
    (workspace.root / "b.py").unlink()
    journal.record("b.py", before=b"2\n", after=None)

    (_, past) = journal.changes
    assert past.path == "b.py" and not past.restorable
    assert past.before is None and past.after is None
    assert past.reason.startswith("it came after the 1 files")
    assert journal.overflowed == 1


@pytest.mark.parametrize("original", [b"old\n", None])
def test_a_file_past_the_cap_put_back_as_it_was_leaves_no_change(workspace, original):
    """As within the cap (DR-024): the net effect is nothing, so undo has nothing to skip."""
    if original is not None:
        (workspace.root / "b.py").write_bytes(original)
    journal = ChangeJournal(workspace, max_tracked_files=1)
    handler = journal.observe(write_file, tool="write_file")
    handler("a.py", "1\n", workspace=workspace)
    handler("b.py", "new\n", workspace=workspace)
    handler("b.py", "newer\n", workspace=workspace)
    if original is None:
        (workspace.root / "b.py").unlink()
        journal.record("b.py", before=b"newer\n", after=None)
    else:
        handler("b.py", original.decode(), workspace=workspace)

    assert journal.paths == ("a.py",)
    assert journal.overflowed == 0
    assert journal.revert().complete


def test_a_file_past_the_cap_first_seen_unheld_is_never_taken_as_put_back(workspace):
    """With no snapshot of the original there is nothing to compare, as within the cap."""
    journal = ChangeJournal(workspace, max_tracked_files=1)
    journal.record("a.py", before=None, after=b"1")
    journal.record("b.py", before=None, after=None, restorable=False)
    journal.record("b.py", before=b"x", after=None)

    assert journal.paths == ("a.py", "b.py")
    assert journal.overflowed == 1


def test_a_place_freed_within_the_cap_goes_to_the_next_file(workspace):
    """Files past the cap hold no content, so they do not take a place under it."""
    (workspace.root / "a.py").write_text("orig\n", encoding="utf-8")
    journal = ChangeJournal(workspace, max_tracked_files=2)
    handler = journal.observe(write_file, tool="write_file")
    handler("a.py", "x\n", workspace=workspace)
    handler("b.py", "b\n", workspace=workspace)
    handler("c.py", "c\n", workspace=workspace)
    handler("a.py", "orig\n", workspace=workspace)
    handler("d.py", "d\n", workspace=workspace)

    held = {change.path: change.restorable for change in journal.changes}
    assert held == {"b.py": True, "c.py": False, "d.py": True}
    assert journal.overflowed == 1


def test_a_write_past_the_cap_that_changes_nothing_is_not_a_change(workspace):
    (workspace.root / "same.py").write_text("x\n", encoding="utf-8")
    journal = ChangeJournal(workspace, max_tracked_files=1)
    handler = journal.observe(write_file, tool="write_file")
    handler("a.py", "1\n", workspace=workspace)
    handler("same.py", "x\n", workspace=workspace)

    assert journal.paths == ("a.py",)
    assert journal.overflowed == 0


def test_a_file_too_large_to_snapshot_is_reported_but_not_restorable(workspace):
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    (workspace.root / "big.py").write_text("x" * 100, encoding="utf-8", newline="")

    journal.observe(write_file, tool="write_file")(
        "big.py", "y" * 100, workspace=workspace
    )

    (change,) = journal.changes
    assert change.restorable is False
    assert "too large" in change.reason or "KiB" in change.reason


def _big(workspace, name: str, content: bytes) -> None:
    (workspace.root / name).write_bytes(content)


def test_an_edit_past_the_snapshot_cap_is_still_an_edit(workspace):
    """#101: neither side is held, but the fingerprints say the file existed."""
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    _big(workspace, "big.txt", b"ABCDEFGHIJ")
    journal.observe(write_file, tool="write_file")("big.txt", "0123456789", workspace=workspace)

    (change,) = journal.changes
    assert (change.kind, change.restorable) == ("modified", False)
    assert change.before is None and change.after is None
    assert change.before_print.startswith("10:") and change.after_print.startswith("10:")


def test_a_file_grown_past_the_cap_is_an_edit_not_a_deletion(workspace):
    """The before is held and the after is not: before the fix this read as deleted."""
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    _big(workspace, "grow.txt", b"small")
    journal.observe(write_file, tool="write_file")("grow.txt", "x" * 20, workspace=workspace)

    (change,) = journal.changes
    assert (change.kind, change.restorable) == ("modified", False)


def test_a_new_file_past_the_cap_is_created(workspace):
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    journal.observe(write_file, tool="write_file")("new.txt", "x" * 20, workspace=workspace)

    (change,) = journal.changes
    assert (change.kind, change.restorable) == ("created", False)


def test_a_write_past_the_snapshot_cap_that_changes_nothing_is_not_a_change(workspace):
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    _big(workspace, "big.txt", b"ABCDEFGHIJ")
    journal.observe(write_file, tool="write_file")("big.txt", "ABCDEFGHIJ", workspace=workspace)

    assert journal.changes == ()


@pytest.mark.parametrize("original", [b"ABCDEFGHIJ", b"small", None])
def test_a_file_past_the_snapshot_cap_put_back_leaves_no_change(workspace, original):
    """#50, DR-024: edited away and back, held or not, the net effect is nothing."""
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    if original is not None:
        _big(workspace, "f.txt", original)
    write = journal.observe(write_file, tool="write_file")
    write("f.txt", "Z" * 12, workspace=workspace)
    write("f.txt", "Y" * 14, workspace=workspace)
    if original is None:
        (workspace.root / "f.txt").unlink()
        journal.record("f.txt", before=None, after=None, restorable=False,
                       after_print="absent")
    else:
        write("f.txt", original.decode(), workspace=workspace)

    assert journal.changes == ()


def test_a_file_past_the_snapshot_cap_not_put_back_stays(workspace):
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    _big(workspace, "big.txt", b"ABCDEFGHIJ")
    write = journal.observe(write_file, tool="write_file")
    write("big.txt", "ZZZZZZZZZZ", workspace=workspace)
    write("big.txt", "ABCDEFGHIK", workspace=workspace)

    (change,) = journal.changes
    assert (change.kind, change.restorable) == ("modified", False)


def test_a_file_past_the_file_cap_keeps_its_kind(workspace):
    """#101: a file past the 500-files cap holds no content but still knows its kind."""
    (workspace.root / "b.py").write_text("old\n", encoding="utf-8")
    (workspace.root / "c.py").write_text("old\n", encoding="utf-8")
    journal = ChangeJournal(workspace, max_tracked_files=1)
    handler = journal.observe(write_file, tool="write_file")
    handler("a.py", "1\n", workspace=workspace)
    handler("b.py", "new\n", workspace=workspace)
    handler("c.py", "new\n", workspace=workspace)
    (workspace.root / "c.py").unlink()
    journal.record("c.py", before=b"new\n", after=None)

    kinds = {change.path: change.kind for change in journal.changes}
    assert kinds == {"a.py": "created", "b.py": "modified", "c.py": "deleted"}


# -- diffing -----------------------------------------------------------------


def test_the_diff_shows_what_actually_changed(journal, workspace):
    (workspace.root / "m.py").write_text("one\ntwo\nthree\n", encoding="utf-8", newline="")

    _edit(journal, workspace)(
        "m.py", [{"old_str": "two", "new_str": "TWO"}], workspace=workspace
    )

    diff = journal.diff()
    assert "-two" in diff
    assert "+TWO" in diff
    assert "a/m.py" in diff and "b/m.py" in diff


def test_a_created_file_diffs_against_nothing(journal, workspace):
    _write(journal, workspace)("fresh.py", "hello\n", workspace=workspace)

    diff = journal.diff()
    assert "/dev/null" in diff
    assert "+hello" in diff


def test_line_statistics_count_both_directions(journal, workspace):
    (workspace.root / "m.py").write_text("a\nb\nc\n", encoding="utf-8", newline="")

    _write(journal, workspace)("m.py", "a\nB\nc\nd\n", workspace=workspace)

    assert journal.stats() == (2, 1)


def test_a_binary_change_is_named_rather_than_diffed(journal, workspace):
    target = workspace.root / "blob.bin"
    target.write_bytes(b"\x00\x01\x02")
    journal.record("blob.bin", before=b"\x00\x01", after=b"\x00\x02", tool="write_file")

    change = journal.changes[0]
    assert change.is_text is False
    assert "binary file" in change.diff()
    assert change.stats == (0, 0)


# -- undo ---------------------------------------------------------------------


def test_undo_restores_a_modified_file_exactly(journal, workspace):
    target = workspace.root / "m.py"
    target.write_text("original\n", encoding="utf-8", newline="")

    _write(journal, workspace)("m.py", "replaced\n", workspace=workspace)
    report = journal.revert()

    assert report.restored == ("m.py",)
    assert report.complete
    assert target.read_text(encoding="utf-8") == "original\n"


def test_undo_deletes_a_file_the_run_created(journal, workspace):
    _write(journal, workspace)("fresh.py", "hello\n", workspace=workspace)

    journal.revert()

    assert not (workspace.root / "fresh.py").exists()


def test_undo_preserves_bytes_that_are_not_valid_utf8(journal, workspace):
    target = workspace.root / "blob.bin"
    target.write_bytes(b"\xff\xfe\x00binary")
    journal.record(
        "blob.bin",
        before=b"\xff\xfe\x00binary",
        after=b"replaced",
        tool="write_file",
    )
    target.write_bytes(b"replaced")

    journal.revert()

    assert target.read_bytes() == b"\xff\xfe\x00binary"


def test_undo_refuses_a_file_that_changed_since_autose_wrote_it(journal, workspace):
    """The safety property: never destroy work AutoSE did not make."""
    target = workspace.root / "m.py"
    target.write_text("original\n", encoding="utf-8", newline="")
    _write(journal, workspace)("m.py", "autose wrote this\n", workspace=workspace)

    target.write_text("the user edited it afterwards\n", encoding="utf-8", newline="")
    report = journal.revert()

    assert report.restored == ()
    assert report.skipped == (("m.py", "it has changed since AutoSE wrote it"),)
    assert target.read_text(encoding="utf-8") == "the user edited it afterwards\n"


def test_undo_leaves_alone_a_file_edited_between_two_autose_writes(journal, workspace):
    """DR-024, #14: an edit made mid-turn is not erased by undoing the turn.

    The journal holds one change per file, from the turn's start to its last
    write. If someone edits the file between two of AutoSE's writes, putting
    the turn's start back would erase their edit, so undo skips it and says why.
    """
    target = workspace.root / "u.txt"
    target.write_text("X", encoding="utf-8", newline="")
    handler = _write(journal, workspace)
    handler("u.txt", "Y", workspace=workspace)
    target.write_text("U", encoding="utf-8", newline="")  # the person's edit
    handler("u.txt", "Z", workspace=workspace)

    (change,) = journal.changes
    assert (change.before, change.after) == (b"X", b"Z")
    assert change.edited_outside and change.restorable
    assert change.stats == (1, 1)  # still shown as a diff

    report = journal.revert()

    assert report.restored == ()
    assert report.skipped == (("u.txt", CHANGED_DURING_RUN),)
    assert not report.complete
    assert target.read_text(encoding="utf-8") == "Z"
    assert journal.paths == ("u.txt",)


def test_a_mid_turn_edit_stays_flagged_through_later_writes(journal, workspace):
    target = workspace.root / "u.txt"
    target.write_text("X", encoding="utf-8", newline="")
    handler = _write(journal, workspace)
    handler("u.txt", "Y", workspace=workspace)
    target.write_text("U", encoding="utf-8", newline="")
    handler("u.txt", "Z", workspace=workspace)
    handler("u.txt", "W", workspace=workspace)  # a clean write on top

    (change,) = journal.changes
    assert change.edited_outside
    assert journal.revert().skipped == (("u.txt", CHANGED_DURING_RUN),)


def test_a_mid_turn_edit_survives_rebuilding_the_journal(journal, workspace):
    """Undo after the run ends rebuilds the journal from the turn's record."""
    target = workspace.root / "u.txt"
    target.write_text("X", encoding="utf-8", newline="")
    handler = _write(journal, workspace)
    handler("u.txt", "Y", workspace=workspace)
    target.write_text("U", encoding="utf-8", newline="")
    handler("u.txt", "Z", workspace=workspace)

    report = ChangeJournal.from_changes(workspace, journal.changes).revert()

    assert report.skipped == (("u.txt", CHANGED_DURING_RUN),)
    assert target.read_text(encoding="utf-8") == "Z"


def test_writes_with_nothing_in_between_are_not_flagged(journal, workspace):
    target = workspace.root / "m.py"
    target.write_text("one\n", encoding="utf-8", newline="")
    handler = _write(journal, workspace)
    handler("m.py", "two\n", workspace=workspace)
    handler("m.py", "three\n", workspace=workspace)

    (change,) = journal.changes
    assert not change.edited_outside
    assert journal.revert().restored == ("m.py",)
    assert target.read_text(encoding="utf-8") == "one\n"


def test_undo_will_not_restore_a_file_it_could_not_snapshot(workspace):
    journal = ChangeJournal(workspace, max_snapshot_bytes=8)
    (workspace.root / "big.py").write_text("x" * 100, encoding="utf-8", newline="")
    journal.observe(write_file, tool="write_file")(
        "big.py", "y" * 100, workspace=workspace
    )

    report = journal.revert()

    assert report.restored == ()
    assert len(report.skipped) == 1
    assert (workspace.root / "big.py").read_text(encoding="utf-8") == "y" * 100


def test_a_partial_undo_keeps_what_it_could_not_restore(journal, workspace):
    ok = workspace.root / "ok.py"
    moved = workspace.root / "moved.py"
    ok.write_text("a\n", encoding="utf-8", newline="")
    moved.write_text("b\n", encoding="utf-8", newline="")
    handler = _write(journal, workspace)
    handler("ok.py", "a2\n", workspace=workspace)
    handler("moved.py", "b2\n", workspace=workspace)
    moved.write_text("someone else\n", encoding="utf-8", newline="")

    report = journal.revert()

    assert report.restored == ("ok.py",)
    assert [path for path, _ in report.skipped] == ["moved.py"]
    assert not report.complete
    # What was restored is dropped; what was not stays available to retry.
    assert journal.paths == ("moved.py",)


def test_a_journal_can_be_rebuilt_from_the_changes_a_turn_carried(workspace):
    """What makes undo work after the run that produced it has ended."""
    target = workspace.root / "m.py"
    target.write_text("original\n", encoding="utf-8", newline="")
    live = ChangeJournal(workspace)
    live.observe(write_file, tool="write_file")("m.py", "new\n", workspace=workspace)

    rebuilt = ChangeJournal.from_changes(workspace, live.changes)
    report = rebuilt.revert()

    assert report.restored == ("m.py",)
    assert target.read_text(encoding="utf-8") == "original\n"


def test_reverting_nothing_reports_nothing(journal):
    report = journal.revert()
    assert report.empty
    assert not report.complete


# -- instrumentation ----------------------------------------------------------


class _Agent:
    """The slice of ``BaseAgent`` that ``track_changes`` actually uses."""

    def __init__(self, handlers: dict) -> None:
        self.handlers = handlers

    def has_tool(self, name: str) -> bool:
        return name in self.handlers

    def instrument(self, name: str, wrap) -> None:
        self.handlers[name] = wrap(self.handlers[name])


def test_tracking_composes_over_a_handler_rather_than_replacing_it(workspace):
    """DR-018's confinement must survive being journalled (DR-008)."""
    refused: list[str] = []

    def confined(path, *args, **kwargs):
        if not path.startswith("docs/"):
            refused.append(path)
            return "Error: outside the records directory."
        return write_file(path, *args, **kwargs)

    agent = _Agent({"write_file": confined})
    journal = ChangeJournal(workspace)
    seen: list[str] = []
    track_changes(agent, journal, on_change=seen.append)

    agent.handlers["write_file"]("src/thing.py", "x", workspace=workspace)
    agent.handlers["write_file"]("docs/note.md", "y", workspace=workspace)

    assert refused == ["src/thing.py"], "the underlying guard stopped running"
    assert journal.paths == ("docs/note.md",)
    assert seen == ["docs/note.md"]


@pytest.mark.parametrize("same", [True, False])
def test_a_3_mib_file_written_back_unchanged_is_no_change_for_execute_or_the_journal(
    workspace, same
):
    """#162: past the 2 MiB snapshot cap, Execute's accounting (`on_change`) and the journal
    agree. A file written back byte for byte is an accepted write but no change in either; a
    file whose last byte changed is a change in both."""
    big = b"a" * (3 * 1024 * 1024)
    target = workspace.root / "data.bin"
    target.write_bytes(big)

    def write(path, *args, **kwargs):
        target.write_bytes(big if same else big[:-1] + b"b")
        return f"Wrote {path}"

    agent = _Agent({"write_file": write})
    agent.workspace = workspace
    journal = ChangeJournal(workspace)
    changed: list[str] = []
    accepted: list[str] = []
    track_changes(agent, journal, on_change=changed.append, on_accept=accepted.append)

    agent.handlers["write_file"]("data.bin", "ignored")

    if same:
        assert (changed, accepted, journal.paths) == ([], ["data.bin"], ())
    else:
        assert (changed, accepted, journal.paths) == (["data.bin"], [], ("data.bin",))
        assert journal.changes[0].kind == "modified"


def test_tracking_a_tool_the_agent_does_not_have_is_a_no_op(workspace):
    agent = _Agent({"read_file": lambda path, **kwargs: "contents"})
    track_changes(agent, ChangeJournal(workspace))
    assert set(agent.handlers) == {"read_file"}


def test_a_none_journal_is_a_no_op(workspace):
    agent = _Agent({"write_file": write_file})
    original = agent.handlers["write_file"]
    track_changes(agent, None)
    assert agent.handlers["write_file"] is original


def test_a_change_carries_which_tool_made_it(journal, workspace):
    (workspace.root / "m.py").write_text("one\n", encoding="utf-8", newline="")
    _edit(journal, workspace)(
        "m.py", [{"old_str": "one", "new_str": "two"}], workspace=workspace
    )
    assert journal.changes[0].tool == "edit_file"


def test_file_change_is_a_value_that_can_be_compared(journal):
    left = FileChange(path="a.py", before=b"1", after=b"2")
    right = FileChange(path="a.py", before=b"1", after=b"2")
    assert left == right
