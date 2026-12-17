"""Differential tests for the Session cluster's Lean mirrors (`spec/AutoSEModel/Session/`).

Each test draws inputs with Hypothesis, runs them through the Python and through its Lean
mirror (`autose-model`, the `session_*` cases), and compares.

Mirrors with no differential test here, and why:

* `ChangeJournal.observe` / `_read` / `_snapshot`, `fingerprint`: thin wrappers over the file
  system whose decisions are `record`'s (tested, with fingerprints passed in) and a size
  comparison; `_snapshot` takes `file_fingerprint` of a file it does not hold, and that is
  checked differentially in `test_differential_pipeline.test_run_changes`.
  `test_findings_session` and `tests/test_change_journal.py` exercise them on disk.
* `Session.persist` / `_record` /
  `restore` / `stream` / `_run`, `TraceRecorder.start` / `finish` / `emit`: methods of live
  objects with effects (events, saves, a workflow); the model states their control flow only.
* `FileSessionStore.save` / `_write_gitignore`, `new_session_id`: effects (files, the UTC
  clock); the claims are about their order and format, checked by the theorems and repros.
* The fact tables (`trackedTools`, `storedTurnKeys`, `handledEvents`, `queueMutators`, …) are
  checked against the source by the `test_fact_*` tests below rather than differentially.
* `gui.*` / `tui.*` mirrors (`apiUndo`, `apiSteps`, `reopen`, `resume`, `presses`, …): the
  dashboard and terminal objects need a running Adapter; their branches are small and are
  checked by the `test_fact_*` tests for the parts that are structural.
"""

from __future__ import annotations

import ast
import inspect
import json
import os
import unicodedata
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import assume, example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic import followups, limits, persistence  # noqa: E402
from logic.common import changes as changes_module  # noqa: E402
from logic.common import trace as trace_module  # noqa: E402
from logic.common.changes import ABSENT, ChangeJournal, FileChange, fingerprint  # noqa: E402
from logic.common.memory import SessionMemory  # noqa: E402
from logic.common.trace import RunTrace, _Kept, _preview, _text  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.persistence import (  # noqa: E402
    FileSessionStore,
    SessionRecord,
    SessionStoreError,
    TurnRecord,
    _bound_changes,
    _safe_id,
    _trace_size,
)
from logic.session import Session, Turn  # noqa: E402

from .conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=300, deadline=None)
SRC = Path(__file__).resolve().parents[2] / "src"

CONTENT = st.sampled_from([None, b"X", b"Y", b"Z"])


def _bytes(value: bytes | None) -> list[int] | None:
    return None if value is None else list(value)


def _from(value: list[int] | None) -> bytes | None:
    return None if value is None else bytes(value)


# -- the journal ---------------------------------------------------------------------


#: A fingerprint a caller passes to `record`: none (`""`), `ABSENT`, or one of a content's.
PRINT = st.sampled_from([None, "absent", b"X", b"Y", b"Z"])


def _print_arg(value) -> str:
    return "" if value is None else value if isinstance(value, str) else fingerprint(value)


def _print_json(value):
    return value if value is None or isinstance(value, str) else list(value)


def _print_back(value: str):
    """A fingerprint as the model writes it: `null`, `"absent"`, or the content's bytes."""
    if value == "":
        return None
    if value == ABSENT:
        return "absent"
    return next(list(b) for b in (b"X", b"Y", b"Z") if fingerprint(b) == value)


@mirrors("logic.common.changes.ChangeJournal.record")
@mirrors("logic.common.changes._side_print")
@mirrors("logic.common.changes.FileChange.original")
@mirrors("logic.common.changes.FileChange.result")
@SETTINGS
# #50: past the snapshot cap (nothing held, fingerprints given), written away and back.
@example(steps=[("a", None, None, False, b"X", b"Y"), ("a", None, None, False, b"Y", b"X")],
         max_files=3)
@given(
    steps=st.lists(st.tuples(st.sampled_from(["a", "b", "c"]), CONTENT, CONTENT, st.booleans(),
                             PRINT, PRINT), max_size=7),
    max_files=st.integers(min_value=0, max_value=3),
)
def test_record(model, tmp_path_factory, steps, max_files):
    journal = ChangeJournal(Workspace(tmp_path_factory.mktemp("ws")), max_tracked_files=max_files)
    for path, before, after, restorable, bp, ap in steps:
        journal.record(path, before=before, after=after, restorable=restorable,
                       before_print=_print_arg(bp), after_print=_print_arg(ap))
    lean = model("session_record", max_files=max_files,
                 steps=[[p, _bytes(b), _bytes(a), r, _print_json(bp), _print_json(ap)]
                        for p, b, a, r, bp, ap in steps])
    assert lean["overflowed"] == journal.overflowed
    assert lean["changes"] == [
        [c.path, _bytes(c.before), _bytes(c.after), c.restorable, c.reason, c.edited_outside,
         _print_back(c.before_print), _print_back(c.after_print), c.kind]
        for c in journal.changes
    ]


CHANGE = st.tuples(CONTENT, CONTENT, st.booleans(), st.sampled_from(["", "too big"]),
                   st.booleans())


def _write(root: Path, fs: dict[str, bytes | None]) -> None:
    for path, content in fs.items():
        target = root / path
        if content is None:
            if target.exists():
                target.unlink()
        else:
            target.write_bytes(content)


def _read(root: Path, paths) -> dict[str, list[int] | None]:
    return {p: (list((root / p).read_bytes()) if (root / p).exists() else None) for p in paths}


@mirrors("logic.common.changes.ChangeJournal.revert")
@mirrors("logic.common.changes.ChangeJournal._revert_one")
@mirrors("logic.common.changes.ChangeJournal.from_changes")
@SETTINGS
@given(
    entries=st.dictionaries(st.sampled_from(["a", "b", "c"]), CHANGE, max_size=3),
    fs=st.fixed_dictionaries(dict.fromkeys(["a", "b", "c"], CONTENT)),
)
def test_revert(model, tmp_path_factory, entries, fs):
    root = tmp_path_factory.mktemp("ws")
    _write(root, fs)
    changes = tuple(FileChange(path=p, before=b, after=a, restorable=r, reason=why,
                               edited_outside=out)
                    for p, (b, a, r, why, out) in entries.items())
    journal = ChangeJournal.from_changes(Workspace(root), changes)
    report = journal.revert()
    lean = model("session_revert",
                 changes=[[c.path, _bytes(c.before), _bytes(c.after), c.restorable, c.reason,
                           c.edited_outside] for c in changes],
                 fs={p: _bytes(c) for p, c in fs.items()})
    assert lean["restored"] == list(report.restored)
    assert lean["skipped"] == [list(item) for item in report.skipped]
    assert lean["remaining"] == list(journal.paths)
    assert lean["fs"] == _read(root, [c.path for c in changes])


def _bare_session(root: Path, turns: list[Turn]) -> Session:
    """A `Session` with only what `undo_file` touches: its turns, workspace, events, save."""
    session = Session.__new__(Session)
    session._turns = turns
    session._workspace = Workspace(root)
    session._emit = lambda *args, **kwargs: None
    session.persist = lambda: None
    return session


TURN_CHANGES = st.dictionaries(st.sampled_from(["a", "b"]), CHANGE, max_size=2)


@mirrors("logic.session.Session.undo_file")
@mirrors("logic.session.Session._later_change")
@SETTINGS
@given(
    turns=st.lists(st.tuples(TURN_CHANGES, st.lists(st.sampled_from(["a", "b"]), max_size=1)),
                   min_size=1, max_size=3),
    index=st.integers(min_value=0, max_value=3),
    path=st.sampled_from(["a", "b"]),
    fs=st.fixed_dictionaries(dict.fromkeys(["a", "b"], CONTENT)),
)
def test_undo_file(model, tmp_path_factory, turns, index, path, fs):
    root = tmp_path_factory.mktemp("ws")
    _write(root, fs)

    def change(p, entry):
        b, a, r, why, out = entry
        return FileChange(path=p, before=b, after=a, restorable=r, reason=why,
                          edited_outside=out)

    records = [
        Turn(prompt="p", answer="", tier="spark",
             changes=tuple(change(p, e) for p, e in ch.items()),
             undone=tuple(FileChange(path=p, before=None, after=b"U") for p in un if p not in ch))
        for ch, un in turns
    ]
    session = _bare_session(root, list(records))
    try:
        report = session.undo_file(index, path)
        kind = "restored" if report.restored else "skipped"
    except LookupError:
        kind, report = "lookup", None

    def enc(c):
        return [c.path, _bytes(c.before), _bytes(c.after), c.restorable, c.reason,
                c.edited_outside]

    lean = model("session_undo_file", turn=index, path=path, paths=["a", "b"],
                 fs={p: _bytes(c) for p, c in fs.items()},
                 turns=[{"changes": [enc(c) for c in t.changes],
                         "undone": [enc(c) for c in t.undone]} for t in records])
    assert lean["kind"] == kind
    if kind == "skipped":
        assert lean["why"] == report.skipped[0][1]
    if kind == "restored":
        assert lean["fs"] == _read(root, ["a", "b"])
        assert lean["event"] == index
        assert lean["turns"] == [{"changes": [c.path for c in t.changes],
                                  "undone": [c.path for c in t.undone]} for t in session._turns]


@mirrors("logic.session.Session.undo_last_change")
@mirrors("logic.session.Session._turn_to_undo")
@mirrors("logic.session.Session.undo_turn")
@mirrors("logic.session.Session._blocker")
@mirrors("logic.session.Session._later_reason")
@mirrors("logic.session.Session._passed_over")
@mirrors("logic.common.changes.never_restorable")
@SETTINGS
@given(
    turns=st.lists(st.tuples(TURN_CHANGES, st.lists(st.sampled_from(["a", "b"]), max_size=1)),
                   min_size=0, max_size=4),
    fs=st.fixed_dictionaries(dict.fromkeys(["a", "b"], CONTENT)),
)
def test_undo_last_change(model, tmp_path_factory, turns, fs):
    """#102: which run `/undo` reverts, the runs it passes over, and what it leaves alone."""
    root = tmp_path_factory.mktemp("ws")
    _write(root, fs)

    def change(p, entry):
        b, a, r, why, out = entry
        return FileChange(path=p, before=b, after=a, restorable=r, reason=why,
                          edited_outside=out)

    records = [
        Turn(prompt="p", answer="", tier="spark",
             changes=tuple(change(p, e) for p, e in ch.items()),
             undone=tuple(FileChange(path=p, before=None, after=b"U") for p in un if p not in ch))
        for ch, un in turns
    ]
    session = _bare_session(root, list(records))
    chosen = session.undo_turn
    report = session.undo_last_change()

    def enc(c):
        return [c.path, _bytes(c.before), _bytes(c.after), c.restorable, c.reason,
                c.edited_outside]

    lean = model("session_undo_last", paths=["a", "b"],
                 fs={p: _bytes(c) for p, c in fs.items()},
                 turns=[{"changes": [enc(c) for c in t.changes],
                         "undone": [enc(c) for c in t.undone]} for t in records])
    if report is None:
        assert lean is None and chosen is None
        return
    assert report.turn is not None
    assert lean["turn"] == report.turn == chosen
    assert lean["restored"] == list(report.restored)
    assert lean["skipped"] == [list(item) for item in report.skipped]
    assert lean["passed_over"] == [list(item) for item in report.passed_over]
    assert lean["fs"] == _read(root, ["a", "b"])
    after = session._turns[report.turn]
    assert lean["changes"] == [c.path for c in after.changes]
    assert lean["undone"] == [c.path for c in after.undone]


# -- the store ---------------------------------------------------------------------


_UNICODE = (Path(__file__).resolve().parents[2] / "spec" / "PyExtracted" / "Unicode.lean").read_text()
#: The Unicode version the Lean character tables follow. CPython 3.11 to 3.13 disagree with each
#: other outside the BMP, so astral characters are drawn only from an interpreter with this version.
TABLES_UNICODE = _UNICODE.split('def version : String := "', 1)[1].split('"', 1)[0] \
    if 'def version : String := "' in _UNICODE else ""


@mirrors("logic.persistence._safe_id")
@SETTINGS
@given(s=st.text(alphabet=st.one_of(
    st.sampled_from("ab9-_./\\ :.é日٣Ⅳ²"),
    st.characters(codec="utf-8", max_codepoint=None
                  if unicodedata.unidata_version == TABLES_UNICODE else 0xFFFF)), max_size=8))
@example(s="é日٣Ⅳ²/..")
def test_safe_id(model, s):
    assert model("session_safe_id", s=s) == _safe_id(s)


@mirrors("tui.app.abort_note")
@pytest.mark.parametrize("kept", [False, True])
def test_abort_note(model, kept):
    """DR-024.c17 (#129): the terminal's line after a second ctrl-c."""
    from tui.app import abort_note

    assert model("session_abort_note", kept=kept) == abort_note(kept)


def _trace(steps: int, rounds: int, ledger: int, stages: int) -> RunTrace:
    return RunTrace(
        stage_times=tuple({"stage": "plan", "start": 1.0, "end": 2.0} for _ in range(stages)),
        steps=tuple({"type": "note", "kind": "agent_stalled", "message": "x"} for _ in range(steps)),
        rounds=tuple({"stage": "plan", "prompt": 1, "completion": 1, "estimated": 1, "limit": 1}
                     for _ in range(rounds)),
        ledger=tuple({"title": "t", "statuses": {"R1": "Verified"}} for _ in range(ledger)),
    )


STORED_CHANGE = st.tuples(st.sampled_from(["a", "b", "c"]), st.integers(min_value=0, max_value=12),
                          st.booleans(), st.sampled_from(["", "kept reason"]))
#: A stored change's fingerprints, as far as its kind reads them (#101).
SIDE_PRINTS = st.tuples(st.sampled_from(["unknown", "absent", "present"]),
                        st.sampled_from(["unknown", "absent", "present"]))
TRACE = st.one_of(st.none(), st.tuples(*(st.integers(min_value=0, max_value=3) for _ in range(4))))


def _stored(entry) -> FileChange:
    path, size, restorable, reason = entry
    return FileChange(path=path, before=b"a" * size, after=None, restorable=restorable,
                      reason=reason)


def _encoded(change: FileChange) -> list:
    return [change.path, len(change.before or b"") + len(change.after or b""),
            change.restorable, change.reason]


@mirrors("logic.persistence._bound_changes")
@SETTINGS
@given(changes=st.lists(STORED_CHANGE, max_size=5), max_change=st.integers(min_value=0, max_value=12),
       budget=st.integers(min_value=0, max_value=30))
def test_bound_changes(model, changes, max_change, budget):
    kept, left = _bound_changes(tuple(_stored(c) for c in changes), max_change, budget)
    lean = model("session_bound_changes", changes=[list(c) for c in changes],
                 max_change=max_change, budget=budget)
    assert lean == {"changes": [_encoded(c) for c in kept], "budget": left}


@mirrors("logic.persistence.SessionRecord.bounded")
@mirrors("logic.common.trace.RunTrace.without_detail")
@mirrors("logic.common.changes.FileChange.kind")
@mirrors("logic.common.changes.FileChange.without_content")
@mirrors("logic.common.changes._existed")
@SETTINGS
# #54: an undone change past the per-file cap; undone content from what the changes left, newest
# turn first; a newer turn's undone content never costing an older turn's change its content.
@example(turns=[([], [("a", 9, True, "")], None)], max_change=4, max_session=30, max_trace=0, prints={})
@example(turns=[([], [("a", 6, True, "")], None), ([("b", 5, True, "")], [("c", 6, True, "")], None)],
         max_change=12, max_session=12, max_trace=0, prints={})
@example(turns=[([("a", 8, True, "")], [], None), ([], [("b", 8, True, "")], None)],
         max_change=12, max_session=10, max_trace=0, prints={})
# #101: an edited file ("a") and a deleted one ("c") past the per-file cap keep their kinds.
@example(turns=[([("a", 9, True, ""), ("c", 9, True, "")], [], None)], max_change=4,
         max_session=30, max_trace=0, prints={})
@given(
    turns=st.lists(st.tuples(st.lists(STORED_CHANGE, max_size=3), st.lists(STORED_CHANGE, max_size=2),
                             TRACE), max_size=4),
    max_change=st.integers(min_value=0, max_value=12),
    max_session=st.integers(min_value=0, max_value=30),
    max_trace=st.integers(min_value=0, max_value=4000),
    prints=st.dictionaries(st.sampled_from(["a", "b", "c"]), SIDE_PRINTS),
)
def test_bounded(model, turns, max_change, max_session, max_trace, prints):
    # Which halves a change holds, by path, so all three kinds occur: "a" was edited, "b" was
    # created, "c" was deleted.
    sides = {"a": (True, True), "b": (False, True), "c": (True, False)}

    def fc(entry):
        path, size, restorable, reason = entry
        has_before, has_after = sides[path]
        before_size = 0 if not has_before else size // 2 if has_after else size
        bp, ap = prints.get(path, ("unknown", "unknown"))
        return FileChange(path=path, before=b"a" * before_size if has_before else None,
                          after=b"b" * (size - before_size) if has_after else None,
                          restorable=restorable, reason=reason,
                          before_print=print_of[bp], after_print=print_of[ap])

    print_of = {"unknown": "", "absent": ABSENT, "present": fingerprint(b"q")}

    def lc(entry):
        return [*entry, *sides[entry[0]], *prints.get(entry[0], ("unknown", "unknown"))]

    records = []
    lean_turns = []
    for ch, un, tr in turns:
        trace = None if tr is None else _trace(*tr)
        records.append(TurnRecord(prompt="p", answer="a", tier="spark",
                                  changes=tuple(fc(c) for c in ch), undone=tuple(fc(c) for c in un),
                                  trace=trace))
        lean_turns.append({
            "changes": [lc(c) for c in ch], "undone": [lc(c) for c in un],
            "trace": None if trace is None else {
                "size": _trace_size(trace), "stage_times": len(trace.stage_times),
                "steps": len(trace.steps), "rounds": len(trace.rounds), "ledger": len(trace.ledger),
                "dropped_steps": trace.dropped_steps, "dropped_rounds": trace.dropped_rounds},
        })
    out = SessionRecord(id="x", turns=tuple(records)).bounded(
        max_change_bytes=max_change, max_session_bytes=max_session, max_trace_bytes=max_trace)
    lean = model("session_bounded", turns=lean_turns, max_change=max_change,
                 max_session=max_session, max_trace=max_trace)

    def enc(c):
        return [c.path, len(c.before or b"") + len(c.after or b""), c.restorable, c.reason, c.kind]

    for py, ln in zip(out.turns, lean, strict=True):
        assert ln["changes"] == [enc(c) for c in py.changes]
        assert ln["undone"] == [enc(c) for c in py.undone]
        if py.trace is None:
            assert ln["trace"] is None
        else:
            assert ln["trace"] == {
                "steps": len(py.trace.steps), "rounds": len(py.trace.rounds),
                "ledger": len(py.trace.ledger), "stage_times": len(py.trace.stage_times),
                "dropped_steps": py.trace.dropped_steps, "dropped_rounds": py.trace.dropped_rounds}


VERSIONS = st.one_of(st.integers(min_value=-3, max_value=4), st.sampled_from(
    ["1", "2", "-1", "2.0", "v2", "", "+3", None, 1.5, 2.5, -0.5, 3.0, 1.0, True, False,
     "missing"]))


def _version_arguments(version) -> dict:
    """The `autose-model` arguments for a `version` value (`float` keeps `1.0` a fraction)."""
    if version == "missing":
        return {}
    return {"v": version, "float": isinstance(version, float)}


@mirrors("logic.persistence.SessionRecord.from_dict")
@mirrors("logic.persistence._is_format")
@mirrors("logic.persistence._version_refusal")
@SETTINGS
@given(version=VERSIONS)
@example(version=True)
@example(version=1.0)
@example(version="missing")
def test_version_refused(model, version):
    document = {"id": "x"}
    if version != "missing":
        document["version"] = version
    try:
        SessionRecord.from_dict(document)
        refused = False
    except SessionStoreError as exc:
        refused = True
        newer = "newer AutoSE" in str(exc)
    lean = model("session_version_refused", **_version_arguments(version))
    assert lean is refused
    if refused:
        expected = isinstance(version, int) and not isinstance(version, bool) and version > 1
        assert newer is expected


@mirrors("logic.persistence._int")
@SETTINGS
@given(version=VERSIONS)
def test_int(model, version):
    value = None if version == "missing" else version
    assert model("session_int", **_version_arguments(version)) == persistence._int(value)


@mirrors("logic.persistence.FileSessionStore.list")
@mirrors("logic.persistence.FileSessionStore._read")
@mirrors("logic.persistence.FileSessionStore.load")
@SETTINGS
@given(files=st.lists(st.tuples(st.sampled_from(["a", "b", "ab", "a-1", "copy", "x_y"]),
                                st.sampled_from(["a", "b", "ab", "a.b", "a-1", "x_y", "x/y", ""])),
                      unique_by=lambda f: f[0], max_size=5),
       refs=st.lists(st.sampled_from(["a", "b", "ab", "a.b", "copy", "x_y", "x/y"]), max_size=4))
@example(files=[("a", "a"), ("copy", "a")], refs=["a", "copy"])
@example(files=[("unnamed", "")], refs=["", "unnamed"])
def test_list(model, tmp_path_factory, files, refs):
    root = tmp_path_factory.mktemp("sessions")
    for order, (name, identifier) in enumerate(files):
        (root / f"{name}.json").write_text(
            json.dumps({"version": 1, "id": identifier, "updated_at": order}), encoding="utf-8")
    store = FileSessionStore(root)
    lean = model("session_list", files=[list(f) for f in files], refs=refs)
    assert sorted(lean["listed"]) == sorted(record.id for record in store.list())
    loaded = [store.load(ref) for ref in refs]
    assert lean["loaded"] == [record.id if record else None for record in loaded]


@mirrors("logic.common.memory.SessionMemory.restore")
@mirrors("logic.common.memory.SessionMemory.__init__")
@SETTINGS
@given(
    max_summary=st.none() | st.integers(min_value=-3, max_value=6),
    max_verbatim=st.none() | st.integers(min_value=-2, max_value=5),
    summary=st.text(alphabet="abc", max_size=8),
    exchanges=st.lists(st.tuples(st.sampled_from(["q1", "q2", "q-long"]),
                                 st.sampled_from(["a1", "a2", "an answer"])), max_size=6),
    max_exchange=st.none() | st.integers(min_value=-2, max_value=4),
)
def test_memory_restore(model, max_summary, max_verbatim, summary, exchanges, max_exchange):
    memory = SessionMemory(compress=lambda s, e: s, max_verbatim=max_verbatim,
                           max_summary_chars=max_summary, max_exchange_chars=max_exchange)
    lean = model("session_mem_restore", max_summary=max_summary, max_verbatim=max_verbatim,
                 max_exchange=max_exchange,
                 summary=summary, exchanges=[list(e) for e in exchanges])
    memory.restore(summary, exchanges)  # total since #55; None is the default, 0 keeps none
    assert lean[0] == memory.summary
    assert lean[1] == [[e.prompt, e.answer] for e in memory.exchanges]


#: A file's name in `test_prune`: shaped like an id (counted) or not (left alone).
PRUNE_NAMES = st.sampled_from([
    "20261208-1015{:02d}-a1b2c3", "20261208-1015{:02d}-A1B2C3", "s{:02d}",
    "20261208-1015{:02d}-a1b2c3 (copy)", "2026120-1015{:02d}-a1b2c3",
    "20261208-1015{:02d}-a1b2g3", "20261208_1015{:02d}-a1b2c3", "20261208-1015{:02d}-a1b2c3d"])


@mirrors("logic.persistence.FileSessionStore._prune")
@mirrors("logic.persistence._is_session_name")
@SETTINGS
@given(files=st.lists(st.tuples(st.integers(min_value=1, max_value=10_000), PRUNE_NAMES),
                      unique_by=lambda f: f[0], max_size=7),
       cap=st.integers(min_value=0, max_value=5))
@example(files=[(1, "20261208-1015{:02d}-a1b2c3"), (2, "20261208-1015{:02d}-a1b2c3 (copy)")], cap=1)
def test_prune(model, tmp_path_factory, files, cap):
    root = tmp_path_factory.mktemp("sessions")
    names = [pattern.format(index) for index, (_, pattern) in enumerate(files)]
    for name, (mtime, _) in zip(names, files, strict=True):
        path = root / f"{name}.json"
        path.write_text("{}")
        os.utime(path, (mtime, mtime))
    FileSessionStore(root, max_sessions=cap)._prune()
    kept = sorted(names.index(p.stem) for p in root.glob("*.json"))
    lean = model("session_prune", mtimes=[mtime for mtime, _ in files], names=names, cap=cap)
    assert sorted(lean) == kept


@mirrors("logic.persistence.FileSessionStore.resolve")
@SETTINGS
@given(ids=st.lists(st.sampled_from(["20260101-a", "20260101-ab", "20260102-c", "x.y", "q"]),
                    unique=True, max_size=4),
       ref=st.sampled_from(["2026", "20260101", "20260101-a", "20260102", "x", "x.y", "xy", "q", ""]))
def test_resolve(model, tmp_path_factory, ids, ref):
    assume(len({_safe_id(i) for i in ids}) == len(ids))
    store = FileSessionStore(tmp_path_factory.mktemp("sessions"))
    for identifier in ids:
        store.save(SessionRecord(id=identifier))
    found = store.resolve(ref)
    assert model("session_resolve", store=ids, ref=ref) == (found.id if found else None)


# -- limits ------------------------------------------------------------------------


CAP = st.one_of(st.none(), st.integers(min_value=-5, max_value=50))


@mirrors("logic.limits.count_limit")
@mirrors("logic.limits.is_unlimited")
@SETTINGS
@given(v=CAP, minimum=st.integers(min_value=0, max_value=5))
def test_count_limit(model, v, minimum):
    assert model("session_count_limit", v=v, minimum=minimum) == limits.count_limit(v, minimum=minimum)


@mirrors("logic.limits.duration_limit")
@SETTINGS
@given(v=CAP)
def test_duration_limit(model, v):
    assert model("session_duration_limit", v=v) == limits.duration_limit(v)


@mirrors("logic.limits.describe_limit")
@SETTINGS
@given(v=CAP)
def test_describe_limit(model, v):
    assert model("session_describe_limit", v=v) == limits.describe_limit(v)


@mirrors("logic.limits.counted")
@SETTINGS
@given(limit=st.one_of(st.none(), st.integers(min_value=0, max_value=6)),
       k=st.integers(min_value=0, max_value=9))
def test_counted(model, limit, k):
    iterator = limits.counted(limit)
    first = [n for _, n in zip(range(k), iterator, strict=False)]
    assert model("session_counted", limit=limit, k=k) == first


# -- traces ------------------------------------------------------------------------


TEXT = st.text(alphabet="ab \n\x0b\x0c\x85\xa0\u3000", max_size=30)


@mirrors("logic.common.trace._text")
@SETTINGS
@given(s=TEXT, limit=st.integers(min_value=0, max_value=20))
def test_text_cut(model, s, limit):
    assert model("session_text_cut", s=s, limit=limit) == _text(s, limit)


@mirrors("logic.common.trace._preview")
@SETTINGS
@given(s=st.text(alphabet="ab \n\x0b\xa0\u3000", min_size=590, max_size=640))
def test_preview(model, s):
    assert model("session_preview", s=s) == list(_preview(s))


@mirrors("logic.common.trace._Kept.append")
@mirrors("logic.common.trace._Kept.items")
@SETTINGS
@given(cap=st.integers(min_value=0, max_value=7), n=st.integers(min_value=0, max_value=20))
def test_kept(model, cap, n):
    kept = _Kept(cap)
    for i in range(n):
        kept.append(i)  # type: ignore[arg-type]
    assert model("session_kept", cap=cap, n=n) == {"items": kept.items(), "dropped": kept.dropped}


# -- follow-ups --------------------------------------------------------------------


LEAD = followups._CARRY_ON.rstrip()
PROMPTS = st.sampled_from([
    "fix the parser", "", "   ", followups._CARRY_ON + "fix the parser",
    LEAD + " " + LEAD + " fix it", "explain ratchet in tiers.py", "Add tests for src/a.py.",
    "walk me through classifier.py please",
    # Unicode: whitespace `str.split()` reads, a decimal digit `\d` reads, `str.lower()`.
    "fix\xa0the\u3000parser\x1c now", "see DR-\u0663 and DR-١٢ first", "explain ÄRGER in İndex.py",
    "Add tests for src/日本.py.",
])
ANSWERS = st.sampled_from([
    "", "Done.", "You could change `x` to `y` here.", "See `src/classifier.py` and `ratchet()`.",
    "Here is the fix:\n```diff\n-a\n+b\n```", "Look at tools/DR-12.py and lib/util.ts.",
    "The `tiers.ratchet()` and `a.b.c()` helpers in `tiers.py`.",
])
STOPS = st.sampled_from(["completed", "cancelled", "round_cap", "attempts_exhausted",
                         "time_budget_exhausted", "stalled", "stage_failed", "empty_answer",
                         "weird_reason", "", "no_result"])
REQUIREMENT = st.fixed_dictionaries({
    "id": st.sampled_from(["R1", "R2", "", " R3 ", "DR-5"]),
    "status": st.sampled_from(["Failed", "Verified", "Implemented", "Not Started", "Unverified"]),
    "description": st.sampled_from(["", "parse dates", "handle DR-12 and `x`", "a  b",
                                    "a very long requirement description that goes on and on past "
                                    "the label limit for sure",
                                    # no space in the second half of the cut
                                    "a " + "x" * 70]),
    "evidence": st.sampled_from(["", "test fails", " two  words "]),
})
ROUTE = st.fixed_dictionaries({"kind": st.sampled_from(["stage", "loopback"]),
                               "stage": st.sampled_from(["plan", "execute", ""]),
                               "title": st.sampled_from(["", "Execute"])})
PATHS = st.sampled_from(["src/a.py", "tests/test_a.py", "README.md", "", "docs/DR-030.md",
                         "src/DR-7.py", "lib/util.ts", "a_test.go"])


@mirrors("logic.followups.suggest_follow_ups")
@mirrors("logic.followups._pick")
@mirrors("logic.followups._shorten")
@mirrors("logic.followups._without_record_numbers")
@mirrors("logic.followups._after_a_stop")
@mirrors("logic.followups._unmet_requirements")
@mirrors("logic.followups._after_changes")
@mirrors("logic.followups._after_an_answer")
@mirrors("logic.followups._what_failed")
@mirrors("logic.followups._last_stage")
@settings(max_examples=800, deadline=None)
@given(prompt=PROMPTS, answer=ANSWERS, stop=STOPS,
       requirements=st.lists(REQUIREMENT, max_size=4), route=st.lists(ROUTE, max_size=3),
       paths=st.lists(PATHS, max_size=3, unique=True), undone=st.booleans())
def test_follow_ups(model, prompt, answer, stop, requirements, route, paths, undone):
    turn = Turn(prompt=prompt, answer=answer, tier="craft", stop_reason=stop,
                changes=tuple(FileChange(path=p, before=b"a", after=b"b") for p in paths),
                requirements=tuple(requirements), route=tuple(route),
                undone=(FileChange(path="old.py", before=b"a", after=b"b"),) if undone else ())
    expected = [[f.label, f.prompt] for f in followups.suggest_follow_ups(turn)]
    lean = model("session_follow_ups", turn={
        "prompt": prompt, "answer": answer, "stop_reason": stop,
        "requirements": requirements,
        "route": [{"kind": r["kind"], "title": r["title"], "stage_title": r["stage"].title()}
                  for r in route],
        "changes": [{"path": p, "name": followups._name(p), "is_test": followups._is_test(p),
                     "is_code": followups._is_code(p)} for p in paths],
        "undone_any": undone,
        "proposes": followups._proposes_a_change(answer),
        "mentioned": [[p, followups._name(p)] for p in followups._mentioned_paths(answer)],
        "functions": [[f, f.rsplit(".", 1)[-1]]
                      for f in followups._MENTIONED_FUNCTION.findall(answer)],
    })
    assert lean == expected


PATH_PART = st.sampled_from(["src", "tests", "Spec", "__tests__", "a", ".", "", "..", "lib",
                             "test_a.py", "a_test.go", "a.spec.ts", "conftest.py", "FooTests.java",
                             "README.md", "x.PY", "a.", ".py", "a..rs", "b.test.js", "DR-3.py",
                             "c_spec", "Make", "t.tsx"])


@mirrors("logic.followups._is_test")
@mirrors("logic.followups._is_code")
@mirrors("logic.followups._name")
@settings(max_examples=500, deadline=None)
@given(parts=st.lists(PATH_PART, max_size=4), lead=st.sampled_from(["", "/", "//", "./"]),
       trail=st.sampled_from(["", "/"]))
def test_follow_up_paths(model, parts, lead, trail):
    path = lead + "/".join(parts) + trail
    assert model("followups_path", path=path) == {
        "name": followups._name(path), "is_test": followups._is_test(path),
        "is_code": followups._is_code(path)}


ANSWER_PIECE = st.sampled_from([
    " ", "`", ".", "?", "\n", "would you like me to", "Would You Like", "do you want", "shall I",
    "should i", "want me to", "change", "fix", "rewrite", "apply", "I'd suggest", "i\u2019d",
    "I would recommend", "i propose", "you could", "you might want to", "rename", "replace",
    "to fix it", "to fix them", "change `x` to", "replace `a b` with", "here's a fix",
    "here is the patch", "heres a fix", "src/a.py", "a.py", "`tiers.py`", "lib/util.ts",
    "café.py", "src/日本.py", "`dé.py`", "\xa0", "\u3000", "DR-\u0663", "WOULD YOU LİKE",
    "would you l\u0131ke", "\u017fhall i", "fıx", "ma\u212ae", "SHALL İ", "ÄNDERN",
    "node.js", "x/y.cc", "a.c", "/abs/b.py", "b.py/", "http://h/x.py", "a-b.go", "```diff",
    "`x`", "-a.py", ".a.py", "a.pyc", "a.py-", "word", "x" * 30])


@mirrors("logic.followups._proposes_a_change")
@mirrors("logic.followups._mentioned_paths")
@settings(max_examples=1500, deadline=None)
@given(pieces=st.lists(ANSWER_PIECE, max_size=8))
def test_follow_up_answer(model, pieces):
    answer = "".join(pieces)
    assert model("followups_answer", answer=answer) == {
        "proposes": followups._proposes_a_change(answer),
        "mentioned": list(followups._mentioned_paths(answer))}


def test_follow_up_code_suffixes(model):
    assert model("followups_code_suffixes") == sorted(followups._CODE_SUFFIXES)


# -- fact tables, recomputed from the source ----------------------------------------


def _calls(node: ast.AST) -> set[str]:
    names = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Call):
            func = sub.func
            if isinstance(func, ast.Name):
                names.add(func.id)
            elif isinstance(func, ast.Attribute):
                names.add(func.attr)
    return names


def _functions(path: Path) -> dict[str, ast.FunctionDef]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return {node.name: node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)}


def test_fact_tracked_tools():
    """`AutoSE.Session.Journal.trackedTools`, `trackChangesCallerOverrides`,
    `fileChangeConstructors` (DR-024.c3)."""
    default = inspect.signature(changes_module.track_changes).parameters["tools"].default
    assert list(default) == ["write_file", "edit_file"]
    overrides, constructors = [], []
    for path in (SRC / "logic").rglob("*.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                name = getattr(node.func, "id", getattr(node.func, "attr", ""))
                if name == "track_changes":
                    overrides += [k.arg for k in node.keywords if k.arg == "tools"]
        for fn in [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]:
            if "FileChange" in {getattr(c.func, "id", "") for c in ast.walk(fn)
                                if isinstance(c, ast.Call)}:
                constructors.append(f"{path.stem}.{fn.name}")
    assert overrides == []
    assert sorted(set(constructors)) == ["changes.record", "persistence._change_from_dict"]


def test_fact_stored_keys():
    """`AutoSE.Session.Store.storedTurnKeys`, `routeKeys` (DR-026.c8), `Steps.turnKeys`
    (DR-055.c7), and `follow_ups` never stored (DR-063.c8)."""
    with_trace = TurnRecord(prompt="", answer="", tier="", trace=RunTrace()).to_dict()
    without = TurnRecord(prompt="", answer="", tier="").to_dict()
    assert list(with_trace) == ["prompt", "answer", "tier", "stop_reason", "prompt_tokens",
                                "completion_tokens", "files_changed", "changes", "undone",
                                "requirements", "route", "trace"]
    assert "trace" not in without
    assert list(persistence._ROUTE_KEYS) == ["kind", "stage", "title", "unmet"]
    assert "follow_ups" not in SessionRecord(id="x").to_dict()
    payloads = (SRC / "gui" / "payloads.py").read_text(encoding="utf-8")
    assert "suggest_follow_ups(turn)" in payloads


def test_fact_trace_events():
    """`AutoSE.Session.Steps.handledEvents`, `keptFields` (DR-055.c3), checked by feeding the
    recorder the events that carry artifacts, feedback, streamed output and reasoning."""
    from logic.common.events import Event
    from logic.common.trace import TraceRecorder

    recorder = TraceRecorder()
    handled = set(recorder._handlers) | set(trace_module._NOTE_FIELDS)
    lean = {"workflow_started", "stage_started", "stage_finished", "tool_called", "tool_completed",
            "approval_requested", "approval_resolved", "round_usage", "validation_verdict",
            "loopback", "agent_cancelled", "process_started", "classification_finished",
            "stage_retry",
            "agent_nudged", "tool_call_repeated", "tool_call_malformed", "agent_stalled",
            "agent_context_thrashing", "agent_round_cap_reached", "stop_requested",
            "stream_resent", "context_truncated_by_runtime"}
    assert handled == lean
    secret = "SECRET-ARTIFACT-TEXT"
    recorder.start()
    for type_, message, data in [
        ("stage_finished", "Plan", {"stage": "plan", "content": secret, "artifact": "plan",
                                     "requirements": [{"id": "R1", "status": "Verified"}]}),
        ("validation_verdict", "sent back to plan", {"passed": False, "feedback": secret,
                                                     "target": "plan", "unmet": ["R1"]}),
        ("loopback", "back to plan (1/unlimited)", {"target": "plan", "iteration": 1,
                                                    "feedback": secret}),
        ("stage_output_delta", secret, {"stage": "plan"}),
        ("agent_reasoning", secret, {}),
        ("agent_reasoning_delta", secret, {"stage": "plan"}),
    ]:
        recorder.emit(Event(type=type_, message=message, data=data))
    stored = json.dumps(recorder.finish().to_dict())
    assert secret not in stored


def test_fact_queue_sites():
    """`AutoSE.Session.Queue.queueMutators`, `keepQueueCallSites`, `closeSessionCalls`,
    `persistTakesLock` (DR-056.c1, c4, c7)."""
    functions = _functions(SRC / "gui" / "bridge.py")
    mutators = {}
    for name, fn in functions.items():
        mutates = False
        for sub in ast.walk(fn):
            target = None
            if isinstance(sub, ast.Assign):
                target = sub.targets[0]
            elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute) and \
                    sub.func.attr in {"append", "pop", "insert", "clear", "remove"}:
                target = sub.func.value
            if isinstance(target, ast.Attribute) and target.attr == "queue":
                mutates = True
        if mutates:
            mutators[name] = "_keep_queue" in _calls(fn)
    assert mutators == {"submit": True, "_work": True, "_start_queued": True,
                        "queue_action": True, "_restore_queue": False}

    def inside_lock(fn: ast.FunctionDef) -> bool:
        ok = True
        for node in ast.walk(fn):
            if isinstance(node, ast.Call) and getattr(node.func, "id", "") == "_keep_queue":
                ok &= any(isinstance(w, ast.With) and any(
                    ast.unparse(item.context_expr) == "self._lock" for item in w.items)
                    and node in list(ast.walk(w)) for w in ast.walk(fn))
        return ok

    sites = {name: inside_lock(fn) for name, fn in functions.items()
             if "_keep_queue" in _calls(fn) and name != "_keep_queue"}
    assert sites == {"submit": True, "_work": True, "_start_queued": True, "queue_action": True}
    close = _calls(functions["close_session"])
    assert "_keep_queue" not in close and "keep_queue" not in close and "delete" not in close
    assert "_start_queued" not in _calls(functions["_open_session"])
    persist = inspect.getsource(Session.persist)
    assert "with self._save_lock:" in persist


def test_fact_followups_reads():
    """`AutoSE.Session.FollowUps.turnAttributesRead`, `followupsImports` (DR-063.c1)."""
    tree = ast.parse((SRC / "logic" / "followups.py").read_text(encoding="utf-8"))
    read = {node.attr for node in ast.walk(tree) if isinstance(node, ast.Attribute)
            and isinstance(node.value, ast.Name) and node.value.id == "turn"}
    assert read == {"answer", "changes", "prompt", "requirements", "route", "stop_reason",
                    "succeeded", "undone"}
    imports = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports |= {alias.name for alias in node.names}
        elif isinstance(node, ast.ImportFrom):
            imports.add(node.module or "")
    assert imports == {"__future__", "re", "collections.abc", "dataclasses", "pathlib", "typing",
                       "requirements", "session", "settings"}


@mirrors("logic.tuning.ClassifierTuning")
@mirrors("logic.tuning.EditingTuning")
def test_fact_defaults():
    """`AutoSE.Session.Limits.tierBoundDefaults`, `refusingCapDefaults`, `cancelAssignments`
    (DR-030.c5, c6, c8)."""
    from logic.tuning import Tuning

    tuning = Tuning()
    for tier in ("spark", "craft", "forge"):
        bounds = tuning.bounds(tier)
        assert (bounds.max_tool_rounds, bounds.max_validation_iterations,
                bounds.max_format_retries, bounds.time_budget_seconds) == (-1, -1, -1, -1)
    assert tuning.editing.max_edits_per_call == 20
    assert tuning.classifier.max_output_tokens == 200
    assert "count_limit(max_edits_per_call)" in (
        SRC / "logic" / "common" / "tools" / "editing.py").read_text(encoding="utf-8")
    assert "count_limit(tuning.max_output_tokens)" in (
        SRC / "logic" / "classifier.py").read_text(encoding="utf-8")
    session_src = (SRC / "logic" / "session.py").read_text(encoding="utf-8")
    assert session_src.count("self._cancel = ") == 1
    stream = inspect.getsource(Session.stream)
    body = [line.strip() for line in stream.split('"""')[2].splitlines()
            if line.strip() and not line.strip().startswith("#")]
    # The turn clears the token first, unless the Adapter already did (`clear_stop`,
    # `stop_armed`; `SessionOp.clearStop` and `startTurn true`, #96).
    assert body[:2] == ["if not stop_armed:", "self._cancel.clear()"]


def test_fact_edit_approval():
    """`AutoSE.Session.Journal.resolvePolicy`, `gatesEdits`, `policyAssignments`
    (DR-024.c10)."""
    from logic.common.approval import ApprovalPolicy

    strict, default = ApprovalPolicy.resolve(require_edit_approval=True), ApprovalPolicy.resolve()
    assert strict.tools == {"run_command", "web_search", "fetch_url", "write_file", "edit_file"}
    assert default.tools == {"run_command", "web_search", "fetch_url"}
    assert strict.gates_edits and not default.gates_edits
    session_src = (SRC / "logic" / "session.py").read_text(encoding="utf-8")
    assert session_src.count("self._approval_policy = ") == 1


# -- DR-030.c12: the two-press ctrl-c ----------------------------------------------------

@mirrors("tui.interrupt.stop_on_interrupt")
@pytest.mark.parametrize("presses", [0, 1, 2, 3])
@pytest.mark.parametrize("first", [True, False])
@pytest.mark.parametrize("announce", [True, False])
@pytest.mark.parametrize("main", [True, False])
def test_stop_on_interrupt(model, main, announce, first, presses):
    """The handler `stop_on_interrupt` installs, called as a ctrl-c calls it, *presses* times:
    what it called, whether it put the previous handler back and raised, and that the previous
    handler is back after the block. Off the main thread nothing is installed."""
    import signal
    import threading

    from tui.interrupt import stop_on_interrupt

    steps: list = []
    seen: dict = {}

    def request_stop() -> bool:
        steps.append("requested")
        return first

    def told(answer: bool) -> None:
        steps.append({"announced": answer})

    def run() -> None:
        before = signal.getsignal(signal.SIGINT)
        with stop_on_interrupt(request_stop, announce=told if announce else None):
            handler = signal.getsignal(signal.SIGINT)
            seen["installed"] = handler is not before
            for _ in range(presses if seen["installed"] else 0):
                try:
                    handler(signal.SIGINT, None)
                except KeyboardInterrupt:
                    if signal.getsignal(signal.SIGINT) is before:
                        steps.append("restored")
                    steps.append("raised")
                    break
        seen["restored"] = signal.getsignal(signal.SIGINT) is before

    if main:
        run()
    else:
        worker = threading.Thread(target=run)
        worker.start()
        worker.join()
    lean = model("session_stop_on_interrupt", main=main, announce=announce, first=first,
                 presses=presses)
    assert lean == {"installed": seen["installed"], "steps": steps, "restored": seen["restored"]}
# -- DR-045.c20: a stored answer reopens as the same text ----------------------------------

#: Stands for "no `answer` key", distinct from any value a stored answer can hold.
MISSING = object()
ANSWERS = st.one_of(st.text(st.characters(blacklist_categories=("Cs",)), max_size=40),
                    st.integers(min_value=-10**6, max_value=10**6), st.booleans(), st.none(),
                    st.just(MISSING))


@mirrors("logic.persistence.TurnRecord.from_dict")
@SETTINGS
@given(value=ANSWERS)
def test_answer_of(model, value):
    """`str(document.get("answer", ""))`, on the JSON values a stored answer can hold."""
    document = {} if value is MISSING else {"answer": value}
    lean = model("session_answer_of", **({} if value is MISSING else {"v": value,
                                                                       "float": False}))
    assert lean == TurnRecord.from_dict(document).answer


@mirrors("logic.persistence.TurnRecord.to_dict")
@mirrors("logic.session.Session.snapshot")
@mirrors("logic.session.Session.restore")
@mirrors("gui.payloads.turn_payload")
@settings(max_examples=60, deadline=None)
@given(answer=st.text(st.characters(blacklist_categories=("Cs",)), max_size=60),
       dashboard=st.booleans())
def test_reopened_answer(model, tmp_path_factory, answer, dashboard):
    """A turn's answer (a stop's message in either Adapter's words) written by
    `FileSessionStore.save` and read back by `load` is the same text, and the steps around it
    copy it as it is: `snapshot` into the record, `restore` into the turn, `turn_payload` to the
    page."""
    from logic.workflows.base import TERMINAL_REVIEW_CHANGES

    words = "Review them with \"See the diff\" below." if dashboard else TERMINAL_REVIEW_CHANGES
    said = f"{answer}\n\n{words}"
    store = FileSessionStore(tmp_path_factory.mktemp("answers"))
    store.save(SessionRecord(id="s1", turns=(TurnRecord(prompt="p", answer=said, tier="spark"),)))
    loaded = store.load("s1")
    assert loaded is not None
    assert model("session_reopened_answer", answer=said) == loaded.turns[0].answer == said
    snapshot = inspect.getsource(Session.snapshot)
    restore = inspect.getsource(Session.restore)
    from gui import payloads

    shown = inspect.getsource(payloads.turn_payload)
    assert "answer=turn.answer," in snapshot and "answer=item.answer," in restore
    assert '"answer": turn.answer,' in shown
