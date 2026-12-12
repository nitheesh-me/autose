# Session cluster: findings

Lean: `spec/AutoSEModel/Session/` (`Journal`, `Store`, `Limits`, `Steps`, `Queue`,
`FollowUps`). Repros: `tests/model/test_findings_session.py` (strict xfail, reason
`model finding, Session-<n>`). Every repro below was run with `python3 -B` from `src/`; the
output shown is what it printed.

## Session-1: a file over the snapshot cap, edited away and back, still leaves a change

**Fixed by nitheesh-me/autose#50.** A change that is not restorable now keeps the size and
SHA-256 of each side (`FileChange.before_print`, `after_print`; `fingerprint`), taken by
`_snapshot` even for a file past the snapshot cap (`file_fingerprint`, read in pieces).
`record` compares fingerprints, not held bytes, for "no net change": a write that changes
nothing, or one that puts the file back where it started, leaves no change whether or not any
snapshot was held. The same fingerprint replaces the journal's private `_past_cap_origin`
digest for files past the file cap. `FileChange.kind` reads a side's fingerprint when its
content is not held, so an edit past the cap is "modified" (#101). Lean proves DR-024.c5 for any
run of writes to one file and any snapshot cap
(`AutoSE.Session.Journal.back_to_start_leaves_nothing_past_the_cap`); the old witness is kept,
untagged, as `oversize_round_trip_leaves_change_before` over `recordBefore`, and
`oversize_round_trip_now` shows the same input now. The record below is as found.

- Claim: DR-024.c5, "A file edited back to exactly where it started leaves no change at all."
- Code: `src/logic/common/changes.py:280` (the "no change" check is skipped when a snapshot was
  not held) and `:297-309` (coalescing likewise).
- Trigger: a file larger than `max_snapshot_bytes` (2 MiB by default) written to other content
  and then back to its exact original bytes in one turn.
- Repro:
  ```python
  (root / "big.txt").write_bytes(b"ABCDEFGH")
  j = ChangeJournal(Workspace(root), max_snapshot_bytes=4)
  w = j.observe(write, tool="write_file")
  w("big.txt", b"ZZZZZZZZ"); w("big.txt", b"ABCDEFGH")
  print([(c.path, c.kind, c.restorable, c.reason) for c in j.changes])
  # [('big.txt', 'created', False, 'it is larger than the 0 KiB AutoSE keeps for undo')]
  ```
- Lean: `AutoSE.Session.Journal.oversize_round_trip_leaves_change`.
- Severity: low. Only files past the 2 MiB cap; the journal cannot compare what it did not
  hold, so the change is reported as unrestorable rather than lost.
- Security: no.
- Also seen: an unrestorable change of an *existing* file has `before = None`, so
  `FileChange.kind` reports it as `created` (shown in `/diff`, the dashboard and the summary).
- Fix: keep a size and a hash of each side even past the cap, compare those for "no net
  change", and derive `kind` from whether the file existed rather than from `before is None`.

## Session-2: a file past the 500-file cap is silently dropped, and undo calls itself complete

**Fixed by nitheesh-me/autose#51.** A file a turn changes after the journal already holds
`max_tracked_files` files is now recorded as a change with no content held, marked not
restorable with its reason ("it came after the 500 files AutoSE keeps for undo in one turn"),
so it shows in the summary as `unrecorded`, in `/diff` and on the dashboard, and undo skips it
and is not complete. A later write leaves it so, unless it puts the file back to what it said
before the turn (the change keeps the size and SHA-256 of each side, not the bytes; since #50
this is the change's own fingerprint, not a digest the journal keeps aside), which leaves no
change, as within the cap. `overflowed` counts the files held past the cap. Lean proves
DR-024.c12 (`AutoSE.Session.Journal.past_file_cap_reported_not_restorable`). Only changes within the cap
count against it; those past it do not take a place. The record below is
as found.

- Claim: DR-024.c12, "Snapshots are capped (2 MiB per file, 500 files per turn). A file past
  the cap is still *reported* as changed and explicitly marked not restorable, rather than
  being silently held or silently dropped". (Brief item U2.)
- Code: `src/logic/common/changes.py:277-279`: the change is discarded and only
  `self.overflowed` is incremented; nothing in `src/` reads `overflowed`.
- Trigger: a turn that writes more distinct files than `max_tracked_files`.
- Repro (cap lowered to 1):
  ```python
  j = ChangeJournal(Workspace(root), max_tracked_files=1)
  w = j.observe(write, tool="write_file"); w("a", b"new"); w("b", b"new")
  print(j.paths, j.overflowed)            # ('a',) 1
  r = j.revert(); print(r.complete, r.restored, r.skipped, (root / "b").read_bytes())
  # True ('a',) () b'new'
  ```
- Lean: `AutoSE.Session.Journal.overflow_dropped_silently`.
- Severity: medium. Undo reports "complete" while leaving the run's writes in place, and the
  change list (and so `/diff`, the dashboard, DR-061's per-file undo) never shows the file.
  Needs a run that writes 500+ files.
- Security: no.
- Fix: record the overflowing file as an unrestorable `FileChange` with a reason (no content
  held), or carry `overflowed` on the turn and make `RevertReport.complete` false when it is
  non-zero.

## Session-3: session ids are not chronological across the end of daylight saving

**Fixed by nitheesh-me/autose#52.** `new_session_id` stamps with `time.gmtime()` (UTC), which
never runs backwards; the format is unchanged, and ids already stored keep the local stamp they
were given. Lean proves DR-026.c4 (`AutoSE.Session.Store.utc_ids_chronological`): on one date a
later second gives a later id whatever the random suffixes, a later date gives a later id
whatever the times, and the two instants below now sort in the order they happened. The old
witness is kept, untagged, as `local_time_ids_not_chronological_before`. The record below is
as found.

- Claim: DR-026.c4, "Ids are `YYYYMMDD-HHMMSS-<random>`: time-ordered so a directory listing
  is chronological".
- Code: `src/logic/persistence.py:104` stamps with `time.localtime()`.
- Trigger: two sessions started either side of a fall-back clock change.
- Repro (`TZ=America/New_York`, `time.localtime` pinned to two instants 40 minutes apart):
  ```
  2026-11-01 01:30:00 EDT 20261101-013000-e65d0e
  2026-11-01 01:10:00 EST 20261101-011000-90d48c later session sorts first: True
  ```
- Lean: `AutoSE.Session.Store.local_time_ids_not_chronological` (local time modelled as the
  New York offset function on that day).
- Severity: low. `latest()` and `list()` sort by `updated_at`, so only the file order and the
  id's own claim to order are wrong, for an hour a year.
- Security: no.
- Fix: stamp with `time.gmtime()` (UTC); the format is unchanged.

## Session-4: a record with an unknown version is parsed unless the version is an int above 1

**Fixed by nitheesh-me/autose#53.** `from_dict` parses a record only when `version` is the
integer 1 (`_is_format`; `true` is not an integer here, nor is `1.0`). Anything else, a missing
key included, is refused with an explanation (`_version_refusal`): "a newer AutoSE" for an
integer above 1, as before, and otherwise "a format version this build does not understand".
Every AutoSE has written `"version": 1` since the session file was introduced, so no file an
AutoSE wrote is refused. Lean proves DR-026.c7 for every value
(`AutoSE.Session.Store.only_format_one_parsed`); the old witness is kept, untagged, as
`odd_versions_parsed_optimistically_before` over `refusalBefore`. The record below is as found.

- Claim: DR-026.c7, "A record naming a version this build does not understand is **refused
  with an explanation** rather than parsed optimistically".
- Code: `src/logic/persistence.py:323-324`: `_int(version) > 1` is the only test, and `_int`
  maps anything it cannot convert (and `None`, and a missing key) to 0.
- Trigger: `"version"` of `"2.0"`, `0`, `-3`, `null`, or no `version` key.
- Repro:
  ```
  '2.0' -> parsed
  0 -> parsed
  -3 -> parsed
  None -> parsed
  'missing' -> parsed
  2 -> refused: this session was written by a newer AutoSE (format 2; ...)
  ```
- Lean: `AutoSE.Session.Store.odd_versions_parsed_optimistically`.
- Severity: low. A newer AutoSE writes an integer, which is refused correctly; the gap is
  hand-edited or foreign files.
- Security: no.
- Fix: accept exactly `version == SESSION_FORMAT_VERSION` (an `int`, not a `bool`), and refuse
  everything else with the explanation (decide explicitly whether a missing key means 1).

## Session-5: `undone` changes are stored with their full content, past both caps

**Fixed by nitheesh-me/autose#54.** `bounded` now runs every turn's `undone` through the same
per-file cap and session budget, charged after every turn's `changes` so it never costs a change
that can still be undone its content (DR-026 amended, DR-026.c16). Lean proves DR-026.c11 for any
history (`AutoSE.Session.Store.stored_content_capped`) and DR-026.c16
(`AutoSE.Session.Store.undone_charged_last`); the old witness is now
`undone_content_now_capped`. The record below is as found.

- Claim: DR-026.c11, "256 KiB per file, 8 MiB per session. A change past a cap keeps its path
  and its place in the history and loses its content".
- Code: `src/logic/persistence.py:395-422`: `bounded` trims `turn.changes` only; `turn.undone`
  (filled by `undo_last_change` and `undo_file`) is written as it is.
- Trigger: undo a change whose content is over 256 KiB, then let the session save.
- Repro:
  ```
  undone kept bytes: 307200 restorable: True cap: 262144
  session file bytes: 410326
  ```
- Lean: `AutoSE.Session.Store.undone_content_not_capped` (a 9 MiB undone change survives
  `bounded` unchanged).
- Severity: medium. A session file grows without the bound DR-026 promises (every undone
  change of every turn, up to 2 MiB per file and 500 files per turn, base64-encoded), and it is
  rewritten on every save.
- Security: no.
- Fix: run `undone` through the same per-file and per-session budget (or drop its content
  entirely: nothing restores from `undone`).

## Session-6: `max_history_exchanges: -1` makes every completed turn raise (fixed, #55)

> **Fixed by PR #62.** Both bounds now go through `count_limit`, so a negative bound means no bound. The refutation is replaced by `AutoSE.Session.Store.negative_session_memory_unbounded` (DR-030.c1) and `minus_one_session_memory_kept`. The repro below is now an ordinary test. The record of the finding follows, unchanged; its line numbers refer to the pre-fix code at commit 54c8e04.

- Claim: DR-030.c7, "The context budget (DR-010/DR-022), tool-output bounding (DR-011),
  session memory (DR-004) and `command_timeout_seconds` are unchanged, and each accepts `-1`
  for a repo that knows better." (Already refuted by `model_overrides_timeout`; this is a
  second, independent divergence.)
- Code (at 54c8e04): `src/logic/common/memory.py:262-263` keeps `-1` as the bound;
  `:311` `while len(self._exchanges) > -1: self._absorb(self._exchanges.pop(0))` pops the list
  empty and then raises `IndexError`; `:304` does the same in `restore`. `:298`/`:348` slice the
  summary with `[: -1]`.
- Trigger: `tuning.session.max_history_exchanges: -1` in `.autose/config.yaml`.
- Repro:
  ```
  record raised IndexError: pop from empty list
  restore raised IndexError: pop from empty list
  summary with max_summary_chars=-1: 'summar'
  ```
  Through `Session._record` the `IndexError` escapes after the turn is appended but before
  `persist()`, so the turn's stream fails and the session is not saved; resuming any session
  fails in `restore`.
- Lean: was `AutoSE.Session.Store.minus_one_session_memory_raises` (removed in #62 with the fix).
- Severity: medium. Opt-in configuration the DR documents as supported; the effect is a crash
  on every successful turn.
- Security: no.
- Fix: normalise both knobs with `count_limit` in `SessionMemory.__init__` and treat `None` as
  "no bound" in `record`, `restore` and the summary slice.

## Session-7: a run that changed only test files is never offered "Explain what you changed"

**Fixed by nitheesh-me/autose#56.** `_after_changes` explains the main source file, or, when no
source file is still changed, the first test file. "Add tests" and "Run the tests" are
unchanged. A run that changed only decision records still gets no explanation, as before. Lean
proves DR-063.c4 (`explain_whatever_the_ending`); the witness below is kept untagged as
`tests_only_run_gets_no_explain_before` over `afterChangesBefore`. The record below is as found.

- Claim: DR-063.c4, "Files still changed …: … 'Explain what you changed in <file>' whatever
  the ending."
- Code: `src/logic/followups.py:208-209`: `main` is picked from the non-test files only, and
  the explanation is offered only when there is a `main`.
- Trigger: any run whose remaining changes are all test files (e.g. "add a test for X").
- Repro:
  ```
  completed: [('Run the tests', 'Run the tests and tell me if anything fails.')]
  cancelled: ['Carry on from where it stopped']
  ```
- Lean: `AutoSE.Session.FollowUps.tests_only_run_gets_no_explain`.
- Severity: low. A missing suggestion; nothing is wrong on disk.
- Security: no.
- Fix: fall back to the first test file for the explanation when there is no source file.

## Session-8: a completed run no longer suggests a requirement nothing verified (DR-083 vs DR-063), #66 (fixed)

- **Fixed** (2026-12-12, #66): DR-063 amended per Discussion #148, so the record now says what the code does. DR-063.c3 is restated and proved by `AutoSE.Session.FollowUps.unchecked_run_suggests_unfinished`; the old witness is kept untagged as `implemented_never_verified_not_suggested_before`, and the repro is an ordinary test.

- Claim: DR-063.c3, "in a run that completed, requirements it never verified (DR-038):
  'Finish R3: <requirement>', at most two of them."
- Code: `src/logic/followups.py:180-181` (upstream 85f3ed3): when no requirement carries a
  check's status (`VALIDATE_STATUSES`), `Implemented` counts as finished. Since DR-083 craft
  and forge never run a check, so a completed run never suggests finishing an `Implemented`
  requirement, although nothing verified it.
- Trigger: any completed craft or forge run that leaves a requirement `Implemented`.
- Repro: `_unmet_requirements` of a completed turn with `R1` `Implemented` is `[]`; with `R1`
  `In Progress` it is `Finish R1: parse dates`.
- Lean: `AutoSE.Session.FollowUps.implemented_never_verified_not_suggested`.
- Kind: spec conflict. The code comment cites DR-083, but neither DR-083 nor DR-063 says it.
- Severity: low. A missing suggestion; nothing is wrong on disk.
- Security: no.
- Fix: amend DR-063 (or DR-083) to say what the follow-up does when no check ran.

## Session-9: a change whose content a cap dropped reads as created (fixed, #101)

**Fixed by nitheesh-me/autose#101.** `_bound_changes` now drops a change's content with
`FileChange.without_content`, which keeps the size and SHA-256 of each side
(`before_print`, `after_print`), and `FileChange.kind` reads a side's fingerprint when its
content is not held. The session file stores both fingerprints; a session file written before
them has neither, and its changes keep the kind their halves give, as before (the format stays
1: the keys are optional on read). The live journal keeps them for a file past the 2 MiB
snapshot cap or the 500-file cap (#50), so `/changes` and the terminal summary, the dashboard's Changes tab
and Steps inspector, and `autose --json` all read the right kind. Lean proves DR-026.c17 for
any list of changes (`AutoSE.Session.Store.dropped_content_keeps_kind`, via `trimChange_kind`);
the old witness is kept, untagged, as `dropped_content_reads_as_created_before` (reading the kind
from the halves alone, `SChange.kindBefore`). Proving `trimChange_kind` showed that a side's
content must decide its fingerprint when it is held (`_side_print`), or a change holding content
and a contradicting fingerprint would change kind when its content is dropped.

- Claim: DR-026.c17, "A change past a cap keeps its path and its place in the history and loses
  its content, marked unrestorable with the reason — so a resumed session says "this file
  changed, and I can no longer put it back" rather than either lying about it".
- Code: `src/logic/persistence.py:643-670` (`_bound_changes` set both halves to `None`) and
  `src/logic/common/changes.py:107-113` (`kind` read the kind from which halves are there).
- Trigger: an edited or deleted file over 256 KiB (or past the 8 MiB session budget), then a
  resume; or, live, a file over 2 MiB.
- Repro: see the issue; `bundle.js modified -> created`, `old.js deleted -> created`.
- Lean: `AutoSE.Session.Store.dropped_content_reads_as_created` (now `…_before`).
- Severity: low. The path, the flag and the reason were right; only the kind was wrong.
- Security: no.

## Session-10: a change undo cannot restore blocks `/undo` of every earlier run (fixed, #102)

**Fixed by nitheesh-me/autose#102.** `/undo` now reverts the newest run that still holds a
change undo could put back (`Session._turn_to_undo`). It passes over newer runs whose changes
never can be put back and names their files in the report's `passed_over`. Such a change is
too large to keep, past the file cap, or edited outside the file tools during its run
(`never_restorable`), or a change to a file a newer run holds such a change to. A file such a
run also changed is left alone, with a reason naming it. The one-file refusal names a later
change that can never be undone as such ("run 2 changed it afterwards, and that change cannot
be undone: …"); it asks for the later change to be undone first only when no later change to
the file is like that. DR-024, DR-061 and DR-040 are amended (2026-12-08). In
`AutoSE.Session.Journal`, Lean proves DR-061.c10 (`later_advice_can_be_followed`,
`later_advice_moves_closer`, `undo_possible_once_nothing_later`), the new DR-061.c11 and c12
(`later_unrestorable_change_named`), DR-024.c15 (`undo_passes_over_only_what_never_can_be_undone`,
`undo_leaves_a_later_runs_file_alone`, `passed_over_names_later_files`,
`passed_over_names_every_later_file`, `cannot_undo_is_never_restored`,
`undo_puts_back_what_it_could`) and DR-024.c16 (`undo_fallback_says_why_each_file_stays`, with
the first and the last two of those). The old witness is
`unrestorable_later_change_now_passed_over`, untagged. The record below is as found.

- Claim: DR-061.c10, "("run 3 changed it afterwards; undo run 3's change to it first"), since
  undoing that change first is what makes this one possible".
- Code: `Session._last_changing_turn` picked the newest run with any change left, and
  `_revert_one` skips an unrestorable change every time, so that run never left the record.
- Trigger: a run that edits a file over 2 MiB (or past the 500-file cap) after an earlier run
  wrote.
- Lean: `AutoSE.Session.Journal.unrestorable_later_change_blocks_forever` (now
  `unrestorable_later_change_now_passed_over`).
- Severity: medium. Every `/undo` restored nothing, and the terminal, which has only `/undo`,
  could never reach the runs before.
- Security: no.
- Fix: as above.

## Observations without a refuted claim

- `_safe_id` is not injective (`src/logic/persistence.py:669-676`): `"x."`, `"x"` and `"x/"`
  name one file (`AutoSE.Session.Store.safe_id_not_injective`). Generated ids are already safe,
  so two sessions never collide, but `SessionBridge.delete_session` (`src/gui/bridge.py:823`)
  checks the *raw* id against the open sessions: `DELETE` of `<open id>.` passes the "that
  session is open" guard and unlinks the open session's file (it is written again on its next
  save). DR-026.c5 (no escape from the directory) holds. Suggested fix: apply `_safe_id` (or
  `store.resolve`) before the open-session check, or refuse an id that `_safe_id` changes.
  Fixed on the advisory's `ghsa-fix` branch (GHSA-h38m-xqhp-7jx9): `delete_session` and
  `rename_session` find an open session by file (`same_session_file`), so `x.` is refused (409) while
  `x` is open (`AutoSE.Session.Queue.delete_keeps_open_files`).
- DR-026's "with a random suffix so two sessions started in the same second cannot overwrite
  each other" is probabilistic (24 random bits); not registered as a claim.
- `server._turn_of` reads `turn` with `int()`, so `turn=1_0` is run 10 and ` 3 ` is run 3
  (DR-055.c8 holds for the model's "number / not a number" split).

## Not modelled

- DR-063.c6 as a whole: proved as two narrower registered claims, DR-063.c11 ("Never more than
  three, no repeats, no empty label or request") and DR-063.c12 ("The request is never
  rewritten"). The remaining clause, "no decision-record number on a label", needs a proof that
  `_RECORD_NUMBER.sub` followed by `_shorten` leaves no `\bDR-\d+` match; the mirror of both is
  in `FollowUps.lean` and differential-tested, but the general proof is not done.

## Out-of-scope reclassifications

None.

## Notes on existing mirrors

- `AutoSE.Session.Journal.record` is the only mirror of `ChangeJournal.record` (restorable
  flag, reason, cap, dict order, and since #14 the `edited_outside` mark). A second, partial
  mirror in `Tools.lean` was removed with the #14 fix, together with its differential test.
- `AutoSE.Outcome.listAll` is unchanged; the Session model does not depend on it.

## Session-11: a copy of a session file lists as a second session with the same id

**Fixed by nitheesh-me/autose#89.** Found by the review of #88, not by the model.

- Claim: DR-026.c13, "`autose --resume <id>` takes an id or an unambiguous prefix of one", and
  DR-026's "`FileSessionStore` writes `<id>.json`. One file per session rather than one index".
- Code (before): `FileSessionStore.list` read every `*.json` and took each record's id from
  inside the file; `load` and `delete` go by the file name `<id>.json`. A copy saved under
  another name (a backup, `… (copy).json`, a sync conflict copy) listed as a second session
  with the same id, which neither `--resume` nor the dashboard could pick, and which answered to
  the id once the original was deleted.
- Fix: `_read` skips, with a note in `problems`, a file whose name is not the one its record's
  id names (`_path(record.id)`). Every file AutoSE saves is named that way, so nothing it wrote
  is skipped.
- Lean: `AutoSE.Session.Store.each_listed_session_resumable` proves that, with file names
  unique (as a directory has them), the ids `list` gives are unique even as file names (the
  premise `resolve_id_or_prefix` takes), and `load` by each one reads that session. The copy is
  kept, untagged, as `copy_listed_twice_before` over `listedBefore`. Differential test:
  `test_differential_session.test_list` (`list`, `_read`, `load`).
- Severity: low. It takes a copied file, and nothing is lost: the copy is named in the note.
- Security: no.
- Pruning (#176, decided D): `_prune` counted every file, so a copy newer than its session
  could take the session's slot at the cap of 50 and its original was removed early. It now
  counts and removes only files named like a session id (`_is_session_name`, mirrored as
  `idShaped`), and leaves every other file. DR-026 is amended (claim DR-026.c18,
  `prune_counts_only_session_names`); DR-026.c14 is proved for the new prune
  (`sessions_pruned_most_recent`), and `AutoSE.Decisions.D176.now_satisfies_D` shows the code
  meets the option chosen.
