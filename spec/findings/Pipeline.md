# Pipeline findings

Refutations from the Pipeline cluster (DR-003, DR-005, DR-009, DR-017, DR-038, DR-045, DR-049,
DR-068, DR-069, DR-071, DR-072). Lean in `spec/AutoSEModel/Pipeline/`; strict-xfail repros in
`tests/model/test_findings_pipeline.py` (marker `model finding, Pipeline-<n>`). Repro output
below is from running the snippet with `python3 -B` from the repository root, with `src` on the
path.

## Pipeline-1: tier names are re-hardcoded outside `tiers.py`

- **Claim:** DR-003.c1, "will define an ordered list of complexity tiers (e.g. `spark`, `craft`,
  `forge`) as a single source of truth, that all routing, CLI options, and session-state code
  derive from rather than re-hardcoding."
- **Code:** `src/logic/tuning.py:185-187` (`Tuning.spark/craft/forge` fields) and
  `src/logic/tuning.py:212-214` (`doc.get("spark")` …); `src/logic/classifier.py:74-82`
  (`_TEXT_HINTS` answers `"forge"`, `"craft"`, `"spark"` as literals);
  `src/logic/workflows/spark.py:125` (`tuning.spark`).
- **Trigger:** add a tier to `TIERS`. `StagedWorkflow` reads its bounds with
  `getattr(tuning, tier)` (`staged.py:154`), which has no section for it, and the config file
  cannot name one.
- **Repro:**
  ```python
  import ast, pathlib
  src = pathlib.Path("src")
  print(sorted({p.relative_to(src).as_posix() for p in src.rglob("*.py")
      if p.as_posix() != "src/logic/tiers.py" and any(
          (isinstance(n, ast.Constant) and n.value in {"spark","craft","forge"}) or
          (isinstance(n, ast.Attribute) and n.attr in {"spark","craft","forge"})
          for n in ast.walk(ast.parse(p.read_text())))}))
  # ['logic/classifier.py', 'logic/tuning.py', 'logic/workflows/spark.py']
  ```
- **Lean:** `AutoSE.Pipeline.Facts.tier_names_rehardcoded` (fact table recomputed by
  `test_facts_match_source`).
- **Severity:** low. A maintenance hazard, not a runtime fault today.
- **Security:** no.
- **Fix:** build `Tuning`'s per-tier sections as a mapping keyed by `TIERS`, and have the
  classifier's hints name `FORGE`/`CRAFT`/`SPARK`.
- **Fixed** (2026-12-12, #35): `Tuning.tiers` holds one `TierBounds` per name in `TIERS`, read
  with `Tuning.bounds(tier)`; `from_mapping` reads a `tuning.<tier>` section for each; the
  classifier builds `_TEXT_HINTS` from `TIERS` and each `TierSpec.text_hints`; spark reads
  `tuning.bounds(SPARK)`. DR-003.c1 is proved by `AutoSE.Pipeline.Facts.tiers_single_source`; the
  old witness is kept untagged as `tier_names_rehardcoded_before`, and the repro is an ordinary
  test. `tests/test_tier_sections.py` compares the old and new results for every shipped tier.

## Pipeline-2: `spark` can edit any number of files

**Fixed by the PR for #36 (decision #142).** Spark's `edit_file` is `OneFileEdits`: an edit to a
second file is refused before it runs ("this needs more than one file; switch to craft"); the same
file may be edited again, and a failed edit counts for nothing. DR-003 is amended (DR-003.c9).
Lean proves DR-003.c4 and c9 (`AutoSE.Pipeline.Facts.spark_changes_at_most_one_file`, over
`sparkEdit` / `sparkTurn`, checked by `test_spark_edits`); `spark_edits_unbounded` is kept
untagged. Writes through an approved `run_command` are not counted. The repro is an ordinary
test now. The record below is as found.

- **Claim:** DR-003.c4, "No planning stage, no requirements ledger, no multi-stage flow — the
  tier stays no-write or near-no-write by design." (The same DR line defines `spark` as "at most
  one small, self-contained edit".) The structural half is proved separately as the new
  DR-003.c8.
- **Code:** `src/logic/workflows/spark.py:37-40` (`edit_file` in the registry),
  `src/logic/workflows/spark.py:125` (`max_tool_rounds` from `tuning.spark`, `-1` by default).
- **Trigger:** a `spark` turn whose model calls `edit_file` on three files.
- **Repro:**
  ```python
  # tmp workspace with a.py, b.py, c.py; scripted model: three edit_file calls, then "Done."
  out = SparkWorkflow().run(request)
  print(out.stop_reason, out.files_changed)
  # completed ('a.py', 'b.py', 'c.py')
  ```
- **Lean:** `AutoSE.Pipeline.Facts.spark_edits_unbounded`.
- **Severity:** low. "Near-no-write" holds only in the prompt; the classifier routes "trivial"
  requests here, and nothing in the code keeps them small.
- **Security:** no.
- **Fix:** cap `spark`'s accepted writes (one file, or a small edit budget) in a wrapper on
  `edit_file`, and suggest `craft` when it is reached.

## Pipeline-3: Validate's loopbacks are unbounded by default, #60 (fixed)

- **Fixed** (2026-12-12, #60): DR-003 amended per Discussion #140, so the record now says what the code does. DR-003.c7 is restated and proved by `AutoSE.Pipeline.Runner.loopbacks_bounded_when_set`; the old witness is kept untagged as `default_loopbacks_unbounded_before`, and the repro is an ordinary test.

- **Claim:** DR-003.c7, "… with targeted feedback instead of restarting from scratch, bounded by
  an attempt cap and time budget."
- **Code:** `src/logic/tuning.py:113-116` and `src/logic/workflows/staged.py:104-110` (every
  bound `-1`); `src/logic/workflows/staged.py:310-311` (no cap when `None`).
- **Trigger:** the default configuration, and a validator that keeps failing the work.
- **Repro:**
  ```python
  from logic.tuning import Tuning
  from logic.workflows.staged import _bounds_from_tuning
  b = _bounds_from_tuning("craft", Tuning())
  print(b.validation_iterations, b.time_budget)
  # None None
  ```
- **Lean:** `AutoSE.Pipeline.Runner.default_loopbacks_unbounded` (for every `k`, `k` rejected
  rounds run and the run is still going).
- **Severity:** low. DR-030 made this deliberate; DR-003's text was not amended to say so. A
  configured time budget is also not a hard bound (existing finding #4).
- **Security:** no.
- **Fix:** mark DR-003 as amended by DR-030 at this sentence.

## Pipeline-4: a stop at plan review after a loopback says "nothing changed" while files are changed

**Fixed by nitheesh-me/autose#37.** Once Execute has run, a stop at plan review ends with
`_cancellation_message`, which names the files changed and says how to review or revert them,
and the plan card, notification, inbox and menu no longer say nothing has changed. DR-045 is
amended:

- c14: a re-plan is reviewed too (`replan_reviewed`);
- c10: a stop there gives DR-030's message (`stop_message_names_changes`);
- c12: even when Execute changed files only through a shell command, which is not tracked
  (`after_execute_never_nothing_changed`);
- c4: before Execute has run, nothing has changed and the stop says so
  (`stop_at_review_tells_what_changed`, with `files_changed_only_after_execute`);
- out of scope, tested in Python: c15 (what the message says), c11 and c13 (the card,
  notification, inbox and menu).

Lean proves which message a stop gives, not its text. The record below is as found.

- **Claim:** DR-045.c4, "**stop** — the run ends as a stop does (DR-030), with nothing changed."
- **Code:** `src/logic/workflows/staged.py:288-301` (every Plan pass is reviewed, including a
  re-plan Validate asked for) and `src/logic/workflows/staged.py:443-449` (the stop message
  "Stopped at plan review, before anything was changed.").
- **Trigger:** plan review on; approve; Execute writes `retry.py`; Validate fails with
  `VERDICT: FAIL plan — …`; Plan runs again; the reviewer stops.
- **Repro:**
  ```python
  out = CraftWorkflow().run(request)   # reviewer: approve, then stop
  print(out.stop_reason, out.files_changed, (root / "retry.py").exists())
  print(out.answer[:90])
  # cancelled ('retry.py',) True
  # Stopped at plan review, before anything was changed. not this
  ```
- **Lean:** `AutoSE.Pipeline.Runner.stop_after_loopback_has_changes`.
- **Severity:** med. The person is told nothing was changed and the dashboard card says
  "nothing has been changed yet", so they have no prompt to review or `/undo` a change that is
  on disk.
- **Security:** no.
- **Fix:** review only the first plan of a run, or build the stop message (and the card text)
  with `_cancellation_message`, which names the files already changed.

## Pipeline-5: a path without an extension is not a "path-like token"

**Fixed by nitheesh-me/autose#38.** `named_files` now also takes a token with a directory
(`scripts/deploy`, `./bin/run`) whose last part does not start with a dot, and a few names that
are files by convention (`Makefile`, `Dockerfile`, `Procfile` and the like, `_KNOWN_NAMES`),
each ending in a letter, digit or `_`; the existing `is_file()` check still drops what is not a
file. It scans each run of path characters once. A bare word is not taken as a path, even when a
file has that name (`run`, `build`, `LICENSE`). Dotfiles with no extension (`.gitignore`,
`config/.env`) are left out of scope; Execute can still read one with `read_file`. Lean proves
DR-069.c1 for this reading of "path-like" (`AutoSE.Pipeline.Inputs.every_path_like_token_found`):
every run of path characters, less the full stops that end it, that has such a directory, an
extension, or is a known name, is matched whole and named when it resolves to a workspace file,
and every file named comes from some match. It does not prove that every match is path-like;
that bare words and dotfiles with no extension are left out rests on the witness
`bare_words_not_paths` and the tests. The old witness stays, untagged, on the old pattern
(`extensionless_path_missed`, over `pathTokensBefore`). The record below is as found.

- **Claim:** DR-069.c1, "AutoSE finds every path-like token in the plan and the ledger, keeps
  those that are files inside the workspace, and adds each one as `read_file` would show it".
- **Code:** `src/logic/workflows/named_files.py:31` (`_PATH_LIKE = r"[\w./-]*\w\.\w+"`
  requires an extension).
- **Trigger:** a plan that names `scripts/deploy` (or `Makefile`, `.gitignore`).
- **Repro:**
  ```python
  # workspace with scripts/deploy and calc.py
  print(named_files("Edit scripts/deploy and calc.py", ws))
  # ['calc.py']
  ```
- **Lean:** `AutoSE.Pipeline.Inputs.extensionless_path_missed`.
- **Severity:** low. Execute reads the file itself, as it did before DR-069.
- **Security:** no.
- **Fix:** also accept tokens that contain a `/`, and dotfiles, then rely on the existing
  `is_file()` check to drop non-files.

## Pipeline-6: a large file put back as it was is still shown as changed

**Fixed by nitheesh-me/autose#39.** A change that is not restorable keeps the size and SHA-256
of each side (#50). `_as_on_disk` re-reads the fingerprint of the file on disk for such a change
(`file_fingerprint`, whatever its size), and `_differs` leaves it out when that is the
fingerprint it had before the run; it is still named when either fingerprint is unknown. Only
reachable through Validate, which no shipped tier runs since DR-083. Lean proves DR-071.c2
(`AutoSE.Pipeline.Inputs.put_back_large_file_not_shown`); the old witness is kept, untagged, as
`put_back_large_file_shown_before` over `runChangesBefore`. The record below is as found.

- **Claim:** DR-071.c2, "Reading the disk, not the journal's last write, means a file a command
  changed afterwards is shown as it now is. A file put back as it was is not shown."
- **Code:** `src/logic/workflows/run_changes.py:61` (`… or not change.restorable` keeps every
  non-restorable change) and `run_changes.py:121` (`_as_on_disk` does not re-read it).
- **Trigger:** a file larger than the journal's snapshot limit (2 MiB) is written, then put
  back byte for byte.
- **Repro:**
  ```python
  journal = ChangeJournal(ws, max_snapshot_bytes=10)
  journal.record("big.txt", before=b"A"*50, after=b"B"*50, restorable=False)  # disk holds A*50
  print(repr(run_changes(journal, ws).section[-70:]))
  # '```diff\n# big.txt: it is larger than the 0 KiB AutoSE keeps for undo\n```'
  ```
- **Lean:** `AutoSE.Pipeline.Inputs.put_back_large_file_shown`.
- **Severity:** low. Only files over the snapshot limit, and the entry says why it has no diff.
- **Security:** no.
- **Fix:** keep a hash of a non-restorable file's original bytes and drop the entry when the
  file on disk hashes the same; or soften the DR sentence to restorable files.

## Pipeline-7: the diff section can exceed 12,000 characters

**Fixed by nitheesh-me/autose#40.** `run_changes` counts the newline that joins a block to the
one before it, so the fenced diff, newlines included, is at most `MAX_CHARS`; a block that would
go over is named instead. Lean proves DR-071.c3 (`diff_within_budget`, with the invariant
`diffBudget_inv`); the witness below is kept untagged as `joined_diff_over_budget_before` over
`runChangesBefore40`. Only reachable through Validate, which no shipped tier runs since DR-083.
The record below is as found.

- **Claim:** DR-071.c3, "At most 12,000 characters of diff are included; a file whose diff would
  go over is named, and Validate reads it itself."
- **Code:** `src/logic/workflows/run_changes.py:72` and `:79`: each block is counted alone, then the
  blocks are joined with `"\n"`.
- **Trigger:** two created files whose diffs are 6,000 characters each.
- **Repro:**
  ```python
  # a.txt and b.txt, each b"x"*5959 + b"\n", recorded as created
  body = run_changes(journal, ws).section.split("```diff\n", 1)[1].rsplit("\n```", 1)[0]
  print(len(body), "too large" in section)
  # 12001 False
  ```
- **Lean:** `AutoSE.Pipeline.Inputs.joined_diff_over_budget`.
- **Severity:** low. One character per extra file.
- **Security:** no.
- **Fix:** count the separator: `if used + len(block) + (1 if blocks else 0) > MAX_CHARS`.

## Pipeline-8: a narrower request turns the no-change nudge off (DR-085), #75

- Fixed by #75's PR (with #76): `asks_for_no_changes` reads the prompt as words and counts a
  phrase only when it ends its clause (a clause mark, the end, or a word such as "and", "just",
  "please" that starts the next one), and "no changes" only where a request can start (the
  start of a clause, or after "make", "please", "want", "like", "but", "and", "just", "so", "sure", "ensure",
  "absolutely", "strictly"), followed by the end of the clause, "to the code", or a "should be
  made" / "needed" form. The
  refutation below is now the proof `narrower_request_keeps_nudge`; the old witness is kept,
  untagged, as `narrow_request_lost_nudge_before` on `asksNoChangesBefore`. The test is kept as
  a regression test, with property tests in `tests/test_no_changes_request.py`.

- Claim: DR-085.c18, "A narrower request (\"don't edit anything in harness/\") keeps the nudge."
- Code: `src/logic/workflows/staged.py:196` (`_NO_CHANGES`): after "don't change the code" only
  `in`, `under`, `inside`, `within`, `except`, `other`, `but`, `outside` mark a narrower
  request, and `no changes` matches anywhere.
- Repro: `asks_for_no_changes("Fix the off-by-one in pager.py. Don't change the code style.")`
  and `asks_for_no_changes("Fix the crash when saving a document with no changes.")` are both
  `True`, so Execute is not nudged when it has changed nothing.
- Lean: `AutoSE.Tools.Slips.narrow_request_loses_nudge`.
- Severity: low. Execute can finish a fix request having changed nothing, unprompted.
- Security: no.
- Fix: require the phrase to end the clause (punctuation or end of text after the object), and
  match `no changes` only as a whole request ("make no changes", "no changes please").

## Pipeline-9: "Do not make any changes" still nudges Execute to change files (DR-085), #76

- Fixed by #75's PR (with #76): a negated `make`/`makes`/`making`/`do`/`doing`, an optional
  determiner, an optional `code`/`file` and `change(s)`/`edit(s)`/`modification(s)`, ending its clause or going on "to the
  code" and ending, is a request for no changes. The refutation below is now the proof
  `no_changes_request_not_nudged` (any words before it); the old witness is kept, untagged, as
  `make_no_changes_nudged_before`. The test is kept as a regression test.

- Claim: DR-085.c19, "A request that says not to change files is not pushed to change them."
- Code: `src/logic/workflows/staged.py:196`: the verbs are `chang|modif|edit|touch|alter|writ`;
  "make" is not one, and "no changes" needs the word "no".
- Repro: `asks_for_no_changes("Explain how the parser works. Do not make any changes.")` is
  `False`.
- Lean: `AutoSE.Tools.Slips.make_no_changes_nudged`.
- Severity: low. The case DR-085 was written for, in a common wording.
- Security: no.
- Fix: accept `(make|do)\s+(no|any)\s+changes` with a preceding negation.

## Pipeline-10: an Execute that changed nothing keeps its lost ledger (DR-085), #77

**Fixed by nitheesh-me/autose#77.** `track_changes`' `notifying` wrapper now reads the file
before and after the call (`_file_digest`) and adds the path to `memory.files_changed` only when
the two differ, or when the one before could not be read. A write that put back the same bytes
is no change, so `_keep_ledger` runs such an Execute again. The change journal was not used, as
the issue suggested, because a run can have none (`request.journal` is `None`); the wrapper's own
before-and-after check needs no journal and agrees with it on such a write. Lean proves
DR-085.c10 (`ledger_kept_only_after_a_change`); the witness below is kept untagged against the
wrapper before this fix (`changedPathsBefore`). The record below is as found.

**Decided in #162 (option A).** `_file_digest` did not read a file past the 2 MiB snapshot cap,
so any accepted write to one counted as a change, while the journal (#50) compared fingerprints
and dropped one written back unchanged. `_file_digest` is now the journal's `file_fingerprint`
for a file of any size, so the two agree (`AutoSE.Decisions.D162.exec_agrees_with_journal`;
the disagreement is kept as `today_disagree_before`). The Slips mirror is `fileDigest`
(`fileDigestBefore` before), checked by `test_differential_slips.test_recorded` with 3 MiB
files.

- Claim: DR-085.c10, "This applies only when the run has changed a file through the write
  tools; an Execute that changed nothing and lost its ledger is run again, as before."
- Code: `src/logic/workflows/staged.py:601` tests `memory.files_changed`, which `track_changes`
  fills for any write result that does not start with `Error:` (`src/logic/common/changes.py:455`),
  including a `write_file` that wrote back what the file held.
- Repro: a craft run whose Execute writes `agent.py` with its own content and then reports
  twice without a ledger: the file is unchanged, no `stage_retry` is emitted, and the run ends
  with "Kept the work; every requirement is In Progress".
- Lean: `AutoSE.Tools.Slips.unchanged_write_keeps_ledger`.
- Severity: low.
- Security: no.
- Fix: decide on the change journal (a change with `before != after`) rather than on
  `files_changed`.

## Pipeline-11: a Plan whose ledger never parses is retried with no pause, #130

**Follow-up, #161 (decided B, DR-030 amended 2026-12-12).** The "not covered" case below, a
model whose malformed ledger line changes each time, is now stopped after five: what varies with
the model's output in a complaint does not make a new reason. A malformed line, a duplicate ID
and changed IDs are one reason each; an artifact over the size cap counts by which artifact; a
refused status counts by its requirement and the allowed statuses. Lean: DR-030.c29
`quoted_text_does_not_count`; `same_reason_only_when` is kept untagged over the old reason
function as `same_reason_only_when_before`, since the converse of c21 no longer holds.

**Fixed by nitheesh-me/autose#130, as a design change to DR-030 (amended 2026-12-11).** With
`max_format_retries` unset, `_run_stage` now counts the attempts in a row that failed for the
same reason, and fails the stage at the fifth (`SAME_FAILURE_LIMIT`) with a message that names
the reason. An attempt fails when `_adopt` refuses its reply (and the repair fails) or when it
ends incomplete, as an empty turn does after the DR-019 nudges; one cut off by a configured
`max_tool_rounds` (`round_cap`) is not counted, and the count starts again after it. The reason
is `_failure_reason` of the complaint: case folded and runs of whitespace as one space, or, for
a missing section, only the section's name. Every retry after the first waits
`RETRY_PAUSE_SECONDS` (1 s) in short sleeps that read the cancel token, so a stop ends the wait
at once. A configured `max_format_retries` allows the same attempts and gives the same message
as before (its retries are paced too), and turns the same-reason stop off. In Lean, DR-030.c18
is retired (out of scope, superseded) and its two halves stay untagged over the old runner
(`malformed_ledger_loops_until_stopped_before`, `empty_turns_loop_until_stopped_before`, over
`runStageBefore`). The new claims proved: c20 and c27 `same_failure_stops_stage` and
`same_failure_stops_from_any_state`, c21 `same_reason_when` and `same_reason_only_when` (with a
differential test of `failureReason`), c22 `changing_refusals_loop_until_stopped`, c25
`configured_cap_unchanged` (with a cap, `runStage` equals `runStageBefore`), c28
`round_capped_not_counted`. Out of scope for the model and covered by tests: c23 (the pause;
the model has no clock, and `pause_after_first_retry` stays untagged), c24 (a stop cuts the
wait short) and c26 (the message names the reason). Not covered: a model whose failures keep
changing reason still loops until stopped, about one attempt a second; that includes an
artifact over the size cap, whose complaint gives its length, and a malformed ledger line, whose complaint quotes the line (measured and put to the person as options in a comment on #130, 2026-12-11). The record below is as found; the
theorem it names is now `malformed_ledger_loops_until_stopped_before`.

Found in a dashboard run ("Retrying Plan ... ×3226"), not by the model. Lean proves the DR-030
cost it rests on: `AutoSE.Pipeline.Runner.malformed_ledger_loops_until_stopped` (DR-030.c18).

- **DR** DR-030's Negative consequences: "A genuinely stuck model — one that returns an empty
  turn or a malformed ledger forever — now loops until someone stops it". The code does what the
  DR accepts; what the DR does not discuss is the pace: `_run_stage` retries at once, each
  attempt a stage call and a format repair.
- **Trigger** a craft request against a model that never writes `## REQUIREMENTS STATUS` and
  answers quickly.
- **Repro** `test_a_stuck_plan_is_not_retried_at_full_speed`: 4,074 requests in 1 s locally.
- **Severity** med (requests to the model endpoint). **Security** no: the user starts the run,
  the dashboard is token-gated, and the requests go to the endpoint the user configured.
- **Fix** a decision (Options in the issue): stop a stage whose reply is refused for the same
  reason several times running, or back off between format retries, or a finite default.

## Pipeline-12: a second pass that checked nothing drops the defect the first one named, #159

**Fixed by nitheesh-me/autose#159.** The runner keeps the first pass's reason while the re-check
runs (`unconfirmed`). If the re-check also checks nothing, `_with_unconfirmed` adds it to the
feedback Execute gets: "The validation pass before it also failed the work, saying: … Neither
pass checked whether that is so." If the re-check verified some of what the first pass left
unmet, it says that instead ("The re-check has since verified R2, and did not check R3."). It is
also in the message when the validation cap ends the run on the re-check. It is still kept out of
the retry digest. No reason, or the same reason again, adds nothing. The repro is an ordinary test now. Still no Lean theorem: the runner
model carries no feedback text. The record below is as found.

Seen while reviewing #7's fix (#126). No Lean witness: the runner model carries no feedback
text. No tier runs Validate since DR-083, so no shipped run reaches it.

- **Claim** DR-068's amendment (#7): "A `VERDICT: FAIL` with a reason does not tell a defect the
  pass found from a note that it did not check." `_recheck`'s docstring: "the re-check is asked
  to confirm it, and a confirmed defect reaches Execute through that pass's own verdict."
- **Code** `src/logic/workflows/staged.py:411-425`: the re-check runs once (`rechecked`). When it
  also leaves R2 `Unverified`, it goes to Execute with its own feedback; the first pass's reason
  was not recorded as an attempt (on purpose, see Pipeline-13) and is not in the new feedback.
- **Trigger** pass 1: R2 `Unverified`, `VERDICT: FAIL execute — returns None on empty input`;
  pass 2: R2 `Unverified`, `VERDICT: FAIL execute — ran out of time before checking R2`.
- **Repro** (`test_a_second_unchecked_pass_keeps_the_first_pass_s_defect`): Execute is told
  "These requirements are not verified: R2. The validator said: ran out of time before checking
  R2", and nothing about `None`.
- **Severity** low (no shipped tier).
- **security:** no.
- **Fix** when the re-check also checked nothing, pass the first pass's reason on to Execute,
  marked as not confirmed.

## Pipeline-13: the re-check is told not to repeat "Run a check", and that the work changed, #160

**Fixed by nitheesh-me/autose#160.** (b) The re-check's attempt is recorded as a fact,
"It did not check R2." (`_unchecked_attempt`), so "Do not repeat these approaches" no longer
lists its own instruction. (c) A re-check gets `RECHECK_CHECKS_NOTICE`: no stage has changed the
work since the previous validation pass, and it still runs every earlier check again (DR-068.c4)
and treats one that passed before and fails now as a regression (a script from a pass before the
last Execute may be the first to see one). It is not told that the work changed. A pass after
Execute still gets `EARLIER_CHECKS_NOTICE`. Both repros are ordinary tests now. Still no Lean
theorem. The record below is as found.

Seen while reviewing #7's fix (#126). No Lean witness, as for Pipeline-12. No shipped run
reaches it.

- **Claim** the comment at `src/logic/workflows/staged.py:414-418`: the reason "is not recorded
  as an attempt: under 'do not repeat these approaches' it would read as an instruction not to
  fail on it again". `EARLIER_CHECKS_NOTICE` (`:1038`): "The work has changed since they ran."
- **Code** (b) the attempt recorded is `_recheck(replace(verdict, reason="")).feedback`, which
  ends "Run a check for each of them first.", so the re-check's prompt lists that instruction
  under "Do not repeat these approaches". (c) `_restore_checks` runs before every Validate pass,
  the re-check too, and adds the notice; nothing has run since the pass that wrote the scripts.
- **Trigger** as Pipeline-12, with a check script written by pass 1.
- **Repro** (`test_the_re_check_is_not_told_not_to_run_a_check`,
  `test_the_re_check_is_not_told_the_work_changed`).
- **Severity** low (no shipped tier).
- **security:** no.
- **Fix** (b) record only the unmet IDs ("R2 was not checked"), not the instruction; (c) leave
  out the sentence about changed work, or the whole notice, when the pass is a re-check.

## Pipeline-14: spark asks to approve an edit to a second file, then refuses it, #200 (fixed)

- Fixed by the PR for #197–#200: a tool may carry a `precheck` (`Tool.precheck`, taken from a
  replacement handler that defines one and kept through `instrument`'s wrappers), which
  `ToolExecutor.execute` asks before the approval gate. `OneFileEdits.precheck` is spark's
  one-file refusal, so an edit to a second file is refused without a question; the refusal is
  handed back as the handler's own was (`tool_called`, `tool_completed`, `NothingStarted`). A
  precheck that raises refuses nothing. DR-003 is amended (DR-003.c10), proved by
  `AutoSE.Pipeline.SparkGate.second_file_refused_before_the_gate`; `asked_before_refusing_before`
  keeps the old order. The repro is a regression test now. The record below is as found.

Found while taking the screenshots for #190 (#36). No Lean witness: the order of the gate and
the tool is not modelled.

- **Claim** DR-003, as #190 amends it: "Its `edit_file` refuses an edit to a second file before
  it runs, with "this needs more than one file; switch to craft"".
- **Code** on #190's branch, `OneFileEdits` refuses inside the tool. With
  `approval.require_edit_approval: true`, `ToolExecutor` asks the approval gate before it calls
  the tool, so the person approves the edit to b.py and only then is it refused. On
  `verified-se`, before #190, spark edits both files.
- **Trigger** `require_edit_approval: true` and a spark turn that edits a second file.
- **Repro** `test_spark_refuses_a_second_file_before_asking_to_approve_it`: the gate is asked
  about `a.py` and `b.py`; b.py is unchanged.
- **Severity** low: nothing runs unapproved, and nothing approved runs. The person answers a
  question whose answer does not matter. **Security** no: the gate asks more, never less.
- **Fix** check the one-file rule before the gate (a pre-check the executor runs before asking,
  or the refusal in spark's `ToolExecutor` wrapper), so b.py is refused without a question.

## Pipeline-15: a stop names a file that was written back, with no way to review it, #207

- **Claim** DR-045.c15: "That message names the files already changed and how to review or
  revert them."
- **Code** `_what_was_kept` lists `RequestMemory.files_changed`, which `track_changes` fills on
  every accepted write that changed the file, and adds the review words, which come from the
  journal. The journal drops a change once the file is written back to what it held (#50).
- **Trigger** Execute writes a.py, then writes back what it held, then the run is stopped.
- **Repro** `test_a_stop_after_a_file_was_written_back_says_how_to_review_what_it_names`: on the
  dashboard the message says "1 file(s) were already changed: a.py." with no review words; in
  the terminal it says "Review them with /diff", and `/diff` finds nothing.
- **Lean** `AutoSE.Pipeline.Messages.edited_back_file_named_without_review`.
- **Severity** low. **Security** no.

## #7: an explicit `FAIL` with a reason is re-checked without the reason

Found with the first cluster (`AutoSE.Staged`), before these Pipeline-<n> entries; recorded here
when it was fixed.

**Fixed by nitheesh-me/autose#7.** The route stays: DR-068 now says that a pass that left
something unmet, and every unmet requirement `Unverified`, checked nothing, whatever its verdict
line says (DR-068.c5), since the line cannot tell a defect it found from a note that it did not
check. `derive_verdict` keeps
what an explicit `FAIL` said in `Verdict.reason`, and `staged._recheck` passes it to the pass run
again (DR-068.c6). Lean proves DR-068.c2 (`AutoSE.Staged.failing_pass_sent_back`) and c5
(`checked_nothing_from_ledger`); for c6 it proves only what `_recheck` builds
(`recheck_told_reason`, untagged, since `run` carries no feedback), and the prompt the pass run
again gets is checked in Python, so c6 counts as unmodelled. The old witness
`explicit_fail_rerouted_to_validate` is kept untagged. DR-068.c2's last clause, about check scripts,
is now its own claim, DR-068.c4, not modelled. The record below is as found.

- **Claim:** DR-068.c2, "a failing pass sends work back (DR-005), a pass that checked nothing is
  run again once".
- **Code:** `src/logic/workflows/staged.py` (`StagedWorkflow.stream`): when `unchecked_only`, the
  verdict's target became Validate and its feedback a fixed message naming only the unmet IDs.
- **Trigger:** Validate returns `R1 [Verified]`, `R2 [Unverified]` and
  `VERDICT: FAIL execute — returns None on empty input`.
- **Repro:** `tests/model/test_findings.py::test_explicit_fail_keeps_its_reason_in_the_recheck`.
  On `verified-se` before the fix, the re-check feedback was "The previous validation pass stopped
  before it confirmed these requirements: R2. Run a check for each of them first.", without the
  defect.
- **Lean:** `AutoSE.Staged.explicit_fail_rerouted_to_validate`.
- **Severity:** low. No tier has had a Validate stage since DR-083.
- **Security:** no.

## Out-of-scope reclassifications

None. Every unmodelled claim in these DRs is proved or refuted, except two that #7 split out of
DR-068: c4 (check scripts are run again after a loopback; never modelled, it was part of c2) and
c6 (the pass run again is told the reason; `run` carries no feedback, so only what `_recheck`
builds is proved, by the untagged `recheck_told_reason`, and the prompt is checked in Python).

## Notes

- **DR-003.c8 added** (verbatim from DR-003: "No planning stage, no requirements ledger, no
  multi-stage flow") so the structural half of the `spark` sentence could be proved while the
  "near-no-write" half (DR-003.c4) is refuted.
- **DR-017.c3, blank lines.** The parser skips blank lines inside the ledger, so a blank line does
  not end it; `prose_ends_ledger` reads "the first line that is not a ledger item" as the first
  non-blank one. If the DR means blank lines too, this is a (benign) divergence.
- **`_track_commands` and a model-chosen `cwd`** (`AutoSE.Pipeline.Inputs.cwd_error_can_look_finished`,
  untagged): `run_command(cwd="x\nExit code: 0")` returns `Error: working directory not found:
  x\nExit code: 0`, which `_FINISHED` accepts, so an error that ran nothing is kept as command
  output for Validate. Not one of DR-072.c2's listed cases (refusal, timeout, background), so
  DR-072.c2 is proved for those; low severity, since Execute can print any text it likes anyway.
- **Existing mirror `AutoSE.Staged.run`** has no `stage_failed` outcome and no Plan review;
  `AutoSE.Pipeline.Runner.runR` extends it (with `runStage` for Plan's attempts) rather than
  editing it. If `Staged.run` is ever reworked, folding `runR`'s review step and `stageFailed`
  into it would let one mirror carry both sets of theorems.
- **Abstractions to keep in mind:** the ledger parser judges headings line by line (a `#`-only
  line followed by a newline is a `_NEXT_HEADING` in Python; the generator avoids it); `\w`, `\d`
  and `casefold` are ASCII in the model; the time budget is whole seconds.
