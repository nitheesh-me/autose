# Tools cluster: findings

DRs: DR-007, DR-008, DR-011, DR-025, DR-066, DR-070, DR-073, DR-074. Lean model in
`spec/AutoSEModel/Tools/`; differential tests in `tests/model/test_differential_tools.py`;
strict-xfail repros in `tests/model/test_findings_tools.py`.

Already-known findings modelled here without a new report: DR-007.c3 (overlapping `old_str`,
#15, existing theorem) and DR-008.c6 (validate has `write_file`, #16). #16 is fixed by amending DR-008: the
claim now says validate has no edit tool and writes only inside `.autose-scratch/`, proved by
`Tools.Stages.validate_writes_only_scratch`; the old witness `validate_has_write_file` is kept
untagged.

## Tools-1: a small output cap previews neither the beginning nor the end

**Fixed by the PR for #57 (decision #170).** A configured `tuning.tool_output.max_chars` below
300 is raised to 300 (`MIN_TOOL_OUTPUT_CHARS`, applied in `BoundedToolOutput.__init__` and
`clamped` through `count_limit`), and `_preview` keeps at least one character of each end even if
a notice ever leaves no room. DR-011 and DR-021 are amended (DR-011.c6, DR-021.c8). Lean proves
DR-011.c2 (`preview_has_both_ends`: both ends and the notice at any limit, the limit's length
when the notice leaves room) and c6 with DR-021.c8 (`limit_at_least_floor`, with
`notice_fits_floor`); the witness below is kept untagged over `applyBefore`. The repro now checks
the floor. The record below is as found.

- Claim: DR-011.c2, "Return a bounded preview to the model containing both the beginning and
  the end of the result, with an explicit notice and the artifact's workspace-relative path".
- Code: `src/logic/common/tool_output.py:241-247` (`_preview`). The head and tail share
  `max(0, max_chars - len(marker) - 4)` characters; the notice is about 110 characters, so any
  cap below that leaves a budget of 0 and the preview is the notice alone, and longer than the
  cap.
- Trigger: `tuning.tool_output.max_chars: 100` (DR-021 allows any positive value) and a
  300-character result.
- Repro:
  ```python
  BoundedToolOutput(max_chars=100).apply("run_command", {}, "@" * 300)
  # ('\n\n[Output truncated: 300 chars total; showing the beginning and the end. The full
  #   output could not be saved.]\n\n', None)   -> 111 chars, no '@'
  ```
- Lean: `AutoSE.Tools.Output.small_cap_preview_has_no_head_or_tail`. The model also proves
  the preview is exactly `max_chars` long whenever the cap leaves room for the notice
  (`preview_length`).
- Severity: low. Needs a configured cap under about 120 characters; the window clamp never
  goes below 800.
- Security: no.
- Fix: reserve a minimum head and tail (say 40 characters each) even when the notice does not
  fit, or raise `count_limit`'s minimum for this cap to the notice length plus that reserve.

## Tools-2: a denied command (or an unknown tool) clears the failed-write record

**Fixed by nitheesh-me/autose#58.** The loop now clears `failed_writes` only for a call that may
have changed files (`_may_have_changed_files`): a `run_command` that started (#121), or `process_output` /
`stop_process` that ran and found a background command (DR-062), and a write that ran and did not
fail. A denied command or write, an unknown tool name, `fetch_url`, `web_search`, and a background
call that found no process leave the record as it was. Lean proves DR-070.c5
(`AutoSE.Tools.FailedWrite.record_cleared_only_by_what_can_change_files`); the old witness is
kept untagged against the old loop (`onCallBefore`), and the differential test now samples
denied commands and writes, unknown tools, fetches and background reads. The record below is as found.

- Claim: DR-070.c5, "The record is cleared when any write succeeds and whenever a shell command
  runs, because either may change what the same write would now do. Reads and git queries do
  not clear it."
- Code: `src/logic/common/agent.py:784`. Every call that is neither read-only nor a write and is
  not refused as a repeat clears `failed_writes`, whether or not it ran: a `run_command` the
  user denied, an unknown tool name, `fetch_url`, `web_search`, `process_output`.
- Trigger: a failing `edit_file`, then a `run_command` the user denies, then the same
  `edit_file`.
- Repro (approval gate denies everything):
  ```python
  agent = _Stage(model=ScriptedChatModel([bad, calls(tool_call("run_command", command="echo hi")),
                                          bad, answer("done")]),
                 tools=catalog_subset("edit_file", "run_command"), workspace=ws, events=ev,
                 approval_gate=RecordingApprovalGate(default=False))
  agent.run("go")
  # edit_file runs 2 times; tool_call_repeated events: 0
  ```
  The same happens with a hallucinated tool name (`delete_file`) between the two sends.
- Lean: `AutoSE.Tools.FailedWrite.denied_command_clears_record`.
- Severity: low. The six-round guard still ends such a loop, a few rounds later.
- Security: no.
- Fix: clear `failed_writes` only when `result.executed` is true and `call.name ==
  "run_command"` (or the tool is otherwise known to change files).

## Tools-3: the design stage can write any file, not only decision records, #59 (fixed)

- **Fixed** by the PR for #59 (Discussion #139, option B): Plan and Design run only commands from a read-only allowlist (`read_only_refusal`; DR-085 amended). DR-008.c3 is proved by `AutoSE.Tools.ReadOnly.design_stage_writes_nothing`; the old witness is kept untagged as `design_stage_can_write_anywhere_before`, and the repro is an ordinary test through the stage's real `run_command`.

- Claim: DR-008.c3, "A design/decision-record-producing stage may create or edit
  decision-record files only inside the recognized decision-records directory."
- Code: `src/logic/workflows/stages.py:203`. The design registry is `_read_only() + _shell()`,
  so it holds `run_command`, whose handler (`tools/shell.py:101`) runs any text that names no
  path outside the workspace with `shell=True`. Nothing restricts it to a decision-records
  directory; there is no such directory check anywhere.
- Trigger: the design stage calls `run_command("echo x > design.py")` and it is approved.
- Repro:
  ```python
  ex = ToolExecutor(catalog_subset(*STAGES["design"].tool_names), workspace=ws,
                    approval_gate=AutoApproveGate(authorized_by="repro"))
  ex.execute(ToolCall(id="c", name="run_command", arguments={"command": "echo x > design.py"}))
  # 'Exit code: 0'; design.py exists
  ```
- Lean: `AutoSE.Tools.Stages.design_stage_can_write_anywhere`.
- Severity: medium. Human approval stands between the model and the write, but DR-008's point
  is that the handler, not the prompt or the person, enforces the stage's permission.
- Security: yes (approval-gated write path outside the stage's permission).
- Fix: give design a registry without `run_command`, or a guard on `run_command` for
  non-writing stages (a read-only command allowlist), or amend DR-008.

## Tools-4: the plan stage is not read-only, #59 (fixed)

- **Fixed** with Tools-3. DR-008.c4 is proved by `AutoSE.Tools.ReadOnly.planning_stage_read_only`; the old witness is kept untagged as `plan_stage_not_read_only_before`.

- Claim: DR-008.c4, "A planning/review stage is read-only."
- Code: `src/logic/workflows/stages.py:212` (`tool_names=_read_only() + _shell()` under the
  comment "Read-only, per DR-008"). `run_command` and `stop_process` change state.
- Trigger / repro: as Tools-3 with `STAGES["plan"]` and `echo x > plan.py`: `'Exit code: 0'`,
  `plan.py` exists.
- Lean: `AutoSE.Tools.Stages.plan_stage_not_read_only`.
- Severity: medium (same reasoning as Tools-3).
- Security: yes.
- Fix: as Tools-3.

## Tools-7: a thin space (and other look-alike spaces) gets no note (DR-085), #71

**Fixed by nitheesh-me/autose#71.** `_is_invisible` takes every space of category Zs but U+0020
(so the en, em, thin and hair spaces, U+205F and U+1680 too) as well as category Cf past ASCII,
and `invisible_note` names every kind it finds, not three. `run_command` builds the note from the
whole result it returns, so a character in the error output is noted, and the line number is a
line of that result; it trims only ASCII whitespace from the ends, so a no-break space the output
starts with is kept and noted. A background start's result, with its first output, is noted too. Lean proves DR-085.c20 (`lookalike_spaces_noted`); the witness below is kept
untagged as `thin_space_unnoted` over `namedBefore`. The model does not cover which of
`run_command`'s outputs the note reads. The record below is as found.

- Claim: DR-085.c20, "When `read_file` or `run_command` output holds a left-to-right mark, a
  zero-width character or a look-alike space, one note says which, how many, where the first
  one is".
- Code: `src/logic/common/tools/invisible.py:18`: `_LOOKALIKE_SPACES` lists four spaces
  (U+00A0, U+2007, U+202F, U+3000); everything else must be category Cf. U+2002–U+200A (en,
  em, thin, hair spaces …) and U+205F are category Zs, so they get no note. Two smaller gaps in
  the same claim: the note names at most three kinds (`_MAX_NAMED`), so a fourth kind is not
  said; and `run_command` notes only its stdout (`shell.py`, `invisible_note(completed.stdout)`).
- Repro: `invisible_note("price:\u2009100") == ""`;
  `invisible_note("a\u2009b\u200e\u200b\u2060\ufeff")` names three of four kinds.
- Lean: `AutoSE.Tools.Slips.thin_space_unnoted`.
- Severity: low. The model writes a pattern that misses those lines, as the DR describes.
- Security: no.
- Fix: test `unicodedata.category(ch) == "Zs" and ch != " "` (all non-ASCII spaces), and say
  "and N more kinds" when there are more than three.

## Tools-8: the first part of a file written in parts is parse-checked (DR-085), #72

**Fixed by nitheesh-me/autose#72.** `write_file` takes its append branch whenever `append` is
set, so the first part of a new file is appended (the file is created) and not parse-checked.
Lean proves DR-085.c13 (`appends_unchecked`); the witness below is kept untagged as
`first_append_checked` over `writeCheckedBefore`. The record below is as found.

- Claim: DR-085.c13, "Appends are not checked, since a file written in parts is incomplete
  until the last one."
- Code: `src/logic/common/tools/filesystem.py:321`: the append branch is taken only `if append
  and target.exists()`; an append to a file that does not exist yet falls through to the
  whole-file write, which runs `python_problem`.
- Repro: `write_file("agent.py", "def answer(\n", append=True)` on a new file returns
  "… Warning: agent.py no longer parses as Python (SyntaxError at line 1: '(' was never closed);
  fix it before going on".
- Lean: `AutoSE.Tools.Slips.first_append_checked`.
- Severity: low. The warning tells the model to fix a file it has not finished writing.
- Security: no.
- Fix: skip `python_problem` whenever `append` is set.

## Tools-9: `edits` text with words after the array gets no position (DR-085), #73

**Fixed by nitheesh-me/autose#73.** When `raw_decode` reads a whole value and more text
follows, `_undecodable` names the character where that text starts and quotes up to 40
characters of it, and tells the model to leave that text out. Lean proves DR-085.c15
(`undecoded_text_located`); the witness below is kept untagged as `trailing_text_unlocated` over
`locatedBefore`. The record below is as found.

- Claim: DR-085.c15, "JSON text in `edits` that does not parse says where it breaks".
- Code: `src/logic/common/tools/editing.py:189` rejects text whose tail after the array is not
  only `]`, `}` or whitespace; `_undecodable` (`editing.py:196`) then calls `raw_decode`, which
  succeeds on the leading array, so the message has no "at character …" part.
- Repro: `edit_file("x.py", '[{"old_str": "a = 1", "new_str": "a = 2"}] then')` returns the
  generic "is not a JSON array" error with no position.
- Lean: `AutoSE.Tools.Slips.trailing_text_unlocated`.
- Severity: low.
- Security: no.
- Fix: in `_undecodable`, when `raw_decode` succeeds, report the position where the extra text
  starts.

## Tools-10: a misremembered `cwd` in the background runs at the root without saying so (DR-085), #74

**Fixed by nitheesh-me/autose#74.** The background branch of `run_command` puts the same "Ran in
the workspace root" line in front of the "Started in the background" result (not in front of a
refusal to start). Lean proves DR-085.c22 (`misremembered_root_said`); the witness below is kept
untagged as `background_move_unsaid` over `runsInBefore`. The record below is as found.

- Claim: DR-085.c22, "… runs at the workspace root, and the result says so."
- Code: `src/logic/common/tools/shell.py:125` builds the `moved` note, but the background branch
  (`shell.py:139`) returns `start_in_background(…, shown_cwd=".")` without it; only the
  foreground result gets the note.
- Repro: `run_command("sleep 3", cwd="/…/other/ws", background=True)` for a workspace
  `/…/runs/ws`: "Started in the background as process p1: sleep 3 …", no "Ran in the workspace
  root".
- Lean: `AutoSE.Tools.Slips.background_move_unsaid`.
- Severity: low. The model is not told to stop sending the wrong path.
- Security: no (it runs at the root, never at the path given).
- Fix: prepend `moved` to the background result as well.

## Tools-11: a denied write counts as a change, #119

**Fixed by nitheesh-me/autose#119.** In the write branch of `_iterate`, a call the executor did
not run (`result.executed` false, as for a denial) is handled like a failed one: it adds nothing
to `changes_made`, skips the revert check (so no "already wrote earlier" note), and leaves the
read tallies as they were. A denial is not recorded as a failed write and leaves the record as
it was; a call that did not run with an error result (unparseable arguments) is recorded, as
before. It counts as progress only when it is a new call: a denial names only the path, so its
text alone would make every declined write to one file look the same (found by the review of the
fix). Lean proves CODE.requires-changes (`change_needs_a_write_that_ran`, on `countsAsChange`,
which now reads `executed`); the witness below is kept untagged against the loop before this fix
(`countsAsChangeBefore`). The record below is as found.

Found while reviewing #113. Lean: `AutoSE.Tools.FailedWrite.denied_write_counts_as_change`.

- **Claim** CODE.requires-changes (added): "Whether finishing without one successful
  write_file/edit_file".
- **Code** the write branch of `_iterate` asks only `_is_error_result`; a `Denied: …` result is
  not an error, so it adds to `changes_made`, clears the read tallies, and on the revert path
  appends "this wrote content to … that this stage already wrote" to the denial.
- **Trigger** `require_edit_approval: true`, Execute's write denied.
- **Repro** `test_a_denied_write_is_not_counted_as_a_change`: no "make the changes" nudge.
- **Severity** low. **Security** no: the denial still holds; only bookkeeping is wrong.
- **Fix** skip the rest of the write branch when `result.executed` is false.

## Tools-12: a failed write resent after a background command changed its file is refused, #120

**Fixed by nitheesh-me/autose#120, with an amendment to DR-070 (2026-12-11).** When a write
fails, `_iterate` keeps what its target file then held (`failed_on`, a digest from
`BaseAgent._file_state`: the content's SHA-256, `absent`, or `unreadable`). A later send is
refused only while the file still has that digest; otherwise the record for that call is dropped
and it runs as a first send. Lean models the comparison as the oracle `Call.fileSame` and proves
DR-070.c8 (`refusal_states_checked_facts`) and the new DR-070.c9
(`resend_refused_only_while_file_same`); the witness below is kept untagged against the loop
before this fix (`onCallBefore120`). The differential test gains an `outside` step, `t.py`
rewritten between two calls. The digest is read before the write runs, so a rewrite during the
call is not taken for the content it failed against. The refusal still says "No file has changed
since"; the loop checks the write's own file. Not covered: a `write_file` that failed on a
folder above the file (a file in its place, no write permission) that a background command then
fixes; the file is still `absent`, so the resend is refused. A file past the journal's snapshot
cap is compared by size and modification time instead of read. The record below is as found.

Found while reviewing #113. Lean: `AutoSE.Tools.FailedWrite.background_change_unseen`.

- **Claim** DR-070.c8 (added): "The refusal states only facts the loop has checked: the same
  call failed before, and no file has changed since."
- **Code** the record is cleared only by a call; a background command (DR-062) can rewrite the
  file between two sends with no call in between.
- **Repro** `test_a_failed_write_is_not_refused_after_a_background_command_changed_its_file`.
- **Severity** low. **Security** no.
- **Fix** record the target file's digest with the failure and refuse only while it holds.

## Tools-13: a `run_command` refused by its own checks clears the failed-write record, #121

**Fixed by nitheesh-me/autose#121.** `run_command` now returns its refusals as `NothingStarted`
(a `str` subclass from `logic.common.tool`), the executor records that as
`ToolResult.started = False`, and `_may_have_changed_files` clears the record only for a call
that started. A command that timed out did start, so it still clears. Lean proves DR-070.c5
(`record_cleared_only_by_what_can_change_files`, now with the `started` flag); the witness below
is kept untagged against the loop before this fix (`onCallBefore121`). The record below is as
found.

Found while reviewing #113 (its `_may_have_changed_files` kept this case). Lean:
`AutoSE.Tools.FailedWrite.refused_command_clears_record`.

- **Claim** DR-070.c5.
- **Code** a missing `cwd` or a path outside the workspace returns `Error: …` before any shell
  starts; `_iterate` clears `failed_writes` anyway.
- **Repro** `test_a_command_refused_by_its_own_checks_does_not_clear_the_failed_write_record`.
- **Severity** low. **Security** no: the confinement check works; only the record is cleared.
- **Fix** let `run_command` say whether it started a process, and clear only then.

## Out-of-scope reclassifications

None. Every unmodelled claim in these DRs is now proved or refuted.

## Notes on proved claims, and other observations

- DR-085 (claims c1–c28 in `spec/claims/DR-085.toml`, model `AutoSE.Tools.Slips`):
  - c5 is proved for a quiet process: identical looks end the call at look 22 (1 new, 15
    patient, 6 stalled). A process that prints a new line before every look is new evidence
    each time, so the guard never ends watching it; with unlimited rounds (DR-030) nothing
    else does. Before DR-085 the identical-call refusal capped such looks.
  - c8: the raised limit is the largest `timeout N` anywhere in the command, including inside
    quotes (`echo '; timeout 900 x'`) and on a different part of a compound command
    (`sleep 1000; timeout 300 true` runs for 305 s). At `timeout 600` and above both timers
    end at 600 s and AutoSE's own "timed out" wins the race.
  - c24 (Plan/Design): DR-085 refuses commands that plainly write, and a script that writes from
    inside Python is not caught, as DR-085 says. Since #59 that gap is closed in Plan and Design
    by the read-only allowlist (DR-085.c33-c36), and DR-008.c3/c4 are proved.

- DR-007.c4 is proved as amended by DR-066 (DR-007's own header says so): a no-op entry is
  skipped, a batch of only no-ops is rejected; empty, missing, ambiguous and overlapping entries
  reject the batch. If the register should keep the original wording, the claim needs its quote
  or a note changed; the code follows the amendment.
- DR-007.c6 is proved as "the BOM flag is written back, and a consistently-CRLF file is written
  with no bare LF". A `new_str` with a lone `\r` can still leave a lone CR; DR-007 does not
  mention CR.
- DR-011.c1: `save` returns an existing artifact's path without checking its content. A write
  that failed half-way (`ENOSPC` after `O_EXCL` created the file) leaves a truncated file that
  every later identical call reports as "Full output saved to …". Disk-full is OS behaviour, so
  not filed; worth a write-to-temp-then-rename.
- DR-070.c6 holds, but a denied write (`Denied: …`) is treated as a success in `_iterate`
  (`src/logic/common/agent.py:846-856`, the success branch after the error check): `changes_made += 1`, the read tallies are cleared and
  the round counts as progress. A stage with `requires_changes` can therefore finish having
  changed nothing, once the user denies its edits.
- DR-073.c2/c6: Python's `str.upper` is Unicode-aware, so a Linux variable named
  `autoſe_x` (long s) is stripped as well (`"autoſe_x".upper() == "AUTOSE_X"`). Harmless, noted
  for completeness.
- DR-025.c6 is proved for `_git`'s translation; the model's `lower` is an oracle, the
  differential test uses ASCII.
- DR-008.c1 is a fact table (`registryAssignments`) checked by an AST scan of
  `BaseAgent.__init__`, plus a runtime check that a clone is a different object from the
  catalog entry.
- The `Names.fnmatchcase` mirror covers `*`, `?`, `[...]`, `[!...]` with ascending ranges and
  a literal unclosed `[`; Python's handling of descending ranges is not modelled (documented in
  the file, and the test's pattern grammar avoids them).
- No existing `spec/AutoSEModel/*.lean` mirror needed changing. `Tools.acceptedAsUnique` and the
  new `Edit.step` both mirror `_plan_replacement`; they agree (`step` uses `pyCount`).
