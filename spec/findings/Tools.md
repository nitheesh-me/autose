# Tools cluster: findings

DRs: DR-007, DR-008, DR-011, DR-025, DR-066, DR-070, DR-073, DR-074. Lean model in
`spec/AutoSEModel/Tools/`; differential tests in `tests/model/test_differential_tools.py`;
strict-xfail repros in `tests/model/test_findings_tools.py`.

Already-known findings modelled here without a new report: DR-007.c3 (overlapping `old_str`,
#15, existing theorem) and DR-008.c6 (validate has `write_file`, #16, now
`Tools.Stages.validate_has_write_file`, tagged with issue 16, plus a strict-xfail test).

## Tools-1: a small output cap previews neither the beginning nor the end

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

## Tools-3: the design stage can write any file, not only decision records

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

## Tools-4: the plan stage is not read-only

- Claim: DR-008.c4, "A planning/review stage is read-only."
- Code: `src/logic/workflows/stages.py:212` (`tool_names=_read_only() + _shell()` under the
  comment "Read-only, per DR-008"). `run_command` and `stop_process` change state.
- Trigger / repro: as Tools-3 with `STAGES["plan"]` and `echo x > plan.py`: `'Exit code: 0'`,
  `plan.py` exists.
- Lean: `AutoSE.Tools.Stages.plan_stage_not_read_only`.
- Severity: medium (same reasoning as Tools-3).
- Security: yes.
- Fix: as Tools-3.

## Tools-5: a git pathspec can name a file outside the workspace

- Claim: DR-025.c3, "It is resolved through `Workspace` — so it cannot name a file outside the
  root — and placed after a `--` separator".
- Code: `src/logic/common/tools/git.py:124-138` (`_pathspec`). `Workspace.resolve(":/secret.txt")`
  is `<root>/:/secret.txt`, inside the root, and its display `:/secret.txt` is passed after
  `--`. Git still reads pathspec magic after `--`: `:/x` and `:(top)x` mean `x` from the top of
  the repository. When the workspace is a subdirectory of a repository (a monorepo package),
  `git_diff` and `git_log` then show files outside the workspace.
- Trigger: repository `repo/` with a changed `secret.txt`, workspace `repo/ws`,
  `git_diff(":/secret.txt")` or `git_log(5, ":(top)secret.txt")`.
- Repro:
  ```python
  ws = Workspace(Path(".../repo/ws"))
  git_diff(":/secret.txt", workspace=ws)
  # 'diff --git a/secret.txt b/secret.txt\n...\n-secret\n+changed-secret\n'
  git_log(5, ":(top)secret.txt", workspace=ws)   # 'b3c5314  2026-12-02  a  two'
  git_diff("../secret.txt", workspace=ws)         # 'Error: path escapes the workspace root; ...'
  ```
- Lean: `AutoSE.Tools.Git.pathspec_magic_escapes` (git's reading of `:/` is modelled as
  `gitTarget`, documented as git's behaviour, not AutoSE's).
- Severity: medium. Read-only disclosure of other files' diffs and history in the same
  repository, with no approval prompt (the git tools are ungated by design).
- Security: yes (path handling).
- Fix: pass `--literal-pathspecs` (or set `GIT_LITERAL_PATHSPECS=1` in `run_git`'s
  environment), and/or prefix the pathspec with `:(literal)`; also consider scoping
  `git_status` output to the workspace when it is a subdirectory of the repository.

## Tools-6: the browser AutoSE opens inherits AutoSE's settings

- Claims: DR-073.c1, "**Every child AutoSE starts gets this process's environment with the
  `AUTOSE_` prefix removed.**", and DR-073.c3, "**Every site, no exceptions.** Four places in
  `src/` start a child that does work:".
- Code: `src/gui/cli.py:238-240` (`serve`): `threading.Thread(target=webbrowser.open, ...)`.
  `webbrowser` starts the browser (or the `$BROWSER` command) with `subprocess.Popen` and no
  `env=`, so it inherits `os.environ` whole, `AUTOSE_API_KEY` included. DR-073 names only
  `taskkill` as an exception.
- Trigger: starting the dashboard (`serve`, browser opening is the default; `--no-browser`
  turns it off) with `AUTOSE_API_KEY` exported.
- Repro (stdlib behaviour the call relies on):
  ```sh
  AUTOSE_API_KEY=sk-test BROWSER=./dump.sh python3 -I -c \
    "import webbrowser; webbrowser.open('http://127.0.0.1:1/')"
  # dump.sh writes `env | grep AUTOSE_`:  AUTOSE_API_KEY=sk-test
  ```
- Lean: `AutoSE.Tools.Env.browser_inherits` over the `sites` fact table, which
  `test_fact_tables` recomputes from the source (every `subprocess.run`/`Popen` call and every
  `webbrowser.open` reference, with its `env=`).
- Severity: low. The browser is the user's own program, but the DR's stated reason
  ("`AUTOSE_API_KEY` reaching a child is a key handed to a program nobody vetted") applies to
  `$BROWSER` too.
- Security: yes (secret handling).
- Fix: open the browser from a helper that runs the platform opener with
  `env=child_environment()`, or list this site as a deliberate exception in DR-073.

## Out-of-scope reclassifications

None. Every unmodelled claim in these DRs is now proved or refuted.

## Notes on proved claims, and other observations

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
