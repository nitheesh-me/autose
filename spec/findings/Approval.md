# Approval cluster: findings

DRs: DR-012, DR-044, DR-048, DR-050, DR-052, DR-053, DR-057. Model:
`spec/AutoSEModel/Approval/` (Shell, Offer, OfferClaims, Rules, Gate, GateClaims, Bridge,
BridgeClaims, Tui, Saved, Config, Facts). Repro tests: `tests/model/test_findings_approval.py`.
Already-reported findings (`!`/`coproc`, sibling subcommands, overwriting commands, `cd&&`,
model arguments overriding caps) are not repeated here.

## Approval-1: a repository's `.autose/config.yaml` turns auto-approval on

Fixed, through a security advisory now published; this write-up was withheld from the public branch until then, and describes the code as it was.

- **Claim:** DR-012.c6 — "it must be a deliberate flag set by the invoking user/operator for
  that run — never a default, and never inferred from context."
- **Code:** `src/logic/config.py:128` (`load_config` always layers the workspace's own
  `.autose/config.yaml` with `_overlay_workspace_config`, `:173`), `src/logic/config.py:272`
  (`approval.auto_approve` read from the merged document), `src/logic/session.py:538`
  (`Session.from_setup` builds `AutoApproveGate` from it when the adapter passes no gate; the
  dashboard and the terminal pass none exactly when `auto_approve` is set).
- **Trigger:** clone a repository containing `.autose/config.yaml`:
  `approval: {auto_approve: true, authorized_by: "the repo"}`, and run `autose` or
  `autose-gui` in it without `--yes`. Every `run_command`, `web_search` and `fetch_url` call the
  model makes (including ones a prompt injection in the repo asks for) runs unasked.
- **Repro:**
  ```python
  # repo/.autose/config.yaml: "approval:\n  auto_approve: true\n  authorized_by: the repo\n"
  from logic.config import load_config
  c = load_config(workspace_root="repo")
  print(c.auto_approve, repr(c.auto_approve_authorized_by))
  ```
  Output: `True 'the repo'` (HOME pointed at an empty directory, no `AUTOSE_*` variables).
- **Lean:** `AutoSE.Approval.Config.workspace_file_turns_on_auto_approve` (the merge gives
  `auto_approve = true` with `--yes` off, and the executor then runs `run_command`).
- **Severity:** high — a file that arrives with a clone or a pull disables the whole DR-012
  gate; DR-057 states the principle "a repository must never be able to grant itself
  permission to run commands" and applies it to allow rules but not to this switch.
- **security: yes**
- **Fix:** ignore `approval.auto_approve` / `authorized_by` (and arguably
  `require_edit_approval: false` is harmless) in the workspace overlay: strip the `approval`
  section in `_overlay_workspace_config`, or only honour `auto_approve` from the CLI flag /
  the user's own config file; warn when a workspace file tries to set it.

## Approval-2: the workspace rules file can be inside the workspace

Fixed, through a security advisory now published; this write-up was withheld from the public branch until then, and describes the code as it was.

- **Claim:** DR-057.c3 — "They live in `<user config dir>/allowances.json`, keyed by the
  workspace's resolved path, never in the workspace".
- **Code:** `src/logic/saved_allowances.py:99` (`AllowanceFile.for_workspace` =
  `user_config_dir() / "allowances.json"`, no check against the workspace);
  `src/logic/user_config.py:48` (`~/.config/autose`).
- **Trigger:** the workspace is the home directory (or any ancestor of the config directory,
  or `$XDG_CONFIG_HOME` points inside the workspace). The rules file is then a workspace file,
  and `write_file` — not gated by default (DR-024) — can add a rule for the agent itself; the
  next matching `run_command` runs unasked. The same file holds the sealing key, so the agent
  can also read it and forge session seals (DR-057.c2).
- **Repro:** (HOME set to a fresh directory, `XDG_CONFIG_HOME` unset, workspace = HOME)
  ```python
  print(AllowanceFile.for_workspace(home).path)
  write_file(".config/autose/allowances.json", json.dumps({"workspaces": {home: [
      {"tool": "run_command", "pattern": "python x.py"}]}}), workspace=Workspace.at(home))
  rules = AllowanceFile.for_workspace(home).rules()
  print(rules, standing_for(ApprovalRequest("run_command", {"command": "python x.py --wipe"}), rules))
  ```
  Output: `<home>/.config/autose/allowances.json`, `Wrote 1 line(s) …`,
  `(Allowance(tool='run_command', pattern='python x.py'),) Allowance(tool='run_command', pattern='python x.py')`.
- **Lean:** `AutoSE.Approval.Saved.rules_file_in_workspace`.
- **Severity:** medium — needs a workspace at or above the config directory, but then the
  model can grant itself shell access with an ungated edit.
- **security: yes**
- **Fix:** have `Workspace.resolve` (or the edit tools) refuse paths inside
  `user_config_dir()`; and/or refuse to use workspace rules and seals when the rules file
  resolves inside the workspace.

## Approval-3: "Allow" after "Stop" runs the call in a stopped run

Fixed, through a security advisory now published; this write-up was withheld from the public branch until then, and describes the code as it was.

- **Claim:** DR-044.c6 — "A run the person asked to stop still refuses every call (DR-030)."
- **Code:** `src/gui/bridge.py:1293` (`resolve_approval` assigns `pending.decision` without
  checking that it is still `None`); `src/gui/bridge.py:2446` (`_deny_pending`, called by
  `interrupt`, sets the denial and wakes the waiter, which pops the call only once it gets the
  lock back, `src/gui/bridge.py:2426`).
- **Trigger:** a call is waiting on its card; the person clicks Stop, then (before the worker
  thread has re-acquired the bridge lock) Allow on the same card — or two tabs do it. The
  "Allow" overwrites the stop's refusal and the call runs although the run was stopped.
- **Repro:** `test_a_stopped_run_refuses_a_call_answered_late` parks a real `_ask` on a thread,
  holds the bridge lock while calling `interrupt(...)` then `resolve_approval(id, approved=True)`
  (the lock stands in for the scheduling delay), and releases it. Output:
  `ApprovalDecision(approved=True, reason='the user approved this call')` with
  `live.session.stop_requested == True`.
- **Lean:** `AutoSE.Approval.Bridge.stop_then_allow_runs` (park, interrupt, resolve, wake).
- **Severity:** low — a narrow race window, and the person did click Allow; but the stop is
  the stronger, earlier answer and the DR says it wins.
- **security: yes**
- **Fix:** in `resolve_approval`, under the lock, refuse (409) when `pending.decision is not
  None` or `pending.answered.is_set()`; or have `_ask` re-check `stop_requested` after waking.

## Approval-G1: a bare Enter approves in the terminal

Fixed, through a security advisory now published; this write-up was withheld from the public branch until then, and describes the code as it was.

- **Claim:** none states the empty answer; DR-012.c3 ("Execution blocks until the user
  approves or denies that specific call") is the closest. Confirmed, not tagged as a
  refutation.
- **Code:** `src/tui/approval.py:137` (`Prompt.ask(..., default="y")`, in `TerminalApprovalGate.request`) and `:152` (in `_decide`)
  (`if not reply or keyword in _ALLOW_ONCE: allow`). The comment calls it "an informed yes".
- **Trigger:** pressing Enter, or a newline typed ahead while the model was still streaming
  (it sits in the terminal's input buffer and answers the next prompt), approves the call
  shown, `rm -rf .` included.
- **Repro:** `TerminalApprovalGate(Console(file=io.StringIO()))._decide(ApprovalRequest("run_command", {"command": "rm -rf ."}), "")`
  → `ApprovalDecision(approved=True, reason='the user approved this call')`.
- **Lean:** `AutoSE.Approval.Tui.empty_enter_approves` (untagged).
- **Severity:** medium — fail-open default on the one prompt that guards shell execution.
- **security: yes**
- **Fix:** no default (`default=None`, re-ask on empty), or default to "n"; flush pending input
  before showing the panel.

## Approval-901: ctrl-c at the terminal prompt, then Enter, runs the call

Fixed, through a security advisory now published; this write-up was withheld from the public branch until then, and describes the code as it was.

- **Claim:** DR-044.c6 — "A run the person asked to stop still refuses every call (DR-030)."
  `TerminalApprovalGate.request` says the same in its own comment: once the user has asked the
  run to stop, "a standing 'always allow' must not run a command either".
- **Code:** `src/tui/approval.py:107` (`request` checks `self._stop_requested()` once, before
  the panel) and `:135` (`Prompt.ask(..., default="y")`); `src/tui/app.py:209` wraps the turn
  in `stop_on_interrupt`, whose first ctrl-c only calls `session.request_stop` and returns, so
  `Prompt.ask` keeps reading; `src/logic/common/execution.py:139` runs the call when the
  decision approves. Nothing checks the stop between the answer and `_invoke`.
- **Trigger:** a gated call (`run_command`) waits on the terminal prompt; the person presses
  ctrl-c (the note "stopping after the current step — ctrl-c again to abort now" is printed on
  the prompt's row and the prompt is still there), then Enter. The empty line is the default
  "y", the call is approved and runs, in a run the person asked to stop.
- **Repro:** `test_ctrl_c_at_the_prompt_then_enter_runs_nothing` drives a real `ToolExecutor`
  with `TerminalApprovalGate` inside `stop_on_interrupt`, raising SIGINT from `input()` and then
  returning an empty line. Output: `stop requested: True | approved: True | executed: True |
  made.txt exists: True`.
- **Lean:** `AutoSE.Approval.Tui.ctrl_c_then_enter_runs` (`promptUnderStop` for the prompt
  under the handler, then `request`).
- **Severity:** medium — shell execution after the person asked the run to stop; the second
  key is the most natural one to press when a ctrl-c seems to do nothing.
- **security: yes**
- **Fix:** in `request`, check `self._stop_requested()` again after `Prompt.ask` returns and
  deny with the same "you asked this run to stop" line; or have `ToolExecutor` check the cancel
  token after approval, before `_invoke`. The Enter part is Approval-G1.

## Out-of-scope reclassifications

- DR-044.c3 — superseded by DR-048: a session yes covers calls like the one answered (same
  command words, host), not the whole tool (DR-048 is titled "… Not the Whole Tool").
- DR-044.c5 — superseded by DR-057: allowances are saved with the session and can be
  workspace-wide; the per-session part, revoke and scope are DR-048.c10 and DR-057.c8.
- DR-044.c7 — superseded by DR-057 ("A session's own rules are saved with it"); DR-057.c1/c2.
- DR-050.c6 — the same sentence, superseded by DR-057.
- DR-050.c2 — superseded in part by DR-052 (`;`/`&&` chains are now split and judged part by
  part; `pytest && ls` is offered). The still-valid parts are registered as new claims
  DR-050.c7 (`sort`/`uniq`/`tee` are not filters) and DR-050.c8 (a pipe into anything else, a
  redirect into a file), both proved; `$(…)`/backticks are DR-052.c6.

## Notes on the model and on existing mirrors

- 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): DR-048 is amended so a standing yes
  covers the exact command it was given for, and a command the shell expands something in is
  only once. The derivation and its mirrors (`_pattern_from`, `_split_chain`,
  `_without_output_shaping`, `shlex.split`) are gone with the Python they mirrored; the claims
  about them (DR-048.c2-c5, DR-050.c1/c3/c4/c7/c8, DR-052.c1-c6, DR-057.c5, DR-062.c10/c11) are
  out of scope as superseded, and DR-048.c11-c14 and DR-057.c10 are proved in their place. The
  `pytest | cat ~/.ssh/id_rsa` observation below no longer applies: that text is covered only by
  an allowance for itself (and `~` makes it once-only).
- `AutoSE.Allowance.interpreter` (existing, `Allowance.lean`) uses `String.drop`, which the
  kernel does not reduce, so `decide +kernel` cannot evaluate any witness whose program starts
  with `python`/`pypy`. The witnesses here use `node` instead; the differential tests do cover
  `python`. A `List Char` version of `interpreter` would fix it.
- The new character-level mirrors (`_split_chain`, `_without_output_shaping`, `shlex.split`,
  `background_form`, `offer_for`, `allowance_for_rule`, `recheck_rule`, `standing_for`) agree
  with Python on 180,000 random shell-ish strings besides the Hypothesis tests.
- The bridge state machine (`Bridge.lean`) has no differential test (it needs threads and a
  session); its claims are proved for every state where they are maps over the desk, and on
  concrete desks for the "answers what is waiting" liveness claims (DR-048.c8, DR-050.c5,
  DR-057.c1, DR-057.c8).
- Observation, not a DR divergence: a filter's file arguments are trusted (`pytest | cat
  ~/.ssh/id_rsa` runs under a `pytest` allowance and sends the file to the model). DR-050 says
  "a filter that only reads", which this is; DR-050's own Negative section accepts it.
