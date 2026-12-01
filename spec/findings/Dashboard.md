# Dashboard cluster: findings

DRs: DR-027, DR-029, DR-031, DR-032, DR-033, DR-037, DR-040, DR-042, DR-047, DR-051, DR-054,
DR-062, DR-064. Lean: `spec/AutoSEModel/Dashboard/`. Tests: `tests/model/test_differential_dashboard.py`
(mirrors and fact tables), `tests/model/test_findings_dashboard.py` (strict-xfail repros, marker
`model finding, Dashboard-<n>`). Every repro below was run against the current tree; the quoted
output is what it printed.

## Dashboard-1: a cross-origin `Origin` on the same host is not refused

- **Claim:** DR-029.c5, "Loopback by default; a per-run token the browser must present; the `Host`
  header must name a host we serve (which is what stops DNS rebinding); a cross-origin `Origin` is
  refused."
- **Code:** `src/gui/server.py:574` (`_origin_allowed`): `return _hostname(urlparse(origin).netloc) in allowed`.
  Only the host name is compared. The scheme and port are ignored.
- **Trigger:** the dashboard runs on `127.0.0.1:8765`, and a page served by another local program
  (`http://localhost:3000`, say a dev server or a hostile local page) sends a request.
  `Origin: http://localhost:3000` passes. That page is another origin, and the docstring says no
  other page in the user's browser can post a prompt. The token is now the only thing that stops it.
- **Repro** (`test_a_cross_origin_origin_is_refused`):
  ```python
  h = DashboardHandler.__new__(DashboardHandler); h.server = S()  # host 127.0.0.1, token t0k
  h.headers = {"Host": "localhost:8765", "Origin": "http://localhost:3000"}
  h._authorized({"token": ["t0k"]})
  ```
  Output: `DR-029.c5 authorized: True refusals: []`
- **Lean:** `AutoSE.Dashboard.Server.other_port_origin_passes`
- **Severity:** low. The token is still required on every API call, and a page on another port
  cannot read it. One of the four layers is weaker than documented.
- **security:** yes (network trust boundary)
- **Fix:** compare the whole origin, meaning scheme, host and port, against the origins the server
  answers for (`http://<allowed host>:<bound port>`).
- The two parts of c5 that hold were added as claims and proved: DR-029.c8 (the token is required,
  `token_required`) and DR-029.c9 (Host must be served, `host_must_be_served`).

## Dashboard-2: a running session's tier can be changed

- **Claim:** DR-031.c5, "Refused for that session only: a second prompt into it (409 …), and
  changing its tier, model, or history while it works."
- **Code:** `src/gui/bridge.py:1890` (`request_tier`) never calls `_require_idle`.
  `select_model` and `clear_history` do call it.
- **Trigger:** `POST /api/tier` while that session's turn runs.
- **Repro** (`test_a_running_session_s_tier_cannot_be_changed`): `bridge.submit("a long task")`,
  then `bridge.request_tier("craft")` while the turn is parked. Output: `Failed: DID NOT RAISE BridgeError`.
- **Lean:** `AutoSE.Dashboard.Desk.tier_changes_while_running`
- **Severity:** low. The running turn has already fixed its tier. The change mutates `Session._tier`
  from the HTTP thread while the worker may ratchet it, so the tier the next turn sees is racy.
- **security:** no
- **Fix:** call `self._require_idle(live)` in `request_tier`, or amend DR-031 if this is deliberate
  since DR-049.

## Dashboard-3: `workflow_started` does not survive a full timeline

- **Claim:** DR-033.c1, "… up to 400 entries. When full, the oldest entry after the first is
  dropped, so `workflow_started` survives."
- **Code:** `src/gui/bridge.py:445` (`_Live.record`: `del self.timeline[1]`). The first recorded
  event is the turn's first event, and `workflow_started` is not always that event. With automatic
  classification (the dashboard's default, `auto_classify = default_tier is None`), `Session.stream`
  emits `classification_started` and `classification_finished` first.
- **Trigger:** a classified staged run with more than 400 timeline events. At event 402,
  `workflow_started` is the entry at index 1 and is deleted.
- **Repro:**
  ```python
  for kind in ["classification_started", "classification_finished", "workflow_started"] + ["tool_called"] * 399:
      live.record({"event": kind, "message": "", "data": {}})
  ```
  Output: `DR-033.c1 workflow_started kept: False head: ['classification_started', 'tool_called']`
- **Lean:** `AutoSE.Dashboard.Live.workflow_started_dropped` (398 more events keep it, 399 drop it)
- **Severity:** low. A page opened late in a long run cannot rebuild the stage list of the work card.
- **security:** no
- **Fix:** pin `workflow_started` by kind, not by position. For example, drop the oldest entry
  whose `event` is not `workflow_started`.

## Dashboard-4: an unattended run's gated call can go ahead without `--yes`

- **Claim:** DR-047.c13, "An approval-required call in it is denied immediately … The only
  exception is a dashboard started with `--yes`"
- **Code:** `src/gui/bridge.py:2401`. `_ask` checks `standing_for(request, self._rules_for(live))`
  before the `if live.unattended:` denial at line 2410. `_rules_for` correctly drops the workspace
  rules for an unattended session (DR-057), but it keeps the session's own `live.allowances`. A rule
  can be added to an unattended session through `POST /api/allowances` with its `session` id
  (`add_allowance`, which does no unattended check). `_make_room_for_unattended` and
  `start_unattended` never reuse a session, so a fresh unattended session starts with no rules. A
  person must add the rule. After that, every later gated call in that run that the rule covers goes
  ahead with nobody asked.
- **Trigger:** a schedule's session is running. The person adds `run_command: pytest` for that
  session from the Allowed page. The run's `pytest -q` executes although the dashboard was not
  started with `--yes`.
- **Repro** (`test_an_unattended_run_never_runs_a_gated_call_without_yes`):
  ```python
  live.unattended = True
  bridge.add_allowance("run_command", "pytest", session_id=live.id)
  bridge._ask(live, ApprovalRequest("run_command", {"command": "pytest -q"}))
  ```
  Output: `ApprovalDecision(approved=True, reason='pytest … commands were allowed for the rest of this session')`
- **Lean:** `AutoSE.Dashboard.Queue.unattended_own_rule_allows`
- **Severity:** low. It takes a deliberate act by the person on that very session. Still, the DR
  and DR-057 ("A rule given for the person's own sessions is not consent for runs nobody is
  watching") both say only `--yes` lifts the denial.
- **security:** yes (approval/allowance handling)
- **Fix:** in `_ask`, check `live.unattended` before standing rules, or have `add_allowance` refuse
  (or defer) a rule for an unattended session. Otherwise amend DR-047 to name this exception.

## Dashboard-5: a second unreadable automation file replaces the first kept copy

- **Claim:** DR-047.c15, "An unreadable file is reported in `problems` and kept as
  `automation.json.unreadable` rather than overwritten."
- **Code:** `src/logic/automation.py:1068-1070` (`_save`). The copy is always written to one fixed
  name, `os.replace(self._path, kept)`, which overwrites any earlier `.unreadable`.
- **Trigger:** a bad merge leaves `automation.json` unreadable, and the dashboard saves, which moves
  copy A aside. Later another bad merge happens and the dashboard saves again. Copy B replaces A,
  and A's definitions are gone.
- **Repro:** write `{ first broken copy`, `add_schedule`, write `{ second broken copy`, `add_schedule`.
  Output: `DR-047.c15 kept: { second broken copy`
- **Lean:** `AutoSE.Dashboard.Automation.second_unreadable_overwrites_first`
- **Severity:** low. It takes two separate corruptions, each followed by a save.
- **security:** no
- **Fix:** keep each copy under a unique name (a timestamp suffix), or refuse to overwrite an
  existing `.unreadable`.

## Dashboard-6: a SIGTERM during a headless run leaves no terminal line

- **Claim:** DR-027.c1, "exactly one terminal `result` or `error`."
- **Code:** `src/tui/headless.py:147-151`. Inside `exit_cleanly_on_termination()` (DR-062),
  SIGTERM and SIGHUP raise `SystemExit(128+signum)`. `run_headless` catches only `AutoSEError` and
  `KeyboardInterrupt`. The `finally` closes the session, and the exception propagates before any
  `error` line is written. The same happens for any other non-`AutoSEError` exception out of
  `Session.run`.
- **Trigger:** `kill <pid>` of `autose --json …` during a turn.
- **Repro** (`test_a_sigterm_still_ends_the_stream_with_one_terminal_line`): `Session.run` is
  patched to raise `SystemExit(143)`, which is what `_exit_on_signal` raises. The stream is
  `['started']`, and the count of `result` plus `error` lines is `0`.
- **Lean:** `AutoSE.Dashboard.Headless.sigterm_leaves_no_terminal`
- **Severity:** med. A CI script reading the stream sees no terminal object for a run that was
  terminated, which is exactly the case DR-030 and DR-062 wanted to make orderly.
- **security:** no
- **Fix:** catch `SystemExit` (and `Exception`) around the turn, write
  `{"type": "error", "kind": "terminated"|type(exc).__name__}` with `last=True`, then re-raise or
  return the code.

## Dashboard-7: the process manager is not injected by the executor

- **Claim:** DR-062.c9, "the manager is injected by the executor, and a model-supplied
  `processes` argument is dropped like `workspace` is."
- **Code:** `src/logic/common/execution.py:199`. `_invoke` injects only `workspace=`. The manager
  is bound by the stage's tool binding (`functools.partial(..., processes=...)` in
  `src/logic/workflows/stages.py:265-271` and `spark.py:137-141`). The second half holds:
  `_RESERVED_ARGUMENT_NAMES` drops `processes`. It was added and proved as DR-062.c18.
- **Repro** (`test_the_executor_injects_the_process_manager`): a tool that needs `processes` is
  run through `ToolExecutor`. It is never called (`seen == []`). The executor answers
  `Error: invalid arguments … missing … 'processes'`.
- **Lean:** `AutoSE.Dashboard.Facts.executor_injects_no_manager`
- **Severity:** low. The DR is inaccurate about where the manager is wired in. Behaviour is the same
  for the built-in tools. Any tool registered without the partial gets `processes=None` and refuses
  background commands, which fails closed.
- **security:** no
- **Fix:** correct the DR text, or move the injection into the executor next to `workspace`.

## Out-of-scope reclassifications

- **DR-032.c4** ("A Pro config's `tuning.forge` section and `prompts.design` override are ignored
  …"): superseded by DR-054. Forge ships in the free edition, and both are honoured (DR-054.c5,
  proved). This follows the existing precedent of DR-032.c2.
- **DR-037.c6** ("A finished turn's steps are not persisted …"): superseded by DR-055, which keeps
  `TurnRecord.trace` and serves it at `GET /api/steps`.
- **DR-040.c5** ("Undo is still the latest writing turn only; an older turn's changes can be read
  but not reverted from here."): superseded by DR-061 (`Session.undo_file(turn, path)`,
  `POST /api/undo` with a turn).

## Modelling notes (not refutations)

- **Fact tables.** These claims are stated over tables mirrored from the source, and
  `test_tables_match_the_source` recomputes every table with `ast` or at runtime: DR-027.c2, c6, c7;
  DR-031.c3; DR-033.c3, c7; DR-037.c1, c4; DR-040.c3; DR-047.c9, c12; DR-051.c1; DR-054.c1, c2, c3,
  c5; DR-062.c9, c13, c15, c18; DR-064.c9.
- **Mirrors without a differential test.** The desk, queue and approval decisions (`Desk.lean`,
  `Queue.lean`) and the headless control flow (`Headless.lean`) have none: they are methods of a
  live bridge or a whole run. The findings repros exercise them on the real code.
- **DR-029.c4 / DR-031.c12** are proved in the form "every approval comes from a person: an
  answer, a rule they added, or YOLO", and "unanswered with no rule and no YOLO is denied". YOLO
  (DR-053) and standing rules (DR-044/048/057) are later, explicit consents.
- **DR-047.c2** is proved over an abstract calendar (`Date.real`) and the search window as a list
  of real days. The real `_search` walks `datetime` days from 2024-01-01 for eight years.
- **DR-047.c3** is proved for any cadence whose `next_after(m) > m`. Both cadences satisfy this,
  `IntervalCadence` by arithmetic and `CronCadence._search` by its `stamp > moment` guard.
- **DR-054.c2:** the Design stage has no file-writing tool (`can_write` is false), but it does have
  `run_command`, which is approval-gated and can write through the shell. The same is true of Plan.
- **Minor, not tied to a claim:**
  - `_origin_allowed` calls `urlparse`, which raises `ValueError` on an unbalanced `[` in `Origin`.
    The request dies without a response. That fails closed, but no 403 is sent.
  - `_queue` lowercases the item id (`_optional_str`). A queued item restored from a hand-edited
    file with an upper-case id cannot be removed or moved (404).
  - `read_workspace_file` matches skipped folders by exact name, so on a case-insensitive file
    system `.GIT/config` is readable from the Files view. This was not refuted because it depends
    on the file system.
- **Existing mirrors:** `AutoSE.Outcome.advances` (gui.bridge.SessionBridge._work) was reused
  unchanged. No problems were found in it.
