# Dashboard cluster: findings

DRs: DR-027, DR-029, DR-031, DR-032, DR-033, DR-037, DR-040, DR-042, DR-047, DR-051, DR-054,
DR-062, DR-064. Lean: `spec/AutoSEModel/Dashboard/`. Tests: `tests/model/test_differential_dashboard.py`
(mirrors and fact tables), `tests/model/test_findings_dashboard.py` (strict-xfail repros, marker
`model finding, Dashboard-<n>`). Every repro below was run against the current tree; the quoted
output is what it printed. Dashboard-8 to Dashboard-13, and Dashboard-18, were found by running the dashboard, not by
the model (marker `dashboard finding, Dashboard-<n>`): their claims are out of scope or missing,
so they have no Lean witness.

## Dashboard-1: a cross-origin `Origin` on the same host is not refused

Fixed, through a security advisory now published; this write-up was withheld from the public branch until then, and describes the code as it was.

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

**Fixed by nitheesh-me/autose#31.** `request_tier` now calls `_require_idle` before anything
else, so a working session's tier, Auto included, is refused with 409 like its model and history;
another session's tier still changes. The dashboard's tier switch, already disabled while the
session runs, now looks disabled and says why. Lean proves DR-031.c5
(`AutoSE.Dashboard.Desk.busy_session_refuses_changes`); the old witness is now
`tier_changed_while_running_before_fix`, over `requestTierBeforeFix`. The record below is as found.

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

**Fixed by nitheesh-me/autose#32.** A full timeline now drops its oldest entry that is neither the
first nor `workflow_started` (the oldest after the first only if every one is `workflow_started`),
so `workflow_started` survives wherever classification put it. DR-033 is amended to say so
(DR-033.c8). Lean proves DR-033.c1 (`AutoSE.Dashboard.Live.workflow_started_survives`: every
other event is recorded, as the newest entry; until full the timeline is the turn's events minus
the deltas; at most 400 entries, no delta, `workflow_started` kept once recorded) and DR-033.c8
(`full_timeline_drops_oldest_other`); the old witness is now `workflow_started_dropped_before`,
over `recordBefore`, and the same input is `workflow_started_kept_after`. The repro is now an
ordinary regression test. The record below is as found.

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

Fixed, through a security advisory now published; this write-up was withheld from the public branch until then, and describes the code as it was.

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

**Fixed by nitheesh-me/autose#33.** `_save` keeps the first copy as `automation.json.unreadable`
and a later one, while an earlier copy is still there, as `automation.json.unreadable.2`, `.3`, …:
the first such name not taken. DR-047 is amended to say so (DR-047.c20). Lean proves DR-047.c15
(`AutoSE.Dashboard.Automation.unreadable_never_lost`) and DR-047.c20
(`kept_copy_never_replaced`), over a store whose kept copies are a list; the old witness is now
`second_unreadable_overwrites_first_before`, over `saveBefore`, and the same input is
`second_unreadable_kept_after`. The differential test `test_unreadable_saves` checks the mirror
against the real store. The repro is now an ordinary regression test, extended to a third copy.
The record below is as found.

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

**Fixed by nitheesh-me/autose#34.** `run_headless` now writes the `error` line for a SIGTERM or
SIGHUP (`kind: "terminated"`) and for any other exception from the turn, from `close()` after it,
from setting up after the `started` line (including a kill or ctrl-c there) or the result line,
then raises it again where it should; a ctrl-c in the middle of a line no longer deadlocks the
writer. Lean proves exactly one terminal line, last, for each of those endings
(`AutoSE.Dashboard.Headless.one_terminal_line`). The record below is as found.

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
- **Lean:** `AutoSE.Dashboard.Headless.sigterm_leaves_no_terminal` (now `sigterm_ends_with_error`)
- **Severity:** med. A CI script reading the stream sees no terminal object for a run that was
  terminated, which is exactly the case DR-030 and DR-062 wanted to make orderly.
- **security:** no
- **Fix:** catch `SystemExit` (and `Exception`) around the turn, write
  `{"type": "error", "kind": "terminated"|type(exc).__name__}` with `last=True`, then re-raise or
  return the code.

## Dashboard-7: the process manager is not injected by the executor, #60 (fixed)

- **Fixed** (2026-12-12, #60): DR-062 amended per Discussion #140, so the record now says what the code does. DR-062.c9 is restated and proved by `AutoSE.Dashboard.Facts.binding_supplies_manager`; the old witness is kept untagged as `executor_injects_no_manager_before`, and the repro is an ordinary test.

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

## Dashboard-8: a run stopped at the re-plan review is marked as stopped at Validate, #103

**Fixed by nitheesh-me/autose#103.** `routeFromRecord` marks halted the stage of the route's last
`stage` step, as `followups._last_stage` does, and `stationNote` says which pass it stopped in
("stopped here · pass 2"). The repro is now an ordinary regression test, which also checks the
notes. The record below is as found.

Found in the dashboard while fixing #37 (#100), with Validate put back in craft as before DR-083.
No Lean witness: the route is drawn in the browser.

- **Claim:** none. No DR sentence covers the route's "stopped here". The run's own stop message
  ("during the plan stage") and `followups._last_stage` (the last stage the route started) both
  name Plan.
- **Code:** `src/gui/static/route.js:19-44` (`routeFromRecord`) keeps each stage once, in
  first-seen order, and marks the last of those halted. After a loopback to Plan that is Validate.
- **Repro** (`test_a_run_stopped_after_a_loopback_is_marked_where_it_stopped`, node): the stored
  route `plan, execute, validate, loopback→plan, plan` with `succeeded=false` gives
  `validate halted`.
- **Severity:** low. Only a run with a loopback reaches it, and no tier runs Validate since
  DR-083; a session saved before DR-083 is drawn the same way.
- **security:** no
- **Fix:** mark the stage of the route's last `stage` step, as `_last_stage` does.

## Dashboard-9: while a run works, the menu says nothing changed and nothing to undo, #104

**Fixed by nitheesh-me/autose#104.** `runningEdits` (palette.js) counts the running run's edits as
the Changes tab does, and the Changes tab now uses it. While a run that has written is going, the
menu's Undo and Open the diff are unavailable "after this run", and the session bar's Changes button, still disabled until a run with changes has
finished (the diff viewer shows finished runs), says "This run has made 1 edit so far; its diff
opens here when it finishes". The repro is now an ordinary regression test;
`test_the_changes_button_counts_the_running_run_s_edits` covers the button. The record below is as
found.

Found in the dashboard while fixing #37 (#100). No Lean witness: DR-060.c6 is out of scope
(browser rendering).

- **Claim:** DR-060.c6, "what it refuses during a run is shown as unavailable with the reason."
- **Code:** `src/gui/static/palette.js:242-280` (`paletteThisRun`) and
  `src/gui/static/app.js:1148-1155` (`renderSessionBar`) count only `state.history`, the
  finished runs. The Changes tab counts the running turn's edits (`app.js:2061-2063`).
- **Repro** (`test_the_menu_gives_the_run_as_the_reason_while_a_run_has_written`, node): with
  `state.running` and no finished run, Undo is unavailable with "nothing to undo", not
  "after this run"; Open the diff says "nothing changed yet".
- **Severity:** low. It says nothing changed while files are being changed; nothing is lost.
- **security:** no
- **Fix:** while a run is going, give the run as the reason ("after this run"), and count the
  running turn's edits in the Changes button and the diff row.

## Dashboard-10: a stop on the dashboard says to use the terminal's `/diff` and `/undo`, #105

**Fixed by nitheesh-me/autose#105.** `_cancellation_message` names the files, then says
`WorkflowRequest.review_changes`: the words of the Adapter showing it. `Session` passes them
from `review_changes_with`. The default is the terminal's "Review them with /diff; /undo puts back
what it can."; the bridge sets `dashboard_review_changes` for every session it opens, which names
"See the diff" and the diff viewer's "Undo these changes", not the session bar's Changes button,
whose label is hidden on a narrow screen. It names the undo button only when the stopped run is
the one it reverts (after #102 a run whose changes undo can never put back is passed over), and
no control when AutoSE kept no copy of any change. DR-045 is amended to say so (DR-045.c16 to
c22, out of scope like c15). The repro is now an ordinary regression test. The record below is as
found.

Found in the dashboard while fixing #37 (#100). No Lean witness: DR-045.c15 is out of scope
(message text).

- **Claim:** DR-045.c15, "That message names the files already changed and how to review or
  revert them."
- **Code:** `src/logic/workflows/staged.py:1033-1053` (`_cancellation_message`) always says
  "Review them with /diff, or revert them with /undo." The dashboard shows it as the answer of
  every stopped run that changed a file. It has no such commands: typed into its request box,
  `/diff` is sent to the model as a new request (`SessionBridge.submit`).
- **Repro** (`test_a_dashboard_stop_does_not_name_terminal_commands`): a craft run over the
  bridge writes `retry.py`, waits on approval, and is stopped; its answer names `/diff` and
  `/undo`.
- **Severity:** low. Following the advice starts a run; the right controls are on the page.
- **security:** no
- **Fix:** let the Adapter word how to review and revert (the dashboard: the Changes button and
  Undo), or keep the message neutral and let each Adapter add its own line.

## Dashboard-11: the menu's count for a waiting re-plan does not say a command's files are left out, #106

**Fixed by nitheesh-me/autose#106.** The row's hint is now "1 file already changed, not counting
commands", like the card and the inbox. The repro is now an ordinary regression test. The record
below is as found.

Found in the dashboard while fixing #37 (#100), with Validate put back in craft. No Lean witness.

- **Claim:** none. DR-045.c11 asks the menu only for the count, which it gives. The plan card
  and the inbox add that files a command changed are not counted; the menu row does not.
- **Code:** `src/gui/static/palette.js:186-190`: the hint is `` `${changed} file… already changed` ``.
- **Repro** (`test_the_menu_says_a_command_s_files_are_not_counted`, node): with
  `files_changed: ["retry.py"]`, the hint is "1 file already changed".
- **Severity:** low. The card on screen says it; the row undercounts by itself.
- **security:** no
- **Fix:** add "not counting commands" to the hint, or point at the card.

## Dashboard-12: a reply stopped for repeating itself is called a tool call that could not be parsed, #115

**Fixed by nitheesh-me/autose#115.** Both lines go through one helper, `malformedLine` (app.js),
which words the line from the event's `reason` (#112) when it has one: "The model's reply was
stopped: it kept repeating itself; asked it again (n/3)". Without one (Ollama's parser error) it
still says the runtime could not parse the tool call. The session's note for the event now keeps
`reason` (`_NOTE_FIELDS` in `src/logic/common/trace.py`), so the line reads the same after a
reload. The repro is an ordinary test now and drives the real agent loop, trace and reload. The
record below is as found.

Seen in #110 and in the review of #112, then run on `verified-se`. No Lean witness: DR-039.c5
is out of scope (browser rendering).

- **Claim** DR-039.c5, "The dashboard shows each retry as an activity line, so a run that
  recovered still says it had to." With DR-084.c2, "A streamed reply that keeps repeating
  itself is stopped.", the retry is not always a parse failure.
- **Code** `src/gui/static/app.js:732-737` and `src/gui/static/steps.js:232-237` word every
  `tool_call_malformed` as "The model wrote a tool call the runtime could not parse; asked it
  to write it again (n/3)", and ignore the event's message, which names the cause.
- **Repro** (`test_a_reply_stopped_for_repeating_itself_is_not_called_a_parse_failure`, node):
  with the repetition stop's message, both lines say "could not parse".
- **Severity** low: the run recovered and says so; the reason given is wrong.
- **security:** no
- **Fix** word the line from the event's message (or a cause field), keeping "could not parse"
  for Ollama's parser errors.

## Dashboard-13: a Stop on one session leaves another session's Stop stuck on "Stopping…", #131

**Fixed by nitheesh-me/autose#131.** The page keeps the Stops it has sent as a `Set` of session
ids (`stopsRequested`) instead of one flag. `requestStop` adds the focused id it posts for and
returns early only for that id; a failed request takes back only that id. Both Stop controls,
and the command menu's, ask `stopPending(focusId())`: pressed here for this session, or stopping
by the server's account (the rail entry's `stopping`, or the snapshot's when focused). A `busy`
frame clears its own session's id whether or not it is focused, and `adoptState` drops the ids
of sessions no longer running. The repro is now an ordinary regression test, with five more in
node: A then B, B finishing while A still stops, focus switched back and forth, a failed
interrupt request, and each way a pending Stop ends (a `busy` frame alone, a snapshot alone);
`tests/test_gui.py` checks the command menu's Stop. Still no Lean theorem: DR-030.c19 is browser
state, out of scope for the model. The record below is as found.

Reported in the review of #125; it predates that PR. Run on `verified-se` in the dashboard
against a fake model server. No Lean witness: DR-030.c19 is out of scope (browser state).

- **Claim** DR-030.c19, "**Dashboard:** two Stop controls, both posting to `/api/interrupt` —
  one on the live card's head strip, … and one in the composer, standing *in the send button's
  place* while a turn runs". See also DR-030.c14: the pending state comes from the snapshot, so a
  tab does not offer a button already pressed.
- **Code** `src/gui/static/app.js:3121-3134`: `stopRequested` is one flag for the whole page,
  set by `requestStop()` for the focused session. `renderStatus` (1083) and `renderCardStop`
  (2137) show any focused running session as "Stopping…" while it is set, and `requestStop`
  returns early. It is cleared only by a `busy` frame for the *focused* session (327),
  `adoptState` when the new focus is idle (836), or a failed interrupt request.
- **Trigger** sessions A and B both run; Stop on A; focus B before A's turn has ended.
- **Repro** (`test_a_stop_on_one_session_leaves_another_s_stop_usable`, node): output
  `{'card': {'hidden': False, 'disabled': True, 'text': 'Stopping…'}, 'posted': [['/api/interrupt', {'session': 'A'}]]}`.
  In the real dashboard B's snapshot says `stopping: false`; both of B's Stop controls stay
  disabled after A ends, until B's own turn ends.
- **Severity** med: a running session cannot be stopped from that tab (reloading the page
  clears it).
- **security:** no. The interrupt carries the focused session's id; the flag only withholds a
  stop, it never sends one to another session.
- **Fix** key the pending stop by session id (a `Set` of ids, or `entry.stopping` on the open
  entry), and clear it from that session's `busy`/`turn` frames.

## Dashboard-14: Connect sends a key to the server before refusing it, #157 (fixed)

- Fixed by the PR for #156–#158: `connect` runs `validate_api_key` on a typed key before the
  probe and raises its message as a `BridgeError`, so nothing is sent and nothing is written.
  The repro is kept as a regression test.

Seen while checking key handling after #46; run on `verified-se` in the dashboard against a fake
model server. No Lean witness: `SessionBridge.connect` is not modelled.

- **Claim** DR-036.c2, "A key must be non-empty, at most 4,096 characters, and contain no
  whitespace or control character" (the DR goes on: "anything else is a paste error or an
  attempt to inject a header").
- **Code** `src/gui/bridge.py:751`: `connect` probes the typed address with the typed key
  (`probe_runtime(…, api_key=key)`), and only `self._credentials.save` (`:792`) runs
  `validate_api_key`. The key goes to the address the user typed, never to another one.
- **Trigger** Settings, OpenAI-compatible, Connect with an address and the key `sk-test 000`.
- **Repro** (`test_connect_refuses_a_key_before_sending_it`): the probe is called with the key;
  in the dashboard the server logs `Authorization: 'Bearer sk-test 000'`, then the page says "an
  API key cannot contain spaces or control characters".
- **Severity** low.
- **security:** no. The key reaches only the host the user named; `http.client` refuses CR/LF,
  so it cannot add a header.
- **Fix** call `validate_api_key` on a typed key before the probe, and raise its message as a
  `BridgeError`.

## Dashboard-15: a key from `AUTOSE_API_KEY` is labelled "from config", #158 (fixed)

- Fixed by the PR for #156–#158: `load_config` records `AutoSEConfig.key_from_environment`, and
  `SessionBridge.providers` passes `environment` as the configured key's source to
  `list_connections` for the provider it was applied to at load; `CredentialStore.view` takes
  `configured_source`. The OpenAI-compatible card's key field says "from environment" instead of
  "saved" for a key that is not stored. A saved key still shows `stored`, a legacy key `config`.
  The repro is kept as a regression test.

Seen while checking key handling after #46; run on `verified-se` in the dashboard. No Lean
witness: the key's source label is not modelled.

- **Claim** DR-036: "the source (`stored`, `environment`, `config`)", and the order of sources:
  "`AUTOSE_API_KEY` …; the credentials file; the provider's own conventional variable …; a
  legacy `inference.api_key`".
- **Code** `src/gui/bridge.py:1759` passes `configured.api_key` as `configured_keys`, whether it
  came from `AUTOSE_API_KEY` or `config.yaml`, and `CredentialStore.view` (`credentials.py:149`)
  labels any such key `config`. `environment` is used only for the provider's own variable
  (`OLLAMA_API_KEY`). The settings page shows "key ••••abcd · from config" on a provider card,
  and "Key ••••abcd saved" in the OpenAI-compatible card's key field.
- **Trigger** `AUTOSE_PROVIDER=vllm AUTOSE_API_KEY=… autose --web` with no config file.
- **Repro** (`test_a_key_from_autose_api_key_is_labelled_environment`): `key_source` is `config`.
- **Severity** low: a person looking for the key looks in the wrong file.
- **security:** no. Only the masked tail is shown, as DR-036.c3 allows.
- **Fix** record where the configured key came from in `load_config` and pass it through, so
  the view says `environment` for `AUTOSE_API_KEY`.

## Dashboard-16: after a reload, a background command's step loses its mark, #172 (fixed)

- Fixed by the PR for #172: `TraceRecorder` handles `process_started` and records its id as
  `background`, and its start time as `background_at`, on the newest `run_command` still
  running, the step the dashboard's `markBackgroundStep` marks. A process the person started
  from Terminals (`origin.by == "person"`) marks no step, here or in the live view.
  `RunTrace.from_dict` keeps `background` only as text (cut at 40) and `background_at` as a
  number. `savedToolStep` (`steps.js`) copies both, so a reloaded step reads "Started in the
  background: …"; it links to the terminal only while Terminals lists that id with that start
  time (`terminalListed`), since ids start again at `p1` with each AutoSE. The repro is kept as
  a regression test.

Seen while taking the screenshots for #168; run on `verified-se` in the dashboard. No Lean
witness: the Lean model lists the events the recorder handles (`AutoSE.Session.Steps.handledEvents`,
which now has `process_started`) but not what a tool step stores, and the Steps tab is not
modelled.

- **Claim** DR-062: "A step that went to the background says so and links to its terminal."
  DR-055: "A stored trace is shaped like a watched run, so the Steps, Usage and Checks tabs draw
  it with the same renderers and the same wording."
- **Code** A watched run marks the `run_command` step when `process_started` arrives
  (`markBackgroundStep`, `src/gui/static/terminals.js`). `TraceRecorder` has no handler for
  `process_started` (`src/logic/common/trace.py`, `_handlers`), and `_TOOL_KEYS` has no field
  for it, so the stored step does not say it went to the background. After a reload the Steps tab
  draws the step from the stored trace (`steps.js`): "Running sleep 1", no "open its terminal".
- **Trigger** a run whose model calls `run_command` with `background=true`; when it has finished,
  reload the page and open Steps.
- **Repro** (`test_a_stored_trace_says_which_step_went_to_the_background`): the stored step has no
  `background`.
- **Severity** low: the output is still in the step, and the command is in Terminals.
- **security:** no.
- **Fix** record `process_started`'s id on the running `run_command` step (a `background` key,
  kept by `_TOOL_KEYS` and read back as text), and let `steps.js` copy it into the step it shapes.

## Dashboard-17: after a reload late in a long stage, every station reads "next", #181 (fixed)

- Fixed by the PR for #180–#182: a full timeline keeps each `stage_started` as well as the head
  and `workflow_started` (`_PINNED_EVENTS`); only if every later entry is one of those does the
  oldest `stage_started` go. DR-033 is amended (DR-033.c10 and c11; c8, the #32 rule, is
  superseded).
  Lean proves DR-033.c9 (`stages_survive`: with at most 398 pinned events, every one is still in
  the timeline, in order), DR-033.c10 (`full_timeline_drops_oldest_unpinned`) and DR-033.c11
  (`all_pinned_drops_oldest_stage_started`); `test_record_full` and `test_record_all_pinned` check
  the new trim against the Python on full timelines; the witness is
  kept untagged as `running_stage_dropped_before`, over `recordBefore181`. The repro is kept as a
  regression test. The record below is as found.

Found while taking the screenshots for #174 (#32). Lean: `AutoSE.Dashboard.Live.running_stage_dropped` (now
`running_stage_dropped_before`).

- **Claim** DR-033.c9 (added): "A reload, a second tab, or switching to a session mid-run shows
  the stages". DR-033 accepts that "a very long turn's oldest activity lines (beyond 400 events)
  are not redrawn after a reload", not the stages.
- **Code** `_Live.record` (`src/gui/bridge.py`) keeps the first entry and `workflow_started` when
  the timeline is full, and drops the oldest of the rest. The page marks a station from its
  `stage_started` (and `stage_finished`) entries (`handleEvent`, `src/gui/static/app.js`). After
  about 400 events in one stage, no `stage_started` is left for it or for any earlier stage.
  The bridge knows the stage (`_Live.stage`, the rail's strip), but the card does not use it.
- **Trigger** a craft or forge run whose Execute records about 400 events (tool calls, usage),
  then a reload, a second tab, or focusing the session.
- **Repro** (`test_a_page_opened_late_in_a_long_stage_can_still_mark_it`): after
  `workflow_started`, Plan's start and finish, Execute's start and 400 tool calls, the timeline
  has no `stage_started`.
- **Severity** low: the run, the activity and the approval still show.
- **security:** no.
- **Fix** keep the newest `stage_started` (and the `stage_finished` entries before it) when the
  timeline is full, or let the page mark the running stage from the snapshot's strip.

## Dashboard-18: the rail shows the session's old tier while a turn sent with a chosen tier runs, #182 (fixed)

- Fixed by the PR for #180–#182: `handleFrame`'s `busy` case takes the turn's tier from
  `frame.current.tier` into the rail entry, and `handleEvent`'s `tier_changed` sets it and
  repaints the rail, so a tier the classifier raises mid-turn shows too; for the focused session
  both set `state.tier`, which the header's tier switch reads. The repro now runs the
  page's own `handleFrame` and `handleEvent`, and a second test covers the classified turn. The
  row's title still updates only with the next full state frame. The record below is as found.

Found while taking the screenshots for #174. No Lean witness: the rail is drawn in the browser.

- **Claim** none names the rail's tier. DR-031: "The rail is live while a turn runs".
- **Code** the server's rail entry (`SessionBridge._live_payload`, `src/gui/bridge.py`) carries
  `session.tier`, which `choose_tier` changes as the turn starts. The page gets that entry only
  in a full state frame, which the server sends when a turn ends. The `busy` frame that starts the
  turn carries `current.tier`, but `handleFrame` (`src/gui/static/app.js`) copies only `running` and
  `current` into the entry, and `tier_changed` only toasts. The rail row and the session bar's
  badge read `entry.tier`.
- **Trigger** in a session at spark, send a turn with Craft chosen. A classified turn shows the
  same once the classifier raises the tier.
- **Repro** (`test_the_rail_shows_the_tier_a_running_turn_was_sent_with`, node): after the
  `busy` and `tier_changed` frames, the page's entry says spark.
- **Severity** low: it corrects itself when the turn ends or the page reloads. The row's title
  is stale the same way ("New session").
- **security:** no.
- **Fix** take `tier` from `frame.current` (or from `tier_changed`) into the rail entry, or send
  the entry with the `busy` frame.

## Dashboard-19: with a saved key and `AUTOSE_API_KEY`, the card shows the key start-up does not use, #183 (fixed)

- **Fixed by** the PR for #183, as decided in discussion #185 (option 2): `CredentialStore.view`
  shows the configured provider's current key when it is `AUTOSE_API_KEY`'s or differs from the
  saved one, labelled `environment` (or `config`), and puts the saved key's masked tail in
  `KeyView.saved` (`saved_key` in the payload). The card says "A saved key ••••wxyz is not in use:
  AUTOSE_API_KEY overrides it." with Remove beside it; Remove does what it did. A key saved from
  the dashboard afterwards is the key in use and is shown as `stored`. In Lean,
  `AutoSE.Decisions.D185.today_meets_option2`; the old card is `before`. The repro is kept as a
  regression test.

Found while fixing #158 (the PR for #156–#158). No Lean witness: the key's source label is not
modelled.

- **Claim** DR-036.c5: "Where a provider's key comes from, in order: `AUTOSE_API_KEY` (for the
  configured provider, at start-up, as before); the credentials file; …", and DR-036's `KeyView`
  source (`stored`, `environment`, `config`).
- **Code** `load_config` gives the configured provider `AUTOSE_API_KEY`'s key when it is set
  (`_with_stored_key` returns early). `SessionBridge.providers` passes that key to
  `list_connections` as the configured key, but `CredentialStore.view` (`src/logic/credentials.py`)
  looks at the credentials file first, so the card shows the saved key's tail, labelled `stored`.
- **Trigger** `AUTOSE_PROVIDER=vllm AUTOSE_API_KEY=… autose --web`, with a key saved for vLLM.
- **Repro** (`test_the_card_shows_the_key_the_start_up_provider_uses`): start-up uses the
  variable's key (`…abcd`); the vLLM row says `••••wxyz`, `stored`. In the dashboard, the turn's
  request carries `…abcd`.
- **Severity** low: only masked tails are shown, and the key used is the one DR-036.c5 names.
  Someone checking which key is in use is told the wrong one.
- **security:** no.
- **Fix** show the key the configured provider uses: label it `environment` when
  `AUTOSE_API_KEY` supplied it, with the saved key still removable.

## Dashboard-20: the Steps tab shows a list argument as "[object Object]", #199 (fixed)

- Fixed by the PR for #197–#200: `toolStepMarkup` writes a value that is not a string with
  `JSON.stringify`, as the approval card does, so `edits` reads
  `[{"old_str":"x = 1","new_str":"x = 2"}]`. The repro is a regression test now. The record below
  is as found.

Found while taking the screenshots for #190. No Lean witness: the inspector is drawn in the
browser.

- **Claim** DR-037: "A row expands to show the call's arguments and the result preview."
- **Code** `toolStepMarkup` (`src/gui/static/inspector.js`) writes each argument as
  `escapeHtml(String(value))`, so a list or an object reads "[object Object]". `edit_file`'s
  `edits` is always a list of objects. The approval card (`app.js`) already writes such a value
  with `JSON.stringify`.
- **Trigger** any `edit_file` step, opened in the Steps tab.
- **Repro** (`test_the_steps_tab_shows_a_list_argument`, in node): the open step shows
  `edits [object Object]`.
- **Severity** low: the change itself is in the diff; the step just cannot show what it was
  asked to replace. **Security** no.
- **Fix** write a non-string value as JSON, as the approval card does.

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
