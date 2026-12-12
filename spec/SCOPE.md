# Scope of the out-of-scope claims

139 claims (Decision Record claims and one docstring contract) were marked `scope = "out-of-scope"` at 16f22c8. This file sorts them by what the Lean model would need to state and prove them (Lean 4.34, Batteries and Plausible, no Mathlib), and says which stay out and why. `scripts/trace.py` does not read it; the claim files stay the register.

## Summary

- **27 come in with no new theory.** 22 are mirrors in existing modules. The other 5 (DR-086, the sandbox) waited for `fix/29vr-no-sandbox`, which has landed.
- **55 need a new theory:**
  - static code facts (imports, call sites, static assets): 10 (S-M (1-2 days))
  - filesystem with permissions and atomic replace: 3 (M (2-4 days))
  - processes, signals and time: 5 (M-L (1 week))
  - concurrent network probes: 1 (M (3 days) for one claim)
  - terminal rendering: 8 (M-L (1 week))
  - dashboard page state and rendering: 28 (L (2 weeks))
- **57 stay out:** 35 superseded or contradicted by a later DR; 10 about people, process or the history of a change; 4 no code in this tree (Pro edition); 5 measured on a particular machine or run; 3 third-party behaviour that cannot be checked here.

27 of them are now in the model (`scope = "model"`): 25 proved and 2 refuted (#207, #208); their rows say so.

## Groups

| Group | Claims | Theory needed | Tie to the Python | Effort | Outcome |
|---|---|---|---|---|---|
| No new theory: mirror the code in an existing module (22) | DR-004.c14, DR-004.c16, DR-009.c8, DR-014.c5, DR-025.c7, DR-030.c24, DR-030.c26, DR-039.c10, DR-039.c12, DR-045.c15, DR-045.c16, DR-045.c17, DR-045.c19, DR-045.c20, DR-045.c21, DR-045.c22, DR-059.c8, DR-064.c3, DR-073.c7, DR-079.c9, DR-079.c11, CODE.failure-message-for-user | none, or a few lines added to an existing module | differential test (`autose-model` case + Hypothesis `@mirrors`) | S each (hours) | in |
| No new theory, once the sandbox landed (DR-086) (5) | DR-086.c6, DR-086.c7, DR-086.c8, DR-086.c9, DR-086.c10 | small extensions of `Tools/Sandbox`, `Tools/Env` (the `sites` table) and `Providers/Config` | differential test; for c6 the AST scan that already checks `Tools/Env.sites` | S each | in |
| Static code facts (imports, call sites, static assets) (10) | DR-002.c1, DR-002.c2, DR-002.c3, DR-006.c3, DR-029.c1, DR-029.c6, DR-032.c5, DR-041.c3, DR-043.c5, DR-047.c19 | new: a finite relation of facts about `src/` (module imports, calls, literals in static files) as Lean data, with the rule as a decidable property | an `ast`/text extractor writes the facts; a differential test checks the Lean table equals what the extractor finds, as `env_sites` does now | S-M (1-2 days) | in |
| Filesystem with permissions and atomic replace (3) | DR-011.c4, DR-036.c1, DR-047.c18 | new: an abstract filesystem (path to inode with mode and contents, a directory entry per name) and the operations `mkstemp`, `write`, `fsync`, `chmod`, `replace`; invariants checked at every crash point | trace replay: a test patches `os` to record the operation sequence a real write makes; Lean replays the trace and checks the invariant | M (2-4 days) | in |
| Processes, signals and time (5) | DR-025.c8, DR-030.c23, DR-062.c2, DR-062.c14, DR-062.c16 | new: a labelled transition system of process groups, signals (TERM, KILL, HUP), exit hooks and a monotonic clock; the runner gains a timed trace of its pauses | trace replay with a fake clock and fake `os.killpg`/`signal`: the recorded events must be a run of the LTS | M-L (1 week) | in |
| Concurrent network probes (1) | DR-015.c2 | new: an interleaving model of parallel probes, each an oracle of (latency, answer), with a timeout | property test against fake local endpoints with set delays | M (3 days) for one claim | in |
| Terminal rendering (8) | DR-016.c8, DR-039.c6, DR-039.c7, DR-039.c8, DR-039.c9, DR-039.c11, DR-039.c13, CODE.tui-line-above | new: an abstract screen (a list of finished lines plus one live line) driven by the event stream; `ActivityIndicator` and `outcome_panel` mirrored over it | differential test: the same event list rendered by rich's `Console(record=True)` and by the Lean model, compared line by line as text | M-L (1 week) | in |
| Dashboard page state and rendering (28) | DR-030.c14, DR-030.c19, DR-033.c6, DR-034.c10, DR-038.c5, DR-039.c5, DR-040.c4, DR-040.c6, DR-041.c1, DR-041.c2, DR-042.c8, DR-043.c1, DR-043.c2, DR-043.c3, DR-043.c4, DR-044.c2, DR-045.c11, DR-045.c13, DR-045.c18, DR-051.c5, DR-053.c3, DR-060.c1, DR-060.c2, DR-060.c3, DR-060.c4, DR-060.c5, DR-060.c6, DR-063.c9 | new: a page model (page state, events, view as a list of elements) with the decision functions of `app.js`, `palette.js`, `notify.js` and `diff.js` mirrored; the browser's own permission, focus and storage as oracles | differential test through node, as `tests/model/test_findings_dashboard.py` already runs page code; some page functions would first be split out so node can call them | L (2 weeks) | in |
| Stays out: superseded or contradicted by a later DR (35) | DR-003.c5, DR-006.c2, DR-013.c1, DR-015.c5, DR-030.c18, DR-032.c2, DR-032.c4, DR-033.c8, DR-035.c17, DR-037.c6, DR-040.c5, DR-044.c3, DR-044.c5, DR-044.c7, DR-048.c2, DR-048.c3, DR-048.c4, DR-048.c5, DR-050.c1, DR-050.c2, DR-050.c3, DR-050.c4, DR-050.c6, DR-050.c7, DR-050.c8, DR-052.c1, DR-052.c2, DR-052.c3, DR-052.c4, DR-052.c5, DR-052.c6, DR-054.c1, DR-057.c5, DR-062.c10, DR-062.c11 | - | - | - | stays out |
| Stays out: about people, process or the history of a change (10) | DR-001.c1, DR-006.c1, DR-013.c2, DR-065.c1, DR-065.c2, DR-065.c3, DR-065.c4, DR-078.c7, DR-079.c6, DR-084.c9 | - | - | - | stays out |
| Stays out: no code in this tree (Pro edition) (4) | DR-004.c6, DR-004.c7, DR-032.c1, DR-054.c4 | - | - | - | stays out |
| Stays out: measured on a particular machine or run (5) | DR-067.c5, DR-084.c11, DR-084.c12, DR-085.c31, DR-085.c32 | - | - | - | stays out |
| Stays out: third-party behaviour that cannot be checked here (3) | DR-023.c5, DR-037.c5, DR-062.c17 | - | - | - | stays out |

### Why the stays-out groups stay out

- **Superseded or contradicted.** A later DR or amendment replaced the rule, so the code no longer follows it. The live rule is its own claim, and most of those are already proved; DR-030.c18's old behaviour is kept as untagged `..._before` theorems.
- **People, process, history.** A rule for authors (how to write a DR), an intention (never bundle a model), a disclaimer, which files a change touched, or the website's installers, which are not in this repository.
- **Pro edition.** The code is not in this tree, so there is nothing to mirror.
- **Measurements.** Timings and pass rates from one machine, model and run. They are evidence for a decision, not properties of the code; a different machine gives different numbers.
- **Third-party behaviour.** urllib's redirect limits, the browser's layout engine, Windows job objects. Each claim is about what that program does with AutoSE's input, so a model of it would only restate its documentation.

## Claims

| Claim | Group | Reason it was out of scope | Proposed outcome |
|---|---|---|---|
| DR-001.c1 | people and process | Documentation process rule; not a property of the program's behaviour. | stays out |
| DR-002.c1 | static facts | Module-boundary rule checked by static import analysis, not by a behavioural model. | in, with the static facts theory |
| DR-002.c2 | static facts | Import-graph constraint; checked by static analysis of src/, not by a state-machine model. | in, with the static facts theory |
| DR-002.c3 | static facts | Import-graph constraint; checked by static analysis of src/, not by a state-machine model. | in, with the static facts theory |
| DR-003.c5 | superseded | Stage list superseded by DR-083: craft and forge no longer run Validate. | stays out |
| DR-004.c6 | Pro edition | RepositoryKnowledgeBase is Pro-edition only (DR-032) and has no implementation in this source tree. | stays out |
| DR-004.c7 | Pro edition | Knowledge-store promotion is Pro-edition only (DR-032); not present in this source tree. | stays out |
| DR-004.c14 | no new theory | What is shown is the turn's answer, which the session-memory model does not hold; tests/test_session.py::test_the_session_shows_the_whole_answer_and_stores_a_cut_copy checks it. | **in, proved** (`scope = "model"`): Session._record: the turn keeps the whole answer, memory a cut copy; extend the session-memory mirror. |
| DR-004.c16 | no new theory | The omission notice is not in the context model (AutoSE.Context); tests/test_context_budget.py::test_a_round_too_big_to_keep_leaves_room_for_history, ::test_history_fills_newest_first_and_stops_at_the_first_that_does_not_fit and ::test_without_session_history_the_notice_is_unchanged check it. | **in, proved** (`scope = "model"`): ContextBudget._fit's notice: add the notice choice to `Context.lean`'s `fit`. |
| DR-006.c1 | people and process | Product/packaging positioning, not deterministic logic. | stays out: A product intention (never bundle a model), not behaviour. |
| DR-006.c2 | superseded | Wire-protocol choice against external runtimes; needs a real provider to check. | stays out: Contradicted: `ollama_chat.py` speaks Ollama's native `/api/chat` (DR-035). |
| DR-006.c3 | static facts | Structural code-placement rule over external provider formats; not a state-machine property. | in, with the static facts theory |
| DR-009.c8 | no new theory | Event payload and message text (BaseAgent._cancelled, StagedWorkflow._out_of_time), and their wording in the terminal and dashboard; tested in tests/test_staged_workflow.py, tests/test_tui.py and tests/test_trace.py. | **in, proved** (`scope = "model"`): `_out_of_time` and `TIME_BUDGET_REASON`: a message built from abstract parts. |
| DR-011.c4 | filesystem | OS file-permission behaviour; depends on the host filesystem. | in, with the filesystem theory |
| DR-013.c1 | superseded | Product edition/packaging decision; superseded by DR-032. | stays out |
| DR-013.c2 | people and process | Documentation/process rule about edition changes. | stays out |
| DR-014.c5 | no new theory | Depends on an external backend rejecting streaming; needs a real endpoint. | **in, proved** (`scope = "model"`): `Providers/Network.stream` already has the fallback; state it for a refused stream. |
| DR-015.c2 | concurrency | Network probing of real local runtimes; needs live endpoints. | in, with the concurrency theory |
| DR-015.c5 | superseded | Wire-protocol choice towards external runtimes; contradicted by DR-035's native Ollama chat model. | stays out |
| DR-016.c8 | terminal | Terminal rendering: how the activity indicator labels a stage's draft text. Tested in Python (tests/model/test_findings_agentloop.py). | in, with the terminal theory |
| DR-023.c5 | third party | Behaviour of the external urllib runtime. | stays out: urllib's redirect handling is Python's, not AutoSE's. |
| DR-025.c7 | no new theory | Relies on the external git binary honouring environment variables. | **in, proved** (`scope = "model"`): AutoSE's half (`run_git` sets the three values) is `Tools/Env.gitEnv`; git honouring them is assumed. |
| DR-025.c8 | processes and time | Wall-clock subprocess timeout against an external process. | in, with the processes and time theory: The 30 s constant is trivial; that a hung git cannot hang the stage needs time. |
| DR-029.c1 | static facts | Packaging/import-structure property, checked by static analysis and the test suite. | in, with the static facts theory |
| DR-029.c6 | static facts | Static front-end asset content; UI appearance, not decision logic. | in, with the static facts theory: No external URL in `gui/static`: a static-asset fact. |
| DR-030.c14 | dashboard | Browser UI state rendering. | in, with the dashboard theory |
| DR-030.c18 | superseded | Superseded by the 2026-12-11 amendment (#130): an empty turn or a malformed ledger five times in a row for the same reason now fails the stage (DR-030.c20), and what still loops is a model whose failures keep changing reason (DR-030.c22). The old behaviour is kept as the untagged AutoSE.Pipeline.Runner.malformed_ledger_loops_until_stopped_before and empty_turns_loop_until_stopped_before. | stays out |
| DR-030.c19 | dashboard | Browser-side state in gui/static/app.js (`stopsRequested`, `stopPending`, `requestStop`, `renderCardStop`); tested in node by tests/model/test_findings_dashboard.py (Dashboard-13, fixed by #131). | in, with the dashboard theory |
| DR-030.c23 | processes and time | Timing: the runner model (runStageFrom) has no clock. The schedule is _retry_pause, mirrored by the untagged AutoSE.Pipeline.Runner.retryPause and pause_after_first_retry with a differential test; that both retry paths take it is tested in tests/test_limits.py (test_a_stage_refused_the_same_way_five_times_in_a_row_fails, test_an_empty_turn_every_time_stops_after_five_and_is_paced, test_the_first_format_retry_is_not_delayed, test_a_configured_retry_cap_applies_exactly_and_alone, test_an_attempt_cut_off_by_a_configured_round_cap_is_not_counted). | in, with the processes and time theory: `_retry_pause` is mirrored; that both retry paths take it needs the runner to emit its pauses. |
| DR-030.c24 | no new theory | The wait is _wait, short sleeps that read the cancel token, which the model does not have; tests/test_limits.py::test_the_real_pause_is_cut_short_by_a_stop presses Stop 0.2 s into a minute's pause and checks the run ends at once, and test_the_wait_ends_soon_after_a_stop_from_another_thread checks _wait itself. In the model, a stop during the wait is the next attempt's stopBefore. | **in, proved** (`scope = "model"`): Mirror `_wait` with the clock and cancel flag as oracles. |
| DR-030.c26 | no new theory | Message text; tests/test_limits.py::test_a_stage_refused_the_same_way_five_times_in_a_row_fails checks it quotes the parser's complaint, and test_an_empty_turn_every_time_stops_after_five_and_is_paced that it names the stop reason of an incomplete attempt. | **in, proved** (`scope = "model"`): The stage-failure message in `_run_stage` names the parser's complaint or the stop reason. |
| DR-032.c1 | Pro edition | Product edition split; the knowledge layer is absent from this source tree. | stays out |
| DR-032.c2 | superseded | Superseded by DR-054: forge ships in the free edition, so forge is a tier in this tree. | stays out |
| DR-032.c4 | superseded | Superseded by DR-054: forge ships in the free edition, and tuning.forge and prompts.design are honoured (DR-054.c5, proved). | stays out |
| DR-032.c5 | static facts | Build/edition packaging property, not runtime behaviour. | in, with the static facts theory |
| DR-033.c6 | dashboard | Browser-side rendering in gui/static/app.js. | in, with the dashboard theory |
| DR-033.c8 | superseded | Superseded by the #181 amendment (DR-033.c10): a full timeline keeps each `stage_started` too, so the entry it drops is the oldest that is neither the first, nor `workflow_started`, nor a `stage_started`. | stays out |
| DR-034.c10 | dashboard | Dashboard UI presentation. | in, with the dashboard theory |
| DR-035.c17 | superseded | Refined by the #197/#198 amendment (DR-035.c19): with the floor off, the suggested window is offered too, so a model whose maximum is below 8,192 has that maximum offered below the default minimum. The rest of c17 still holds and is proved with c19 (`Facts.floor_off_panel`). | stays out |
| DR-036.c1 | filesystem | OS file-permission and fsync behaviour of the host filesystem. | in, with the filesystem theory |
| DR-037.c5 | third party | Responsive layout of the dashboard page. | stays out: CSS media-query layout is the browser's layout engine. |
| DR-037.c6 | superseded | Superseded by DR-055: a run's steps are kept with its turn (TurnRecord.trace) and read back by GET /api/steps. | stays out |
| DR-038.c5 | dashboard | Dashboard Requirements-tab rendering in gui/static. | in, with the dashboard theory |
| DR-039.c5 | dashboard | Dashboard activity rendering. | in, with the dashboard theory |
| DR-039.c6 | terminal | Terminal rendering (src/tui/activity.py); tested in tests/test_tui.py and tests/model/test_findings_agentloop.py. | in, with the terminal theory |
| DR-039.c7 | terminal | Terminal rendering (src/tui/activity.py); tested in tests/test_tui.py. | in, with the terminal theory |
| DR-039.c8 | terminal | Terminal rendering (src/tui/activity.py); tested in tests/test_tui.py. | in, with the terminal theory |
| DR-039.c9 | terminal | Terminal rendering (src/tui/activity.py) of the event's reason field; tested in tests/test_tui.py, tests/test_base_agent.py and tests/test_inference.py. | in, with the terminal theory |
| DR-039.c10 | no new theory | Terminal rendering (src/tui/activity.py); tested in tests/test_tui.py. | **in, refuted** (#208): `tui.activity._clip_at_word` is a pure text function; cell widths as an oracle. |
| DR-039.c11 | terminal | Terminal rendering (src/tui/render.py outcome_panel, src/tui/app.py); tested in tests/test_tui.py. | in, with the terminal theory |
| DR-039.c12 | no new theory | Event payload set from MalformedToolCallError.reason; tested in tests/test_base_agent.py and tests/test_inference.py. | **in, proved** (`scope = "model"`): `BaseAgent._iterate` emits `reason=exc.reason`. |
| DR-039.c13 | terminal | Terminal rendering (src/tui/app.py _render_answer); tested in tests/test_tui.py. | in, with the terminal theory |
| DR-040.c4 | dashboard | Dashboard Changes-tab rendering. | in, with the dashboard theory |
| DR-040.c5 | superseded | Superseded by DR-061: POST /api/undo can put back one file of an older run (Session.undo_file). | stays out |
| DR-040.c6 | dashboard | Dashboard Changes-tab rendering; the state's `undo_turn` is the run `_turn_to_undo` picks (DR-024.c15), and tests/test_gui.py checks the page offers Undo only there. | in, with the dashboard theory |
| DR-041.c1 | dashboard | Inspector rendering in browser JavaScript, not deterministic logic in src/logic. | in, with the dashboard theory |
| DR-041.c2 | dashboard | The meter is computed in app.js; a UI display rule. | in, with the dashboard theory |
| DR-041.c3 | static facts | Page styling and CSP compatibility of browser scripts. | in, with the static facts theory: No inline style written by page scripts: a static-asset fact. |
| DR-042.c8 | dashboard | Dashboard tab rendering in browser code. | in, with the dashboard theory |
| DR-043.c1 | dashboard | Browser Notification API behaviour in page script. | in, with the dashboard theory: The page's half (nothing before the person turns it on); the grant is an oracle. |
| DR-043.c2 | dashboard | Which events raise notifications is decided in notify.js/app.js. | in, with the dashboard theory |
| DR-043.c3 | dashboard | Depends on browser visibility and focus state. | in, with the dashboard theory |
| DR-043.c4 | dashboard | Tab title rendering in page script. | in, with the dashboard theory |
| DR-043.c5 | static facts | Absence of server endpoints and network egress is not a state-machine property of src/logic. | in, with the static facts theory: No route or outbound URL added: a fact about `gui/`. |
| DR-044.c2 | dashboard | Browser rendering behaviour. | in, with the dashboard theory |
| DR-044.c3 | superseded | Superseded by DR-048: a session yes now covers calls like the one answered (same command words, host), not the whole tool; see DR-048.c2-c8. | stays out |
| DR-044.c5 | superseded | Superseded by DR-057: allowances are saved with the session and can be workspace-wide; the per-session dict, revoke and scope are DR-048.c10 and DR-057.c8. | stays out |
| DR-044.c7 | superseded | Superseded by DR-057: a session's rules are saved with it (sealed) and restored on resume; see DR-057.c1, DR-057.c2. | stays out |
| DR-045.c11 | dashboard | Browser-side rendering in gui/static/app.js (`planNode`, `planWaitNote`) and palette.js; tested in tests/test_gui.py. | in, with the dashboard theory |
| DR-045.c13 | dashboard | Browser-side rendering in gui/static/app.js (`planNode`, `planWaitNote`) and palette.js; tested in tests/test_gui.py. | in, with the dashboard theory |
| DR-045.c15 | no new theory | Message text: DR-030's `_cancellation_message`, which the model does not render; tested in tests/test_staged_workflow.py. | **in, refuted** (#207): `_cancellation_message` and `_what_was_kept` as abstract parts. |
| DR-045.c16 | no new theory | Message text and Adapter wiring: `_cancellation_message` appends `WorkflowRequest.review_words()`, the request's `review_changes` (fixed words, or a function of the run's recorded changes), which the bridge sets to the dashboard's controls; tested in tests/test_session.py, tests/test_staged_workflow.py, tests/test_gui.py and tests/model/test_findings_dashboard.py. | **in, proved** (`scope = "model"`): `WorkflowRequest.review_words`. |
| DR-045.c17 | no new theory | Message text: the default `TERMINAL_REVIEW_CHANGES`, which the terminal and the JSON adapter keep; tested in tests/test_session.py and tests/test_staged_workflow.py. | **in, proved** (`scope = "model"`): `TERMINAL_REVIEW_CHANGES`. |
| DR-045.c18 | dashboard | Browser labels and message text: the bridge's `dashboard_review_changes` against gui/static (index.html, app.js, diff.js); tested in tests/test_gui.py and tests/model/test_findings_dashboard.py. | in, with the dashboard theory |
| DR-045.c19 | no new theory | Browser layout: `.sb-label` is hidden at max-width 760px in gui/static/app.css, and no wording of the bridge's `dashboard_review_changes` names the button; tested in tests/test_gui.py. | **in, proved** (`scope = "model"`): The claim is about the message's words, which the bridge decides: `dashboard_review_changes` never names the Changes button. |
| DR-045.c20 | no new theory | Message text. The JSON half is the default `TERMINAL_REVIEW_CHANGES`, tested in tests/test_session.py and tests/test_staged_workflow.py. The stored-run half rests on the answer being stored as text with the turn (DR-026); no test reopens a terminal run on the dashboard. | **in, proved** (`scope = "model"`): `Session/Store.reopenedAnswer`, the answer through `snapshot`, `to_dict`, `from_dict` (`answerOf`), `restore` and `turn_payload`; `stop_keeps_its_adapter_words` in `Pipeline/Messages`. |
| DR-045.c21 | no new theory | Message text against browser code: `dashboard_review_changes` names the button exactly when one of the stopped run's changes has `never_restorable` None; the stopped run is the newest, so `Session._turn_to_undo` then picks it, and diff.js shows the button only on `undo_turn`; tested one case each in tests/test_gui.py, end to end there and in tests/model/test_findings_dashboard.py against the bridge's `undo_turn`. | **in, proved** (`scope = "model"`): `dashboard_review_changes` against `never_restorable`. |
| DR-045.c22 | no new theory | Message text: `dashboard_review_changes` gives each change's `never_restorable` reason; tested in tests/test_gui.py. | **in, proved** (`scope = "model"`): `dashboard_review_changes` when no change is restorable. |
| DR-047.c18 | filesystem | File-permission and service packaging behaviour of the host OS. | in, with the filesystem theory |
| DR-047.c19 | static facts | Service installation and packaging, outside the logic model. | in, with the static facts theory: No `systemctl` call in `gui.service`: a call-site fact. |
| DR-048.c2 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-048.c3 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-048.c4 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-048.c5 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-050.c1 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-050.c2 | superseded | Superseded in part by DR-052 (`;` and `&&` now split a chain judged part by part, DR-052.c1-c2); the rest is DR-050.c7 and DR-050.c8. | stays out |
| DR-050.c3 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-050.c4 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-050.c6 | superseded | Superseded by DR-057: a session's rules are saved with it (sealed) and restored on resume; see DR-057.c1, DR-057.c2. | stays out |
| DR-050.c7 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-050.c8 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-051.c5 | dashboard | Polling and highlighting happen in files.js in the browser. | in, with the dashboard theory |
| DR-052.c1 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-052.c2 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-052.c3 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-052.c4 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-052.c5 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-052.c6 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-053.c3 | dashboard | Confirmation dialog and banner are browser UI. | in, with the dashboard theory |
| DR-054.c1 | superseded | Stage list superseded by DR-083: craft and forge no longer run Validate. | stays out |
| DR-054.c4 | Pro edition | Product edition packaging decision. | stays out |
| DR-057.c5 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-059.c8 | no new theory | Behaviour of the external Ollama runtime and its HTTP API. | **in, proved** (`scope = "model"`): `OllamaCatalog.loaded_window` with the HTTP fetch as an oracle that records requests. |
| DR-060.c1 | dashboard | Browser-side command palette (palette.js); no logic or bridge decision. | in, with the dashboard theory |
| DR-060.c2 | dashboard | Offer rule implemented in palette.js in the browser. | in, with the dashboard theory |
| DR-060.c3 | dashboard | Offer rule implemented in palette.js in the browser. | in, with the dashboard theory |
| DR-060.c4 | dashboard | Keyboard default-selection rule in palette.js. | in, with the dashboard theory |
| DR-060.c5 | dashboard | Browser localStorage behaviour. | in, with the dashboard theory |
| DR-060.c6 | dashboard | Browser-side rendering in gui/static/palette.js (`paletteThisRun`); tested in node by tests/model/test_findings_dashboard.py. | in, with the dashboard theory |
| DR-062.c2 | processes and time | OS signal and process-group behaviour of the host runtime. | in, with the processes and time theory |
| DR-062.c10 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-062.c11 | superseded | Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies. | stays out |
| DR-062.c14 | processes and time | Signal handling and interpreter exit hooks belong to the host runtime. | in, with the processes and time theory |
| DR-062.c16 | processes and time | Depends on host operating-system capabilities. | in, with the processes and time theory: A refusal decided by the host's capabilities, given as an oracle. |
| DR-062.c17 | third party | Windows job-object semantics of the host OS. | stays out: Windows job-object semantics; AutoSE only passes the flag. |
| DR-063.c9 | dashboard | Browser chip behaviour in app.js. | in, with the dashboard theory |
| DR-064.c3 | no new theory | Buffering behaviour of an external Python runtime. | **in, proved** (`scope = "model"`): AutoSE's half (`PYTHONUNBUFFERED=1` is set) is `Tools/Env.unbufferedEnv`; Python's buffering is assumed. |
| DR-065.c1 | people and process | Install counting in shell installers on the website; not AutoSE code. | stays out: The installers live on the website, outside this repository. |
| DR-065.c2 | people and process | Install counting via GitHub release downloads; needs real network. | stays out: Installer behaviour on the website, outside this repository. |
| DR-065.c3 | people and process | Installer script behaviour, outside src/. | stays out: Installer behaviour on the website, outside this repository. |
| DR-065.c4 | people and process | Maintainer tooling and data handling, not product behaviour. | stays out: What maintainers do with the numbers. |
| DR-067.c5 | measured | Performance measurement on an external runtime. | stays out |
| DR-073.c7 | no new theory | Windows-only housekeeping call into an external OS tool. | **in, proved** (`scope = "model"`): The `Tools/Env.sites` table already lists `taskkill` as the one inheriting site. |
| DR-078.c7 | people and process | A statement about which files a change touched, not about behaviour. | stays out |
| DR-079.c6 | people and process | A statement about which files a change touched, not about behaviour. | stays out |
| DR-079.c9 | no new theory | Ollama's NDJSON stream is not in the model; tests/test_ollama_chat_errors.py checks each case against the shared handling the model proves for the OpenAI-compatible stream (DR-078, DR-082). | **in, proved** (`scope = "model"`): Mirror Ollama's `stream` handlers (`Providers/OllamaStream`), reusing `Providers/Network`'s types. |
| DR-079.c11 | no new theory | The fallback is in Ollama's NDJSON stream, which is not in the model (as for DR-079.c9); tests/test_rate_limits.py::test_ollama_s_in_stream_rate_limit_is_retried_like_a_429 checks it. The classification is DR-079.c12. | **in, proved** (`scope = "model"`): The `_RateLimitedInStream` path of Ollama's `stream` falls back to the retried request. |
| DR-084.c9 | people and process | A disclaimer about what the check is, not a property of the code. | stays out: A disclaimer about what the check is. |
| DR-084.c11 | measured | A measurement on the Pro edition's runs, not a property of the code. | stays out |
| DR-084.c12 | measured | A measurement on the Pro edition's runs, not a property of the code. | stays out |
| DR-085.c31 | measured | Measured results of an evaluation run; not a property of the code. | stays out |
| DR-085.c32 | measured | History of a measurement; not a property of the code. | stays out |
| DR-086.c6 | no new theory | Which call sites wrap their process is wiring, not a function the model mirrors; tests/test_sandbox.py runs each of them (foreground, background, watcher, git) through the real sandbox. | **in, proved** (`scope = "model"`): `Tools/SandboxRun.boxSites`, `starts` and `backgroundCalls`, read from the source by an AST scan: each child the agent's commands start runs what `sandbox.shell`/`wrap` returned, or the argv `start_in_background` built with it. |
| DR-086.c7 | no new theory | Config loading reads files; tests/test_sandbox.py checks a workspace's sandbox section is ignored. | **in, proved** (`scope = "model"`): `Tools/SandboxRun.chooseSandbox`, `load_config`'s choice of section, over `Providers/Config`'s documents; differential test through the real `load_config`. |
| DR-086.c8 | no new theory | Depends on the machine (whether bubblewrap runs); tests/test_sandbox.py checks the fallback with bubblewrap made unavailable. | **in, proved** (`scope = "model"`): `status`, `wrap` and `notice` with the probe as an oracle; `run_command` starts the command unwrapped. |
| DR-086.c9 | no new theory | Depends on the machine; tests/test_sandbox.py checks the refusal with bubblewrap made unavailable. | **in, proved** (`scope = "model"`): `refusal` with the probe as an oracle; each entry point (`run_command`, `run_watch_command`, `run_git`) returns it before anything leads to a start, read from the source by an AST scan. |
| DR-086.c10 | no new theory | The approval gate is modelled under DR-012; the sandbox only wraps the process run_command starts after it. | **in, proved** (`scope = "model"`): `run_command`'s order, the shell check then `refusal` then `shell`, with DR-012.c3's gate before the handler. |
| CODE.failure-message-for-user | no new theory | Terminal rendering of a failed turn's answer (src/tui/render.py outcome_panel); tested in tests/model/test_findings_agentloop.py. | **in, proved** (`scope = "model"`): `logic.session.failure_message` over an abstract exception. |
| CODE.tui-line-above | terminal | Terminal rendering: where the activity indicator's lines land on screen. Tested in Python (tests/model/test_findings_agentloop.py). | in, with the terminal theory |
