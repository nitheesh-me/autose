# Plan: the Python and Lean correspondence at 100%, both directions

This is the order in which the remaining gaps of the strict gate close. The gate is
`python scripts/trace.py --correspondence --strict` (in `scripts/correspondence.py`). It is
not part of `trace.py --check` yet. It joins `--check` once the last batch lands. The figures
below come from running the gate at commit `e158908f968c`. The full gap list is in
[correspondence.json](correspondence.json) under `strict`, and the totals are in
[CORRESPONDENCE.md](CORRESPONDENCE.md). The batch lists are generated from that file, so
each one is exactly what the gate reports for its modules. The "branch arcs taken" and
"raise/except arms taken" columns count every in-scope function, mirrored or not. They come
from a coverage run of the differential tests on the same source.

## The contract

- **Python → Lean (completeness).** Every function and method in `src/` falls into exactly
  one of two groups:
  - Out of scope: listed in [scope/functions.toml](scope/functions.toml), as a whole function
    or a whole module, with a kind (`io-glue`, `ui-layout`, `third-party-adapter`) and a
    reason.
  - Mirrored: an `@[py_mirror]` and an `@mirrors` differential test, where the differential
    tests take every line, every branch arc, every `raise` and every `except` arm of the
    function. `# pragma: no cover` no longer hides anything.
- **State.** Every attribute of a mirrored class maps to a Lean field, or is declared
  abstracted with a reason (`py_state C: attr=-(reason)`).
- **Lean → Python (soundness).** Every `@[py_mirror]` names an existing Python name that is
  in scope. A mirror of a constant or a class has a differential test. Every `@mirrors`
  marker names a mirrored function. Every field of a Lean structure that models a Python
  class maps to an attribute, or is declared `py_model_only` with a reason.
- **Dead code.** A branch that no input can reach is deleted, never excluded. The gate lists
  candidates but does not fail on them, and nothing is deleted automatically.

## Where it stands

| Direction | Gaps | Of which |
|---|---|---|
| Python → Lean | 1230 | paths 107, unmirrored 931, untested 192 |
| State | 347 | unmapped-field 347 |
| Lean → Python | 99 | lean-only-field 84, orphan-test-marker 1, untested-mirror 14 |

Functions: 1524 in `src/`: 223 already complete (mirrored, tested, every path taken), 107 mirrored and tested with paths not yet taken, 192 mirrored with no differential test, 931 with no mirror, 71 out of scope.

Out of scope: 71 functions, all listed by name, and no whole modules. The kinds are
io-glue 46, third-party-adapter 3, ui-layout 22. Only one module was considered for whole-module listing: `tui.keys`. It was
not listed, because `strip_escapes` decides what a key press means.

The terminal adapter (`tui.render`, `tui.activity`, `tui.cli`) has no mirror today. Its split:

- **`tui.render`.** 25 of 45 functions come in, because they decide text:
  - `format_tokens`, `_abbreviate`, `_context`, `_short_path`, `_truncate`, `_tail_lines`
    and `_ago` (the clock is an oracle input);
  - `_diff_title`, `_argument_details` (which arguments an approval shows, DR-012),
    `_proposed_edit` and `_append_block` (the edit preview and its cut-off, DR-024);
  - `undo_note` (#102), `outcome_panel` (which body a stopped run shows: #110, #150),
    `changes_summary` (counts, "unrecorded", the undo hint) and `revert_report`;
  - `verdict_panel` (passed, overridden or sent back, DR-005), `classification_line` (the
    ratchet note, DR-003), `loopback_notice` (`describe_limit`, DR-030),
    `follow_ups_line` (DR-063), `session_table` (the current marker, the queue note from
    DR-056, the "—" model), `status_line`, `denied_line`, `tool_line`, `stage_header` and
    `reasoning_transcript`.

  The mirrors return the plain text, and the differential test compares it with
  `Text.plain` or a captured console. The other 20 are pure layout and are listed out of
  scope: tables, panels, styles, glyphs and fixed legends, which arrange text that a
  mirrored function already decided.
- **`tui.activity`.** The indicator is a state machine, and its logic comes in:
  - every `_on_*` handler (which note each event prints: DR-039, #79, #110, #116, #117);
  - `streamed`, `begin_answer`, `ends_on_discarded`, `finish_turn`, `thoughts` and
    `elapsed`;
  - `pump_keys` (the type-ahead buffer and its cap), `cycle_thinking`, `take_typed`,
    `_append_thought`, `_flush_thought`, `_thought_block`, `_hint` and `_queued_input`;
  - `note`, `end_row`, `close_row`, `_print_above` (the open-row rule) and `_resume`;
  - `_clip_at_word` and `_describe_arguments`.

  Out of scope: Rich's `Live` start, repaint and stop (`_show`, `_refresh`, `stop`,
  `_TickingStatus`), `_is_tty`, `keys_captured` (it delegates to the key reader) and
  `_frame` (layout).
- **`tui.cli`.** `main` comes in: which mode wins, and the refusal of a prompt given with
  `--web`. So does `_run_dashboard`: which flags are forwarded to `gui.cli`, with "is the
  `gui` package present" as an oracle input. `parse_args` is an argparse table, a
  third-party adapter. `_invoking_user` asks `getpass`, which is I/O glue.

## Known obstacles, settled before the batches that meet them

1. **Hypothesis examples vary between runs.** The coverage run now fixes
   `--hypothesis-seed=0`, so the gate's verdict is reproducible. A branch that only a rare
   example reaches gets an explicit `@example`.
2. **Platform branches.** These files have branches that Linux never takes: `sys.platform`
   checks in `logic.common.processes`, `logic.common.sandbox`,
   `logic.common.tools.filesystem`, `logic.user_config` and `gui.service`. Each such function
   is split into its deciding half (in scope) and a platform call (`io-glue`, as
   `BackgroundProcess._signal_windows` already is). The other way is a Windows job in CI that
   merges its coverage before the gate runs. Batches 6, 12, 39, 43 and 53 decide which.
3. **Python-version branches.** `python_problem`'s `except ValueError` is reachable only on
   3.11, the oldest version `requires-python` allows: a null byte raises `ValueError` there
   and `SyntaxError` from 3.12 on. Merging coverage from a 3.11 and a 3.13 run keeps such an
   arm honest. Deleting it would break 3.11.
4. **Annotations that lie.** The static pass flags `isinstance(command, str)` in
   `run_command` and `_reading_shell` as unable to fail. They can fail: tool arguments arrive
   from the model's JSON. The fix is the annotation (`object`), not the check.
5. **Inferred state matches.** Most of the 84 Lean-only fields come from structures that
   the report matched to a class by shared field names: `Cfg` to `BaseAgent`, `Acc` to the
   stream accumulators. Each batch declares its `py_state` explicitly. A field that is the
   model's own (fuel, a witness flag) is declared `py_model_only`.
6. **Threads and clocks.** Functions that wait (the process waiter, the automation loop, the
   bridge's approval timeout) take their clock and their events as oracle inputs. The
   differential test drives them with a fake clock, as the modelling skill already asks
   for clocks and cancel flags.
7. **Untested constant mirrors.** Fourteen mirrors of constants or classes have no
   differential test (`TIER_RANK`, `MAX_OPEN_SESSIONS`, `OUTPUT_LIMIT` and others), and one
   `@mirrors("logic.workflows.staged.StagedWorkflow._check_time")` marker names an unmirrored
   method. Each gets a one-line test, or a mirror, in the batch of its module.

## Order and effort

The batches run smallest first: a batch is 1 to 3 modules, grouped until it reaches about
ten agent-hours. The effort is a rough estimate in agent-hours, counted as:

| Gap | Estimate |
|---|---|
| Function to mirror | 30 min (45 min in a stateful module) |
| Mirror with no differential test | 20 min |
| Branch arc not yet taken | 7 min |
| `raise` or `except` arm not yet taken | 12 min |
| Field to map or mark | 3 min |
| Dead-code candidate to triage | 5 to 12 min |
| Batch overhead (PR, review loop, regenerated coverage) | 90 min |

**Total: 58 batches, about 1160 agent-hours.** The figure carries an error of
about ±30%. Batches 1 to 14 hold the small modules, about 116 h. The last ten
(`logic.persistence` through `gui.bridge`, 45% of the in-scope functions) take about 569 h.
`gui.bridge` alone is about 147 h and should be split by class across several PRs.

The pilot is batch 1. Its outcome resets these unit costs before the pace of the rest is
decided.

## Batches

### Batch 1: `logic.common.tools.syntax`, `logic.common.tools.invisible`, `logic.workflows.craft`

Effort: about 3 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tools.syntax` | 32 | 1 | 0 | 0 | 2/2 | 1/2 | 0 | 0 | 0 |
| `logic.common.tools.invisible` | 55 | 3 | 1 | 0 | 2/2 | 0/0 | 0 | 0 | 0 |
| `logic.workflows.craft` | 27 | 1 | 1 | 0 | 0/0 | 0/0 | 0 | 0 | 0 |

`logic.common.tools.syntax`:

- **Cover:** `python_problem` (except (ValueError, MemoryError, RecursionError) L31)

`logic.common.tools.invisible`:

- **Mirror:** `_escape`

`logic.workflows.craft`:

- **Mirror:** `CraftWorkflow.__init__`

### Batch 2: `logic.workflows.forge`, `tui.keys`, `logic.common.tools`

Effort: about 3 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.workflows.forge` | 31 | 1 | 1 | 0 | 0/0 | 0/0 | 0 | 0 | 0 |
| `tui.keys` | 129 | 1 | 1 | 0 | 0/0 | 0/0 | 0 | 0 | 0 |
| `logic.common.tools` | 444 | 1 | 0 | 1 | 1/2 | 0/1 | 0 | 0 | 0 |

`logic.workflows.forge`:

- **Mirror:** `ForgeWorkflow.__init__`

`tui.keys`:

- **Mirror:** `strip_escapes`

`logic.common.tools`:

- **Add a differential test:** `catalog_subset`

### Batch 3: `logic.workflows.named_files`, `logic.connections`, `tui.interrupt`

Effort: about 5 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.workflows.named_files` | 113 | 3 | 0 | 1 | 15/18 | 1/1 | 0 | 0 | 0 |
| `logic.connections` | 231 | 6 | 1 | 1 | 14/16 | 3/3 | 0 | 0 | 2 |
| `tui.interrupt` | 217 | 1 | 0 | 1 | 1/6 | 0/2 | 0 | 0 | 1 |

`logic.workflows.named_files`:

- **Add a differential test:** `named_files`
- **Cover:** `named_files_section` (L104->L105, L107->L108)

`logic.connections`:

- **Mirror:** `Connection.usable`
- **Add a differential test:** `allowed_key`
- **Cover:** `list_connections` (L93->L94); `provider_settings` (L211->L212, L213->L215)
- **Dead-code candidates:** `list_connections` L93 (L93->L94), `provider_settings` L211 (L211->L212)

`tui.interrupt`:

- **Add a differential test:** `stop_on_interrupt`
- **Dead-code candidates:** `stop_on_interrupt` L76 (excluded from coverage by a pragma)

### Batch 4: `logic.inference.base`, `logic.workflows.verdict`, `logic.prompt_overrides`

Effort: about 6 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.base` | 56 | 3 | 3 | 0 | 0/0 | 0/0 | 0 | 0 | 0 |
| `logic.workflows.verdict` | 184 | 4 | 1 | 2 | 18/20 | 0/0 | 0 | 0 | 1 |
| `logic.prompt_overrides` | 84 | 3 | 2 | 0 | 2/2 | 0/4 | 0 | 0 | 0 |

`logic.inference.base`:

- **Mirror:** `ChatModel.complete`, `ChatModel.model`, `ChatModel.stream`

`logic.workflows.verdict`:

- **Mirror:** `Verdict.describe`
- **Add a differential test:** `_read_verdict_line`, `_resolve_target`
- **Dead-code candidates:** `_resolve_target` L182 (L182->L184)

`logic.prompt_overrides`:

- **Mirror:** `_known`, `format_prompt`

### Batch 5: `logic.inference.context_advice`, `logic.common.tool`, `logic.workflows.run_changes`

Effort: about 7 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.context_advice` | 379 | 6 | 2 | 0 | 25/26 | 0/0 | 2 | 3 | 0 |
| `logic.common.tool` | 139 | 5 | 4 | 0 | 0/0 | 0/0 | 0 | 0 | 0 |
| `logic.workflows.run_changes` | 194 | 7 | 2 | 1 | 22/24 | 0/2 | 0 | 0 | 1 |

`logic.inference.context_advice`:

- **Mirror:** `ContextAdvice.to_dict`, `WindowChoice.to_dict`
- **Map or declare abstracted:** `ContextAdvice.detail`, `ContextAdvice.summary`
- **Lean-only fields to map or mark `py_model_only`:** `MInfo.gpu`, `MInfo.measured`, `MInfo.tools`

`logic.common.tool`:

- **Mirror:** `Tool.__call__`, `Tool.clone`, `Tool.to_openai_schema`, `tools_schema`

`logic.workflows.run_changes`:

- **Mirror:** `_longest_backtick_run`, `_one_line`
- **Add a differential test:** `_as_on_disk`
- **Dead-code candidates:** `_as_on_disk` L179 (L179->L180)

### Batch 6: `gui.service`, `logic.common.toolcalls`, `logic.tiers`

Effort: about 8 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `gui.service` | 179 | 3 | 3 | 0 | 0/4 | 0/0 | 0 | 0 | 1 |
| `logic.common.toolcalls` | 61 | 1 | 1 | 0 | 2/14 | 0/0 | 0 | 0 | 4 |
| `logic.tiers` | 150 | 6 | 4 | 1 | 2/2 | 0/0 | 0 | 0 | 0 |

`gui.service`:

- **Mirror:** `_quote`, `render_unit`, `unit_path`
- **Dead-code candidates:** `render_unit` L112 (L112->L113)

`logic.common.toolcalls`:

- **Mirror:** `parse_text_tool_call`
- **Dead-code candidates:** `parse_text_tool_call` L35 (L35->L36), `parse_text_tool_call` L48 (L48->L49), `parse_text_tool_call` L51 (L51->L45), `parse_text_tool_call` L53 (L53->L54)

`logic.tiers`:

- **Mirror:** `TierSpec.is_multi_stage`, `TierSpec.rank`, `describe_tier`, `is_tier`
- **Add a differential test:** `normalise_tier`

### Batch 7: `logic.common.tools.editing`, `logic.errors`, `logic.followups`

Effort: about 10 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tools.editing` | 309 | 9 | 1 | 0 | 52/64 | 2/4 | 0 | 0 | 2 |
| `logic.errors` | 149 | 4 | 4 | 0 | 0/0 | 0/0 | 0 | 0 | 0 |
| `logic.followups` | 372 | 15 | 6 | 0 | 58/58 | 0/0 | 0 | 0 | 0 |

`logic.common.tools.editing`:

- **Mirror:** `_no_change_message`
- **Cover:** `_undecodable` (L217->L222); `_validate_batch_shape` (L240->L241); `edit_file` (L73->L74, L76->L77, L78->L79, L82->L83, L120->L119, L131->L132, L136->L137; except WorkspaceEscapeError L71, UnicodeDecodeError L96)
- **Dead-code candidates:** `edit_file` L82 (L82->L83), `_undecodable` L217 (L217->L222)

`logic.errors`:

- **Mirror:** `MalformedToolCallError.__init__`, `RunCancelled.__init__`, `StageExecutionError.__init__`, `WorkflowBoundExhausted.__init__`

`logic.followups`:

- **Mirror:** `_is_code`, `_is_test`, `_last_stage`, `_mentioned_paths`, `_name`, `_proposes_a_change`
- **Cover:** `_shorten` (L370->L372)

### Batch 8: `logic.tuning`, `logic.inference.discovery`, `logic.common.browse`

Effort: about 11 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.tuning` | 313 | 6 | 1 | 1 | 26/32 | 9/11 | 14 | 0 | 2 |
| `logic.inference.discovery` | 158 | 7 | 5 | 0 | 6/10 | 2/2 | 0 | 0 | 1 |
| `logic.common.browse` | 87 | 3 | 1 | 2 | 0/14 | 0/3 | 0 | 0 | 2 |

`logic.tuning`:

- **Mirror:** `ContextTuning.usable_floor`
- **Add a differential test:** `_typed`
- **Cover:** `Tuning.__post_init__` (L211->L212; raise L212); `Tuning.from_mapping` (L237->L238; raise L238)
- **Map or declare abstracted:** `ClassifierTuning.max_history_messages`, `ClassifierTuning.max_output_tokens`, `ClassifierTuning.reasoning_effort`, `EditingTuning.max_edits_per_call`, `TierBounds.max_format_retries`, `TierBounds.max_tool_rounds`, `TierBounds.max_validation_iterations`, `TierBounds.time_budget_seconds`, `Tuning.classifier`, `Tuning.context`, `Tuning.editing`, `Tuning.session`, `Tuning.shell`, `Tuning.tool_output`
- **Dead-code candidates:** `Tuning.from_mapping` L237 (L237->L238), `_typed` L309 (L309->L313)

`logic.inference.discovery`:

- **Mirror:** `DetectedRuntime.has_models`, `DetectedRuntime.model`, `DetectedRuntime.settings`, `DetectedRuntime.summary`, `DetectedRuntime.usable`
- **Dead-code candidates:** `DetectedRuntime.summary` L71 (L71->L73)

`logic.common.browse`:

- **Mirror:** `FileText.to_dict`
- **Add a differential test:** `list_workspace`, `read_workspace_file`
- **Dead-code candidates:** `list_workspace` L43 (L43->L44), `read_workspace_file` L74 (L74->L75)

### Batch 9: `logic.requirements`, `logic.workflows.review`

Effort: about 9 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.requirements` | 351 | 10 | 6 | 1 | 37/40 | 6/6 | 0 | 0 | 0 |
| `logic.workflows.review` | 74 | 5 | 5 | 0 | 0/0 | 0/0 | 0 | 0 | 0 |

`logic.requirements`:

- **Mirror:** `Requirement.is_verified`, `Requirement.render`, `as_payload`, `format_requirements`, `strip_requirements_section`, `summarise`
- **Add a differential test:** `unverified_ids`

`logic.workflows.review`:

- **Mirror:** `PlanDecision.approve`, `PlanDecision.edit`, `PlanDecision.revise`, `PlanDecision.stop`, `PlanReviewGate.review`

### Batch 10: `logic.inference.settings`, `logic.common.repository`

Effort: about 10 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.settings` | 122 | 6 | 4 | 0 | 5/6 | 1/3 | 6 | 8 | 0 |
| `logic.common.repository` | 175 | 7 | 5 | 1 | 5/10 | 0/3 | 0 | 0 | 4 |

`logic.inference.settings`:

- **Mirror:** `InferenceSettings.__post_init__`, `InferenceSettings.require_model`, `InferenceSettings.with_context_limit`, `InferenceSettings.with_model`
- **Cover:** `same_address` (except ValueError L122)
- **Map or declare abstracted:** `InferenceSettings.context_limit`, `InferenceSettings.discovery_timeout`, `InferenceSettings.request_extras`, `InferenceSettings.stream`, `InferenceSettings.temperature`, `InferenceSettings.timeout`
- **Lean-only fields to map or mark `py_model_only`:** `Env.apiKey`, `Env.baseUrl`, `Env.model`, `Env.provider`, `Section.apiKey`, `Section.baseUrl`, `Section.model`, `Section.provider`

`logic.common.repository`:

- **Mirror:** `_looks_like_a_revision`, `current_branch`, `head_revision`, `is_ancestor`, `is_repository`
- **Add a differential test:** `_harden`
- **Cover:** `run_git` (L94->L95; except FileNotFoundError L110, subprocess.TimeoutExpired L112, OSError L114)
- **Dead-code candidates:** `current_branch` L142 (L142->L143), `current_branch` L142 (L142->L144), `is_ancestor` L157 (L157->L158), `is_ancestor` L157 (L157->L159)

### Batch 11: `logic.common.tools.background`, `logic.common.cancel`

Effort: about 10 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tools.background` | 243 | 9 | 5 | 1 | 25/30 | 1/6 | 0 | 0 | 1 |
| `logic.common.cancel` | 122 | 9 | 7 | 2 | 1/2 | 0/0 | 2 | 0 | 1 |

`logic.common.tools.background`:

- **Mirror:** `_ago`, `_clamp`, `_listing`, `_said`, `start_in_background`
- **Add a differential test:** `stop_process`
- **Cover:** `_wait_for_news` (L181->L182, L183->L184); `_wait_seconds` (except ValueError L166); `process_output` (except ProcessError L135)
- **Dead-code candidates:** `_ago` L241 (L241->L242)

`logic.common.cancel`:

- **Mirror:** `CancelToken.__bool__`, `CancelToken.__init__`, `CancelToken.__repr__`, `CancelToken.cause`, `CancelToken.reason`, `CancelToken.requested`, `_Request.__init__`
- **Add a differential test:** `CancelToken.clear`, `CancelToken.request`
- **Map or declare abstracted:** `CancelToken._event`, `CancelToken._lock`
- **Dead-code candidates:** `CancelToken.__repr__` L120 (excluded from coverage by a pragma)

### Batch 12: `logic.user_config`, `logic.common.allowances`

Effort: about 11 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.user_config` | 243 | 8 | 3 | 0 | 14/22 | 0/8 | 0 | 0 | 6 |
| `logic.common.allowances` | 307 | 14 | 5 | 0 | 51/66 | 3/4 | 2 | 0 | 0 |

`logic.user_config`:

- **Mirror:** `_means`, `_parse_mapping`, `read_yaml_mapping`
- **Cover:** `_with_updates` (L188->L189; raise L190); `save_default_inference` (L228->L229, L230->L231, L232->L233; raise L229, L231, L233); `user_config_dir` (L53->L54, L55->L56, L55->L57)
- **Dead-code candidates:** `user_config_dir` L53 (L53->L54), `user_config_dir` L55 (L55->L56), `user_config_dir` L55 (L55->L57), `_parse_mapping` L131 (L131->L132), `save_default_inference` L228 (L228->L229), `save_default_inference` L232 (L232->L233)

`logic.common.allowances`:

- **Mirror:** `Allowance.key`, `Allowance.label`, `Allowance.to_dict`, `AllowanceOffer.label`, `AllowanceOffer.to_dict`
- **Cover:** `allowance_for_rule` (L298->L299, L300->L301, L300->L302, L302->L303, L302->L304; raise L303); `offer_for` (L228->L244, L244->L245, L244->L250, L247->L248, L247->L249)
- **Map or declare abstracted:** `AllowanceOffer.allowance`, `AllowanceOffer.reason`

### Batch 13: `logic.common.tool_output`, `logic.workflows.spark`

Effort: about 11 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tool_output` | 257 | 12 | 3 | 2 | 9/22 | 0/3 | 3 | 0 | 3 |
| `logic.workflows.spark` | 252 | 11 | 8 | 1 | 9/10 | 0/1 | 1 | 0 | 1 |

`logic.common.tool_output`:

- **Mirror:** `BoundedToolOutput.max_chars`, `FileToolOutputStore.__init__`, `ToolOutputStore.save`
- **Add a differential test:** `FileToolOutputStore._ensure_ignored`, `FileToolOutputStore.save`
- **Cover:** `BoundedToolOutput._preview` (L237->L238, L237->L244); `BoundedToolOutput.apply` (L230->L232); `BoundedToolOutput.clamped` (L217->L218, L220->L221); `FileToolOutputStore._rotate` (except OSError L185); `NullToolOutputStore.save` (lines L81)
- **Map or declare abstracted:** `BoundedToolOutput._store`, `FileToolOutputStore._directory`, `FileToolOutputStore._workspace`
- **Dead-code candidates:** `FileToolOutputStore.save` L106 (L106->L108), `FileToolOutputStore.save` L111 (L111->L112), `BoundedToolOutput.clamped` L220 (L220->L221)

`logic.workflows.spark`:

- **Mirror:** `OneFileEdits.__init__`, `SparkAgent.__init__`, `SparkAgent.system_prompt`, `SparkWorkflow._build`, `SparkWorkflow.run`, `SparkWorkflow.stream`, `SparkWorkflow.tier`, `_file_key`
- **Add a differential test:** `OneFileEdits.precheck`
- **Cover:** `SparkWorkflow._outcome` (L224->L225)
- **Map or declare abstracted:** `OneFileEdits._edit`
- **Dead-code candidates:** `SparkWorkflow._outcome` L224 (L224->L225)

### Batch 14: `gui.cli`, `logic.workflows.stages`

Effort: about 11 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `gui.cli` | 290 | 3 | 2 | 1 | 0/16 | 0/4 | 0 | 0 | 11 |
| `logic.workflows.stages` | 431 | 14 | 4 | 2 | 21/26 | 3/3 | 13 | 0 | 1 |

`gui.cli`:

- **Mirror:** `main`, `serve`
- **Add a differential test:** `_open_browser`
- **Dead-code candidates:** `main` L132 (L132->L133), `main` L132 (L132->L140), `main` L145 (L145->L149), `main` L145 (L145->L159), `main` L159 (L159->L160), `main` L159 (L159->L162), `serve` L201 (L201->L207), `serve` L220 (L220->L221), `serve` L225 (L225->L227), `serve` L233 (L233->L237), `serve` L238 (L238->L239)

`logic.workflows.stages`:

- **Mirror:** `StageSpec.owns_ledger`, `_common_prefix`, `_shares_its_file`, `_shell`
- **Add a differential test:** `StageAgent.__init__`, `StageAgent.stage_rules`
- **Cover:** `_reading_shell` (L279->L290); `validate_scratch_guard` (L189->L190, L202->L203, L215->L216)
- **Map or declare abstracted:** `StageAgent._system_prompt_template`, `StageAgent.forced_answer_notice`, `StageAgent.requires_changes`, `StageAgent.spec`, `StageSpec.allowed_statuses`, `StageSpec.artifact`, `StageSpec.guard`, `StageSpec.label`, `StageSpec.name`, `StageSpec.reads_only`, `StageSpec.system_prompt`, `StageSpec.title`, `StageSpec.tool_names`
- **Dead-code candidates:** `_reading_shell` L279 (`isinstance(command, str)` cannot fail: command is annotated str)

### Batch 15: `logic.inference.ollama`

Effort: about 7 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.ollama` | 207 | 10 | 7 | 0 | 7/16 | 1/2 | 1 | 0 | 4 |

`logic.inference.ollama`:

- **Mirror:** `OllamaCatalog.__init__`, `OllamaCatalog.list_models`, `OllamaCatalog.loaded_window`, `OllamaCatalog.root`, `OllamaCatalog.served_context_lengths`, `OllamaCatalog.version`, `native_root`
- **Cover:** `OllamaCatalog._loaded` (L117->L118, L121->L122; except Exception L115); `OllamaCatalog._to_model_info` (L161->L162)
- **Map or declare abstracted:** `OllamaCatalog._settings`
- **Dead-code candidates:** `OllamaCatalog._loaded` L117 (L117->L118), `OllamaCatalog._loaded` L121 (L121->L122), `OllamaCatalog.list_models` L141 (L141->L142), `OllamaCatalog._to_model_info` L161 (L161->L162)

### Batch 16: `logic.diagnostics`

Effort: about 7 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.diagnostics` | 218 | 8 | 7 | 0 | 8/18 | 0/2 | 0 | 0 | 3 |

`logic.diagnostics`:

- **Mirror:** `Diagnosis.healthy`, `Diagnosis.total_models`, `Diagnosis.usable_runtimes`, `_any_tool_capable`, `_probe_configured`, `_same_url`, `diagnose`
- **Dead-code candidates:** `diagnose` L55 (L55->L56), `diagnose` L72 (L72->L73), `diagnose` L85 (L85->L86)

### Batch 17: `logic.common.tools.shell`

Effort: about 7 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tools.shell` | 677 | 20 | 5 | 0 | 137/150 | 3/7 | 0 | 0 | 4 |

`logic.common.tools.shell`:

- **Mirror:** `_lex`, `_lex_loosely`, `_wanted`, `_without_trailing_backslash`, `_words`
- **Cover:** `_lands_inside` (except (OSError, RuntimeError) L676); `_read_only_segments` (L370->L371); `changes_files` (L288->L289, L292->L293); `refuse_escaping_command` (L483->L484); `run_command` (L117->L120, L124->L127, L147->L148, L151->L152, L161->L162, L175->L176, L229->L230; except (OSError, ValueError, RuntimeError) L157, (OSError, UnicodeEncodeError) L219)
- **Dead-code candidates:** `run_command` L117 (`isinstance(command, str)` cannot fail: command is annotated str), `run_command` L117 (`isinstance(cwd, str)` cannot fail: cwd is annotated str), `_read_only_segments` L370 (L370->L371), `_wanted` L466 (L466->L467)

### Batch 18: `tui.cli`

Effort: about 7 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `tui.cli` | 256 | 2 | 2 | 0 | 0/32 | 0/0 | 0 | 0 | 8 |

`tui.cli`:

- **Mirror:** `_run_dashboard`, `main`
- **Dead-code candidates:** `main` L148 (L148->L149), `main` L153 (L153->L154), `main` L159 (L159->L171), `main` L171 (L171->L172), `main` L171 (L171->L184), `_run_dashboard` L220 (L220->L221), `_run_dashboard` L222 (L222->L223), `_run_dashboard` L230 (L230->L231)

### Batch 19: `logic.inference.ollama_cloud`

Effort: about 7 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.ollama_cloud` | 183 | 10 | 8 | 0 | 10/22 | 1/2 | 0 | 0 | 2 |

`logic.inference.ollama_cloud`:

- **Mirror:** `OllamaCloudCatalog.__init__`, `OllamaCloudCatalog._headers`, `OllamaCloudCatalog._show`, `OllamaCloudCatalog._show_all`, `OllamaCloudCatalog.list_models`, `OllamaCloudCatalog.root`, `_positive_int`, `_tool_support`
- **Cover:** `_published_context` (L162->L163)
- **Dead-code candidates:** `OllamaCloudCatalog.list_models` L86 (L86->L87), `OllamaCloudCatalog._show_all` L110 (L110->L109)

### Batch 20: `logic.inference.registry`

Effort: about 7 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.registry` | 234 | 7 | 6 | 0 | 4/6 | 1/3 | 8 | 4 | 1 |

`logic.inference.registry`:

- **Mirror:** `create_chat_model`, `create_model_catalog`, `discoverable_providers`, `get_provider`, `local_providers`, `register_provider`
- **Map or declare abstracted:** `Provider.api_key_env`, `Provider.catalog`, `Provider.chat_model`, `Provider.default_base_url`, `Provider.description`, `Provider.requires_api_key`, `Provider.serves_requested_window`, `Provider.shared`
- **Lean-only fields to map or mark `py_model_only`:** `ProviderRow.defaultUrl`, `ProviderRow.keyEnv`, `ProviderRow.requiresKey`, `ProviderRow.servesWindow`
- **Dead-code candidates:** `register_provider` L90 (L90->L91)

### Batch 21: `logic.inference.catalog`

Effort: about 8 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.catalog` | 226 | 8 | 6 | 1 | 0/10 | 0/0 | 9 | 0 | 1 |

`logic.inference.catalog`:

- **Mirror:** `LoadedWindowReader.loaded_window`, `ModelCatalog.list_models`, `ModelInfo.describe`, `OpenAICompatibleCatalog.__init__`, `OpenAICompatibleCatalog.list_models`, `_openai_model`
- **Add a differential test:** `ModelInfo.is_context_capped`
- **Map or declare abstracted:** `ModelInfo.context_length`, `ModelInfo.context_length_measured`, `ModelInfo.family`, `ModelInfo.gpu_fraction`, `ModelInfo.max_context_length`, `ModelInfo.name`, `ModelInfo.parameter_size`, `ModelInfo.quantization`, `ModelInfo.size_bytes`
- **Dead-code candidates:** `OpenAICompatibleCatalog.list_models` L178 (L178->L179)

### Batch 22: `logic.inference.types`

Effort: about 8 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.types` | 177 | 9 | 8 | 0 | 7/10 | 1/1 | 3 | 3 | 0 |

`logic.inference.types`:

- **Mirror:** `CompletionResult.has_tool_calls`, `CompletionResult.is_empty`, `StreamChunk.is_final`, `ToolCall.from_payload`, `ToolCall.to_payload`, `Usage.from_payload`, `Usage.to_dict`, `Usage.total_tokens`
- **Map or declare abstracted:** `CompletionResult.finish_reason`, `CompletionResult.tool_calls`, `CompletionResult.usage`
- **Lean-only fields to map or mark `py_model_only`:** `Completion.calls`, `Completion.finish`, `Completion.progress`

### Batch 23: `logic.common.tools.git`

Effort: about 8 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tools.git` | 312 | 11 | 5 | 0 | 35/62 | 1/4 | 0 | 0 | 5 |

`logic.common.tools.git`:

- **Mirror:** `_annotate_status`, `_repository_may_hold`, `_truthy`, `_within_folded`, `_without_settings`
- **Cover:** `_pathspec` (L151->L152); `git_diff` (L88->L89, L91->L92); `git_log` (L122->L123, L124->L125; except (TypeError, ValueError) L108); `git_status` (L67->L68, L69->L70)
- **Dead-code candidates:** `_without_settings` L185 (L185->L186), `_without_settings` L189 (L189->L190), `_without_settings` L205 (L205->L206), `_without_settings` L218 (L218->L219), `_annotate_status` L283 (L283->L284)

### Batch 24: `tui.approval`

Effort: about 8 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `tui.approval` | 218 | 13 | 9 | 3 | 11/20 | 0/1 | 5 | 0 | 0 |

`tui.approval`:

- **Mirror:** `TerminalApprovalGate.__init__`, `TerminalApprovalGate._save`, `TerminalApprovalGate.adopt`, `TerminalApprovalGate.always_allowed`, `TerminalApprovalGate.prompt_hint`, `TerminalApprovalGate.reset`, `TerminalApprovalGate.watch_for_stop`, `TerminalApprovalGate.workspace_allowed`, `TerminalApprovalGate.workspace_dropped`
- **Add a differential test:** `TerminalApprovalGate._refuse_stopped`, `TerminalApprovalGate._workspace`, `TerminalApprovalGate.request`
- **Map or declare abstracted:** `TerminalApprovalGate._always_allow`, `TerminalApprovalGate._console`, `TerminalApprovalGate._keep`, `TerminalApprovalGate._stop_requested`, `TerminalApprovalGate._workspace_rules`

### Batch 25: `logic.classifier`

Effort: about 9 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.classifier` | 264 | 10 | 6 | 1 | 25/40 | 1/3 | 6 | 0 | 1 |

`logic.classifier`:

- **Mirror:** `Classification.is_confident`, `TaskClassifier._read_json`, `TaskClassifier._system_prompt`, `TaskClassifier._user_prompt`, `_fenced`, `_json_candidates`
- **Add a differential test:** `TaskClassifier.classify`
- **Map or declare abstracted:** `TaskClassifier._budget`, `TaskClassifier._max_history_messages`, `TaskClassifier._max_output_tokens`, `TaskClassifier._model`, `TaskClassifier._prompt_overrides`, `TaskClassifier._reasoning_effort`
- **Dead-code candidates:** `TaskClassifier._read_json` L206 (L206->L207)

### Batch 26: `logic.common.approval`

Effort: about 9 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.approval` | 246 | 18 | 6 | 6 | 4/8 | 0/3 | 3 | 0 | 0 |

`logic.common.approval`:

- **Mirror:** `ApprovalGate.request`, `ApprovalRequest.to_dict`, `AutoApproveGate.__init__`, `AutoApproveGate.authorized_by`, `CallbackApprovalGate.__init__`, `CallbackApprovalGate.request`
- **Add a differential test:** `ApprovalDecision.allow`, `ApprovalDecision.deny`, `ApprovalPolicy.gates_edits`, `ApprovalPolicy.including_edits`, `AutoApproveGate.request`, `DenyingApprovalGate.request`
- **Cover:** `ApprovalRequest.summary` (except (TypeError, ValueError) L127); `requires_approval` (lines L103)
- **Map or declare abstracted:** `ApprovalRequest.arguments`, `ApprovalRequest.tool_name`, `AutoApproveGate._authorized_by`

### Batch 27: `logic.workflows.base`

Effort: about 10 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.workflows.base` | 216 | 9 | 9 | 0 | 3/8 | 0/3 | 0 | 0 | 1 |

`logic.workflows.base`:

- **Mirror:** `Workflow.run`, `Workflow.stream`, `Workflow.tier`, `WorkflowOutcome.succeeded`, `WorkflowRequest.review_words`, `available_tiers`, `create_workflow`, `register_workflow`, `supports_tier`
- **Dead-code candidates:** `register_workflow` L192 (L192->L193)

### Batch 28: `logic.common.execution`

Effort: about 10 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.execution` | 313 | 15 | 8 | 1 | 11/18 | 1/6 | 5 | 0 | 0 |

`logic.common.execution`:

- **Mirror:** `ToolExecutor._emit`, `ToolExecutor._unknown_tool_message`, `ToolExecutor.approval_policy`, `ToolExecutor.has`, `ToolExecutor.tools`, `ToolExecutor.workspace`, `ToolResult.__init__`, `_binds`
- **Add a differential test:** `ToolExecutor._precheck`
- **Cover:** `ToolExecutor._invoke` (L253->L255, L253->L256; except TypeError L252, Exception L258)
- **Map or declare abstracted:** `ToolExecutor._approval_gate`, `ToolExecutor._approval_policy`, `ToolExecutor._events`, `ToolExecutor._output`, `ToolExecutor._workspace`

### Batch 29: `logic.common.events`

Effort: about 10 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.events` | 110 | 11 | 11 | 0 | 2/2 | 0/1 | 0 | 0 | 0 |

`logic.common.events`:

- **Mirror:** `CallbackEventSink.__init__`, `CallbackEventSink.emit`, `CompositeEventSink.__init__`, `CompositeEventSink.emit`, `Event.to_dict`, `EventSink.emit`, `NullEventSink.emit`, `RecordingEventSink.__init__`, `RecordingEventSink.emit`, `RecordingEventSink.of_type`, `RecordingEventSink.to_dicts`

### Batch 30: `gui.payloads`

Effort: about 10 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `gui.payloads` | 297 | 14 | 12 | 2 | 0/18 | 0/0 | 0 | 0 | 3 |

`gui.payloads`:

- **Mirror:** `_clip`, `change_payload`, `diagnosis_payload`, `event_payload`, `model_payload`, `record_payload`, `revert_payload`, `runtime_payload`, `tier_payloads`, `trace_payload`, `turn_payload`, `warnings_payload`
- **Add a differential test:** `connection_payload`, `session_title`
- **Dead-code candidates:** `session_title` L253 (L253->L251), `_clip` L285 (L285->L287), `warnings_payload` L295 (L295->L294)

### Batch 31: `tui.headless`

Effort: about 11 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `tui.headless` | 381 | 9 | 6 | 2 | 26/46 | 2/13 | 0 | 0 | 9 |

`tui.headless`:

- **Mirror:** `_change`, `_ended_by`, `_event`, `_failure`, `_result`, `_text`
- **Add a differential test:** `_resume_record`, `_writer`
- **Cover:** `run_headless` (L68->L69, L78->L90, L99->L100, L105->L106, L106->L107, L106->L108, L109->L110, L114->L115, L149->L150, L149->L151, L152->L153; raise L150; except ConfigurationError L75, BaseException L147, BaseException L183, BaseException L190)
- **Dead-code candidates:** `run_headless` L78 (L78->L90), `run_headless` L99 (L99->L100), `run_headless` L105 (L105->L106), `run_headless` L106 (L106->L107), `run_headless` L106 (L106->L108), `run_headless` L109 (L109->L110), `_ended_by` L233 (L233->L238), `_writer` L290 (excluded from coverage by a pragma), `_writer` L302 (L302->L303)

### Batch 32: `logic.common.workspace`

Effort: about 12 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.workspace` | 215 | 16 | 13 | 2 | 15/28 | 4/9 | 0 | 0 | 4 |

`logic.common.workspace`:

- **Mirror:** `SettingsFolder.find`, `SettingsFolder.holds`, `SettingsFolder.is_folder`, `Workspace.__str__`, `Workspace._git_folders`, `Workspace._in_git_folder`, `Workspace.at`, `Workspace.contains`, `Workspace.display`, `Workspace.in_settings`, `_folded`, `_settings_folder`, `_within`
- **Add a differential test:** `Workspace.git_refusal`, `Workspace.settings_refusal`
- **Dead-code candidates:** `Workspace._git_folders` L133 (L133->L132), `Workspace.__str__` L157 (excluded from coverage by a pragma), `SettingsFolder.find` L173 (L173->L174), `SettingsFolder.holds` L194 (L194->L195)

### Batch 33: `logic.saved_allowances`

Effort: about 12 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.saved_allowances` | 298 | 16 | 6 | 8 | 2/30 | 1/7 | 3 | 0 | 3 |

`logic.saved_allowances`:

- **Mirror:** `AllowanceFile.__init__`, `AllowanceFile._inside_message`, `AllowanceFile._write`, `AllowanceFile.add`, `AllowanceFile.remove`, `_is_hex`
- **Add a differential test:** `AllowanceFile._read`, `AllowanceFile.for_workspace`, `AllowanceFile.inside_workspace`, `AllowanceFile.path`, `AllowanceFile.restore`, `AllowanceFile.rules`, `AllowanceFile.seal`, `_mac`
- **Cover:** `_recheck_all` (L74->L75, L74->L81; except ValueError L78)
- **Map or declare abstracted:** `AllowanceFile._path`, `AllowanceFile._workspace`, `AllowanceFile.problems`
- **Dead-code candidates:** `AllowanceFile.restore` L220 (L220->L221), `AllowanceFile._read` L258 (L258->L259), `AllowanceFile._read` L265 (L265->L266)

### Batch 34: `logic.inference.ollama_chat`

Effort: about 14 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.ollama_chat` | 379 | 13 | 7 | 1 | 39/70 | 4/12 | 6 | 6 | 11 |

<details><summary><code>logic.inference.ollama_chat</code>: full list</summary>

- **Mirror:** `OllamaChatModel._build_request`, `OllamaChatModel._normalise`, `_NativeAccumulator.__init__`, `_arguments_of`, `_parse_ndjson_line`, `_text_of`, `to_native_messages`
- **Add a differential test:** `_raise_for_error_text`
- **Cover:** `OllamaChatModel._raise_for_http_error` (except Exception L212); `OllamaChatModel._request_body` (L85->L86, L93->L94); `OllamaChatModel.stream` (L153->L154, L168->L151, L180->L181, L180->L183, L189->L192, L189->L193; raise L182, L192; except _RateLimitedInStream L159, urllib.error.HTTPError L180, (OSError, http.client.HTTPException) L189); `_NativeAccumulator.absorb` (L283->L284, L296->L297, L297->L296, L297->L300)
- **Map or declare abstracted:** `OllamaChatModel._reached`, `_NativeAccumulator._calls_tail`, `_NativeAccumulator._content_tail`, `_NativeAccumulator._done_reason`, `_NativeAccumulator._reasoning_filter`, `_NativeAccumulator._usage`
- **Lean-only fields to map or mark `py_model_only`:** `Acc.content`, `Acc.held`, `Acc.reasoning`, `Chunk.resent`, `Chunk.result`, `Message.content`
- **Dead-code candidates:** `OllamaChatModel._request_body` L93 (L93->L94), `OllamaChatModel.stream` L153 (L153->L154), `to_native_messages` L240 (L240->L242), `to_native_messages` L245 (L245->L247), `to_native_messages` L251 (L251->L253), `_NativeAccumulator.absorb` L283 (L283->L284), `_NativeAccumulator.absorb` L297 (L297->L296), `_parse_ndjson_line` L326 (L326->L327), `_text_of` L360 (L360->L361), `_arguments_of` L371 (L371->L372), `_arguments_of` L373 (L373->L379)

</details>

### Batch 35: `logic.common.tools.web`

Effort: about 15 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tools.web` | 416 | 23 | 16 | 0 | 31/54 | 9/17 | 0 | 0 | 20 |

<details><summary><code>logic.common.tools.web</code>: full list</summary>

- **Mirror:** `BlockedRedirectError.__init__`, `NonPublicAddressError.__init__`, `_CheckedHTTPConnection.__init__`, `_CheckedHTTPHandler.http_open`, `_CheckedHTTPSConnection.__init__`, `_CheckedHTTPSHandler.https_open`, `_TextExtractor.__init__`, `_TextExtractor.handle_data`, `_TextExtractor.handle_endtag`, `_TextExtractor.handle_starttag`, `_TextExtractor.text`, `_is_public`, `_non_public_reason`, `_parse_results`, `_refused_connection`, `_through_proxy`
- **Cover:** `_GuardedRedirectHandler.redirect_request` (L264->L265, L264->L266; raise L265); `fetch_url` (L338->L339; except (TypeError, ValueError) L295, BlockedRedirectError L312, LookupError L336); `web_search` (L397->L398, L397->L399, L400->L401, L400->L402; except (TypeError, ValueError) L366, BlockedRedirectError L381, urllib.error.HTTPError L386)
- **Dead-code candidates:** `_TextExtractor.handle_starttag` L78 (L78->L79), `_TextExtractor.handle_starttag` L78 (L78->L80), `_TextExtractor.handle_starttag` L80 (L80->exit), `_TextExtractor.handle_starttag` L80 (L80->L81), `_TextExtractor.handle_endtag` L84 (L84->exit), `_TextExtractor.handle_endtag` L84 (L84->L85), `_TextExtractor.handle_data` L88 (L88->exit), `_TextExtractor.handle_data` L88 (L88->L89), `_CheckedHTTPSConnection.__init__` L218 (L218->exit), `fetch_url` L338 (L338->L339), `web_search` L397 (L397->L398), `web_search` L397 (L397->L399), `web_search` L400 (L400->L401), `web_search` L400 (L400->L402), `_parse_results` L407 (L407->L408), `_parse_results` L407 (L407->L416), `_parse_results` L411 (L411->L412), `_parse_results` L411 (L411->L413), `_parse_results` L414 (L414->L407), `_parse_results` L414 (L414->L415)

</details>

### Batch 36: `logic.yaml_edit`

Effort: about 15 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.yaml_edit` | 350 | 17 | 17 | 0 | 72/108 | 0/0 | 0 | 0 | 13 |

`logic.yaml_edit`:

- **Mirror:** `_Line.__init__`, `_Line.indent`, `_Line.structural`, `_block_end`, `_closing_double_quote`, `_closing_single_quote`, `_content_indent`, `_find`, `_insert`, `_last_content`, `_render`, `_replace_value`, `_set`, `_split`, `_split_value`, `_step`, `set_scalars`
- **Dead-code candidates:** `set_scalars` L90 (L90->L91), `_split` L118 (L118->L120), `_set` L171 (L171->L202), `_set` L173 (L173->L174), `_set` L202 (excluded from coverage by a pragma), `_find` L220 (L220->L221), `_split_value` L307 (L307->L308), `_split_value` L311 (L311->L312), `_closing_double_quote` L318 (L318->L325), `_closing_double_quote` L319 (L319->L320), `_closing_single_quote` L330 (L330->L337), `_closing_single_quote` L332 (L332->L333), `_render` L344 (L344->L345)

### Batch 37: `logic.common.context`

Effort: about 16 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.context` | 699 | 21 | 13 | 1 | 56/76 | 4/7 | 6 | 0 | 9 |

`logic.common.context`:

- **Mirror:** `ContextBudget.__init__`, `ContextBudget._anchored_groups`, `ContextBudget._assemble`, `ContextBudget._metrics`, `ContextBudget._prune_rounds`, `ContextBudget.estimate`, `ContextBudget.estimator_chars_per_token`, `ContextBudget.from_tuning`, `ContextBudget.tool_result_char_allowance`, `ContextMetrics.dropped_message_count`, `ContextMetrics.to_dict`, `TokenEstimator.estimate`, `_prepend_notice`
- **Add a differential test:** `ContextBudget.prepare`
- **Cover:** `ContextBudget._fit` (L497->L499, L500->L501, L500->L502, L535->L537); `HeuristicTokenEstimator.estimate` (except (TypeError, ValueError) L195)
- **Map or declare abstracted:** `ContextBudget._window_start`, `ContextBudget.context_limit`, `ContextBudget.estimator`, `ContextBudget.max_history_rounds`, `ContextBudget.reserved_output_tokens`, `ContextBudget.safety_factor`
- **Dead-code candidates:** `_prepend_notice` L122 (L122->L124), `_prepend_notice` L124 (L124->L125), `_prepend_notice` L124 (L124->L127), `ContextBudget.tool_result_char_allowance` L340 (L340->L341), `ContextBudget.prepare` L385 (L385->L386), `ContextBudget._fit` L535 (L535->L537), `ContextBudget._prune_rounds` L648 (L648->L650), `ContextBudget._prune_rounds` L651 (L651->L652), `ContextBudget._prune_rounds` L651 (L651->L653)

### Batch 38: `logic.credentials`

Effort: about 17 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.credentials` | 348 | 21 | 16 | 0 | 31/42 | 5/11 | 9 | 2 | 2 |

`logic.credentials`:

- **Mirror:** `CredentialStore.__init__`, `CredentialStore._keys`, `CredentialStore._keys_or_empty`, `CredentialStore._write`, `CredentialStore.delete`, `CredentialStore.path`, `CredentialStore.providers`, `CredentialStore.save`, `CredentialStore.stamp`, `CredentialStore.stored`, `CredentialStore.usable`, `CredentialStore.view`, `ProviderKey.__init__`, `_name`, `_variable`, `checked_key`
- **Cover:** `ProviderKey.check` (L320->L321)
- **Map or declare abstracted:** `CredentialStore._lock`, `CredentialStore._path`, `KeyView.has_key`, `KeyView.masked`, `KeyView.saved`, `KeyView.saved_is_shown`, `KeyView.source`, `ProviderKey._pinned`, `ProviderKey._store`
- **Lean-only fields to map or mark `py_model_only`:** `PK.key`, `Settings.url`
- **Dead-code candidates:** `CredentialStore._keys` L145 (L145->L143), `CredentialStore.save` L238 (L238->L239)

### Batch 39: `logic.common.sandbox`

Effort: about 18 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.sandbox` | 550 | 18 | 16 | 0 | 45/70 | 0/3 | 0 | 0 | 7 |

`logic.common.sandbox`:

- **Mirror:** `SandboxSettings.__post_init__`, `_account_home`, `_command_flags`, `_flags`, `_policy_inputs`, `_real`, `_repository_mounts`, `_under`, `configure`, `current_settings`, `notice`, `refusal`, `shell`, `status`, `table_for`, `wrap`
- **Dead-code candidates:** `SandboxSettings.__post_init__` L142 (L142->L143), `_repository_mounts` L370 (L370->L379), `_repository_mounts` L373 (L373->L379), `_repository_mounts` L376 (L376->L377), `_repository_mounts` L382 (L382->L384), `_flags` L413 (L413->L400), `refusal` L522 (L522->L523)

### Batch 40: `gui.automation`

Effort: about 18 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `gui.automation` | 280 | 17 | 14 | 3 | 2/32 | 0/4 | 8 | 0 | 7 |

`gui.automation`:

- **Mirror:** `AutomationRunner.__init__`, `AutomationRunner._loop`, `AutomationRunner.alive`, `AutomationRunner.check_watcher_now`, `AutomationRunner.run_schedule_now`, `AutomationRunner.start`, `AutomationRunner.stop`, `Desk.is_running`, `Desk.publish_automation`, `Desk.start_unattended`, `_Report.__init__`, `_Report.frame`, `_Report.publish`, `_check_item`
- **Add a differential test:** `AutomationRunner._start_schedule`, `AutomationRunner._start_watcher`, `AutomationRunner.tick`
- **Map or declare abstracted:** `AutomationRunner._clock`, `AutomationRunner._command_runner`, `AutomationRunner._desk`, `AutomationRunner._interval`, `AutomationRunner._stopping`, `AutomationRunner._store`, `AutomationRunner._thread`, `AutomationRunner._work`
- **Dead-code candidates:** `Desk.is_running` L58 (L58->exit), `Desk.publish_automation` L60 (L60->exit), `AutomationRunner.start` L93 (L93->L94), `AutomationRunner.tick` L134 (L134->L135), `AutomationRunner.run_schedule_now` L158 (L158->L159), `AutomationRunner.check_watcher_now` L171 (L171->L172), `_check_item` L266 (L266->L267)

### Batch 41: `logic.inference.openai_compatible`

Effort: about 18 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.inference.openai_compatible` | 892 | 41 | 14 | 4 | 111/134 | 18/23 | 7 | 0 | 12 |

<details><summary><code>logic.inference.openai_compatible</code>: full list</summary>

- **Mirror:** `OpenAICompatibleChatModel.__init__`, `OpenAICompatibleChatModel._build_request`, `OpenAICompatibleChatModel._parse_sse_line`, `OpenAICompatibleChatModel.model`, `OpenAICompatibleChatModel.settings`, `_CallSlot.__init__`, `_ControlTokenFilter.__init__`, `_RepetitionCheck.__init__`, `_StreamAccumulator.__init__`, `_Tail.__init__`, `_Tail.add`, `_Tail.held`, `_TransientInferenceError.__init__`, `_last_chars`
- **Add a differential test:** `OpenAICompatibleChatModel._unreachable_message`, `_RepetitionCheck._wrote`, `_error_fields`, `_raise_for_per_minute_limit`
- **Cover:** `OpenAICompatibleChatModel._fall_back_to_complete` (L453->L454); `OpenAICompatibleChatModel._normalise` (L599->L600; raise L600); `OpenAICompatibleChatModel._post` (L515->L522, L519->L520; raise L520, L522); `OpenAICompatibleChatModel._post_once` (L535->L536; raise L536); `OpenAICompatibleChatModel._raise_for_http_error` (except Exception L588); `OpenAICompatibleChatModel._request_body` (L481->L482, L483->L484); `OpenAICompatibleChatModel.stream` (L346->L347, L348->L350, L378->L372); `_RepetitionCheck.repeating` (L758->L759); `_StreamAccumulator._absorb_tool_call` (L854->L855); `_StreamAccumulator.absorb` (L814->L815, L818->L819, L825->L826, L829->L828); `_StreamAccumulator.finish` (L867->L868)
- **Map or declare abstracted:** `OpenAICompatibleChatModel._settings`, `_RepetitionCheck._recent`, `_RepetitionCheck._recent_held`, `_StreamAccumulator._content_tail`, `_StreamAccumulator._finish_reason`, `_StreamAccumulator._reasoning_filter`, `_StreamAccumulator._usage`
- **Dead-code candidates:** `_error_fields` L150 (L150->L151), `OpenAICompatibleChatModel.stream` L348 (L348->L350), `OpenAICompatibleChatModel._post` L515 (L515->L522), `OpenAICompatibleChatModel._post_once` L535 (L535->L536), `_last_chars` L687 (L687->L688), `_RepetitionCheck._wrote` L719 (L719->L720), `_StreamAccumulator.absorb` L814 (L814->L815), `_StreamAccumulator.absorb` L818 (L818->L819), `_StreamAccumulator.absorb` L825 (L825->L826), `_StreamAccumulator.absorb` L829 (L829->L828), `_StreamAccumulator._absorb_tool_call` L854 (L854->L855), `_StreamAccumulator.finish` L867 (L867->L868)

</details>

### Batch 42: `logic.common.memory`

Effort: about 21 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.memory` | 466 | 35 | 23 | 2 | 23/30 | 4/5 | 11 | 6 | 1 |

`logic.common.memory`:

- **Mirror:** `AgentMemory.__init__`, `AgentMemory.add_assistant`, `AgentMemory.add_skipped_tool_result`, `AgentMemory.add_tool_result`, `AgentMemory.add_user`, `AgentMemory.begin_round`, `AgentMemory.seed`, `Attempt.render`, `Exchange.render`, `RequestMemory.__init__`, `RequestMemory.artifacts`, `RequestMemory.attempts_for`, `RequestMemory.commands_since_change`, `RequestMemory.files_changed`, `RequestMemory.get`, `RequestMemory.has`, `SessionMemory._over_verbatim`, `SessionMemory._stored`, `SessionMemory.build_context`, `SessionMemory.clear`, `SessionMemory.exchanges`, `SessionMemory.summary`, `_describe`
- **Add a differential test:** `RequestMemory.note_file_changed`, `RequestMemory.note_write`
- **Map or declare abstracted:** `RequestMemory._attempt_counts`, `RequestMemory._attempts`, `RequestMemory._commands`, `RequestMemory._files_changed`, `RequestMemory._max_artifact_chars`, `RequestMemory.requirement_text_kept`, `RequestMemory.requirements`, `SessionMemory._max_exchange_chars`, `SessionMemory._max_summary_chars`, `SessionMemory.compression_failures`, `SessionMemory.last_compression_error`
- **Lean-only fields to map or mark `py_model_only`:** `Session.failures`, `SessionCfg.maxExchange`, `SessionCfg.maxSummary`, `Turn.answer`, `Turn.succeeded`, `Turn.transcript`
- **Dead-code candidates:** `SessionMemory.build_context` L406 (L406->L404)

### Batch 43: `logic.common.tools.filesystem`

Effort: about 23 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.tools.filesystem` | 741 | 17 | 5 | 5 | 29/140 | 0/14 | 0 | 0 | 21 |

<details><summary><code>logic.common.tools.filesystem</code>: full list</summary>

- **Mirror:** `_clip_lines`, `_descriptor_path`, `_interpreter`, `_links_into`, `read_file`
- **Add a differential test:** `_folder_inside`, `_is_skipped`, `_match_in_child`, `read_inside`, `search_files`
- **Cover:** `_search_candidates` (L543->L544, L543->L546, L546->exit, L546->L547, L553->L546, L553->L554, L554->L555, L554->L556, L557->L558, L557->L559); `find_files` (L589->L590, L589->L591, L598->L599, L598->L600; except WorkspaceEscapeError L588); `list_files` (L223->L224, L223->L225, L225->L226, L225->L227, L227->L228, L227->L233, L234->L235, L234->L247, L252->L253, L252->L254; except WorkspaceEscapeError L222); `not_found` (L163->L164, L168->L169); `write_file` (L616->L617, L619->L620, L621->L622; except WorkspaceEscapeError L614)
- **Dead-code candidates:** `read_file` L124 (L124->L125), `not_found` L163 (L163->L164), `_clip_lines` L190 (L190->L191), `list_files` L225 (L225->L226), `search_files` L336 (L336->L337), `_match_in_child` L402 (L402->L403), `_match_in_child` L413 (L413->L414), `_match_in_child` L454 (L454->L455), `_match_in_child` L477 (L477->L505), `_match_in_child` L489 (L489->L490), `_match_in_child` L501 (L501->L502), `_match_in_child` L508 (L508->L509), `_match_in_child` L514 (L514->L516), `_interpreter` L529 (L529->L530), `find_files` L589 (L589->L590), `find_files` L598 (L598->L599), `read_inside` L677 (L677->L678), `read_inside` L689 (L689->L690), `_descriptor_path` L701 (L701->L703), `_descriptor_path` L704 (L704->L705), `_descriptor_path` L704 (L704->L707)

</details>

### Batch 44: `tui.commands`

Effort: about 24 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `tui.commands` | 514 | 22 | 21 | 1 | 0/82 | 0/3 | 0 | 0 | 14 |

`tui.commands`:

- **Mirror:** `_changes`, `_clear`, `_config`, `_diff`, `_help`, `_mention_resumable_changes`, `_models`, `_quit`, `_resolve_model`, `_runtimes`, `_session_changes`, `_sessions`, `_status`, `_terminals`, `_thinking`, `_tier`, `_tools`, `_undo`, `command_help`, `dispatch`, `is_command`
- **Add a differential test:** `_next`
- **Dead-code candidates:** `_help` L101 (L101->L102), `_help` L101 (L101->L103), `_thinking` L109 (L109->L110), `_thinking` L117 (L117->L118), `_models` L152 (L152->L153), `_tier` L184 (L184->L185), `_tier` L204 (L204->L208), `_tier` L208 (L208->L212), `_tools` L223 (L223->L224), `_terminals` L250 (L250->L251), `_changes` L437 (L437->L438), `_changes` L446 (L446->L453), `_sessions` L461 (L461->L462), `_sessions` L461 (L461->L463)

### Batch 45: `tui.app`

Effort: about 24 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `tui.app` | 599 | 18 | 16 | 1 | 2/82 | 0/7 | 5 | 0 | 38 |

<details><summary><code>tui.app</code>: full list</summary>

- **Mirror:** `App.__init__`, `App._announce_stop`, `App._end_activity`, `App._read`, `App._render_answer`, `App._render_outcome`, `App._take_carried`, `App._turn`, `App._undo_note`, `App.offer`, `App.run`, `_report_restored_rules`, `_resolve`, `_resolve_resume`, `_store_for`, `run`
- **Add a differential test:** `App.follow_ups`
- **Map or declare abstracted:** `App._carried`, `App.activity`, `App.approval_gate`, `App.console`, `App.session`
- **Dead-code candidates:** `App.run` L122 (L122->L123), `App.run` L122 (L122->L124), `App.run` L124 (L124->L125), `App.run` L124 (L124->L126), `App.run` L126 (L126->L127), `App.run` L126 (L126->L131), `App.run` L127 (L127->L128), `App.run` L127 (L127->L129), `App._turn` L231 (L231->L235), `App._announce_stop` L289 (excluded from coverage by a pragma), `App._announce_stop` L289 (L289->L290), `App._render_answer` L297 (L297->L298), `App._render_answer` L302 (L302->L303), `App._undo_note` L327 (L327->L328), `App._render_outcome` L337 (L337->L338), `App._render_outcome` L358 (L358->L359), `App._render_outcome` L373 (L373->L374), `run` L414 (L414->L415), `run` L447 (L447->L452), `run` L449 (L449->L450), `run` L474 (L474->L484), `run` L484 (L484->L485), `run` L491 (L491->L492), `_report_restored_rules` L524 (L524->L527), `_report_restored_rules` L527 (L527->L528), `_resolve_resume` L540 (L540->L542), `_resolve_resume` L542 (L542->L543), `_resolve_resume` L542 (L542->L550), `_resolve` L567 (L567->L568), `_resolve` L567 (L567->L576), `_resolve` L568 (L568->L569), `_resolve` L568 (L568->L570), `_resolve` L570 (L570->L571), `_resolve` L570 (L570->L572), `_resolve` L584 (L584->L585), `_resolve` L584 (L584->L586), `_resolve` L588 (L588->L589), `_resolve` L588 (L588->L590)

</details>

### Batch 46: `logic.common.changes`

Effort: about 25 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.changes` | 693 | 40 | 22 | 4 | 69/96 | 0/8 | 4 | 9 | 5 |

<details><summary><code>logic.common.changes</code>: full list</summary>

- **Mirror:** `ChangeJournal.__bool__`, `ChangeJournal.__init__`, `ChangeJournal.__iter__`, `ChangeJournal.__len__`, `ChangeJournal._display`, `ChangeJournal._past_file_cap`, `ChangeJournal._past_file_cap_reason`, `ChangeJournal._too_large_reason`, `ChangeJournal.changes`, `ChangeJournal.clear`, `ChangeJournal.diff`, `ChangeJournal.paths`, `ChangeJournal.stats`, `ChangeJournal.workspace`, `FileChange._diff_lines`, `FileChange.diff`, `FileChange.is_text`, `FileChange.stats`, `RevertReport.complete`, `RevertReport.empty`, `_decode`, `_is_text`
- **Add a differential test:** `ChangeJournal._read`, `ChangeJournal._snapshot`, `ChangeJournal.observe`, `fingerprint`
- **Cover:** `ChangeJournal._revert_one` (L543->L544; except WorkspaceEscapeError L540, OSError L556); `ChangeJournal.record` (L421->L422); `_file_digest` (L671->L672; except Exception L676); `file_fingerprint` (except OSError L138); `track_changes` (L624->L625, L635->L636, L648->L652, L650->L651)
- **Map or declare abstracted:** `ChangeJournal._max_snapshot_bytes`, `ChangeJournal._max_tracked_files`, `ChangeJournal._workspace`, `FileChange.tool`
- **Lean-only fields to map or mark `py_model_only`:** `Journal.maxFiles`, `SChange.afterPrint`, `SChange.beforePrint`, `SChange.hasAfter`, `SChange.hasBefore`, `SChange.path`, `SChange.reason`, `SChange.restorable`, `SChange.size`
- **Dead-code candidates:** `ChangeJournal.observe` L383 (L383->L384), `ChangeJournal.record` L421 (L421->L422), `ChangeJournal._revert_one` L543 (L543->L544), `ChangeJournal._read` L587 (L587->L588), `track_changes` L648 (L648->L652)

</details>

### Batch 47: `logic.common.agent`

Effort: about 28 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.agent` | 1558 | 40 | 24 | 2 | 142/178 | 3/11 | 11 | 7 | 16 |

<details><summary><code>logic.common.agent</code>: full list</summary>

- **Mirror:** `AgentResult.complete`, `AgentStream.__init__`, `AgentStream.__iter__`, `AgentStream.collect`, `AgentStream.result`, `BaseAgent._adds_read_coverage`, `BaseAgent._cancelled`, `BaseAgent._emit`, `BaseAgent._is_one_line_read`, `BaseAgent._is_revert`, `BaseAgent._recover_text_tool_call`, `BaseAgent._shape_digest`, `BaseAgent.cancel_token`, `BaseAgent.executor`, `BaseAgent.has_tool`, `BaseAgent.instrument`, `BaseAgent.max_tool_rounds`, `BaseAgent.stage_rules`, `BaseAgent.stream`, `BaseAgent.system_prompt`, `BaseAgent.tool_names`, `BaseAgent.workspace`, `_add_usage`, `_window_bounded_handlers`
- **Add a differential test:** `BaseAgent._file_state`, `BaseAgent.repair_output`
- **Cover:** `BaseAgent._answer_without_tools` (except ContextBudgetError L1499); `BaseAgent._check_repeated_call` (L1184->L1187); `BaseAgent._is_new_evidence` (L1347->L1348); `BaseAgent._iterate` (L620->L625, L632->L638, L660->L661, L700->L703, L722->L727, L786->L788, L830->L836, L843->L848, L936->L946, L996->L997, L998->L999, L998->L1008, L1006->L1008, L1037->L1038, L1087->L1090; raise L661); `BaseAgent._repeat_key` (except TypeError L1221); `BaseAgent.run` (L519->L520); `_normalise_path` (L1533->L1534)
- **Map or declare abstracted:** `BaseAgent._budget`, `BaseAgent._cancel`, `BaseAgent._events`, `BaseAgent._executor`, `BaseAgent._max_empty_turn_nudges`, `BaseAgent._max_tool_rounds`, `BaseAgent._model`, `BaseAgent._tools_schema`, `BaseAgent._workspace`, `BaseAgent.forced_answer_notice`, `BaseAgent.keeps_a_stopped_reply`
- **Lean-only fields to map or mark `py_model_only`:** `Cfg.emptyChangeNudge`, `Cfg.malformedCounts`, `Cfg.maxNudges`, `Cfg.maxRounds`, `Cfg.stream`, `StageFacts.guarded`, `StageFacts.tools`
- **Dead-code candidates:** `_window_bounded_handlers` L299 (L299->L300), `AgentStream.collect` L368 (L368->L369), `AgentStream.collect` L368 (L368->L370), `BaseAgent.instrument` L508 (L508->L509), `BaseAgent.run` L519 (L519->L520), `BaseAgent._iterate` L632 (L632->L638), `BaseAgent._iterate` L786 (L786->L788), `BaseAgent._iterate` L996 (L996->L997), `BaseAgent._iterate` L998 (L998->L999), `BaseAgent._iterate` L998 (L998->L1008), `BaseAgent._check_repeated_call` L1184 (L1184->L1187), `BaseAgent._file_state` L1247 (L1247->L1248), `BaseAgent._file_state` L1256 (L1256->L1257), `BaseAgent._is_revert` L1285 (L1285->L1286), `BaseAgent._is_revert` L1301 (L1301->L1303), `_normalise_path` L1533 (L1533->L1534)

</details>

### Batch 48: `tui.render`

Effort: about 29 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `tui.render` | 921 | 25 | 25 | 0 | 0/112 | 0/0 | 0 | 0 | 16 |

`tui.render`:

- **Mirror:** `_abbreviate`, `_ago`, `_append_block`, `_argument_details`, `_context`, `_diff_title`, `_proposed_edit`, `_short_path`, `_tail_lines`, `_truncate`, `changes_summary`, `classification_line`, `denied_line`, `follow_ups_line`, `format_tokens`, `loopback_notice`, `outcome_panel`, `reasoning_transcript`, `revert_report`, `session_table`, `stage_header`, `status_line`, `tool_line`, `undo_note`, `verdict_panel`
- **Dead-code candidates:** `status_line` L173 (L173->L175), `status_line` L176 (L176->L177), `_proposed_edit` L253 (L253->L254), `_proposed_edit` L255 (L255->L256), `_proposed_edit` L262 (L262->L265), `tool_line` L305 (L305->L306), `tool_line` L305 (L305->L307), `reasoning_transcript` L411 (L411->L412), `reasoning_transcript` L413 (L413->L416), `_tail_lines` L429 (L429->L430), `_tail_lines` L437 (L437->L435), `_short_path` L464 (L464->L465), `verdict_panel` L561 (L561->L564), `undo_note` L651 (L651->L653), `session_table` L748 (L748->L749), `_ago` L793 (L793->L794)

### Batch 49: `logic.persistence`

Effort: about 32 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.persistence` | 851 | 52 | 30 | 7 | 36/54 | 5/14 | 30 | 0 | 4 |

<details><summary><code>logic.persistence</code>: full list</summary>

- **Mirror:** `FileSessionStore.__init__`, `FileSessionStore._files`, `FileSessionStore._note`, `FileSessionStore._path`, `FileSessionStore.latest`, `FileSessionStore.root`, `NullSessionStore.delete`, `NullSessionStore.latest`, `NullSessionStore.list`, `NullSessionStore.load`, `NullSessionStore.save`, `QueuedRequest.to_dict`, `SessionRecord.files_changed`, `SessionRecord.title`, `SessionRecord.to_dict`, `SessionRecord.total_tokens`, `SessionStore.delete`, `SessionStore.latest`, `SessionStore.list`, `SessionStore.load`, `SessionStore.save`, `TurnRecord.succeeded`, `_change_from_dict`, `_change_to_dict`, `_decode`, `_encode`, `_float`, `_list`, `_text`, `_trace_size`
- **Add a differential test:** `FileSessionStore._write_gitignore`, `FileSessionStore.delete`, `FileSessionStore.save`, `QueuedRequest.from_dict`, `TurnRecord.to_dict`, `new_session_id`, `same_session_file`
- **Cover:** `FileSessionStore._prune` (except OSError L625, OSError L630); `FileSessionStore._read` (L571->L574, L578->L579; except (OSError, ValueError, RecursionError) L576, (AttributeError, TypeError, ValueError, KeyError, IndexError, ArithmeticError, RecursionError) L595)
- **Map or declare abstracted:** `FileSessionStore._max_change_bytes`, `FileSessionStore._max_session_bytes`, `FileSessionStore._max_sessions`, `FileSessionStore._root`, `FileSessionStore.problems`, `QueuedRequest.queued_at`, `QueuedRequest.tier`, `SessionRecord.allowances`, `SessionRecord.allowances_seal`, `SessionRecord.base_url`, `SessionRecord.completion_tokens`, `SessionRecord.created_at`, `SessionRecord.model`, `SessionRecord.prompt_tokens`, `SessionRecord.provider`, `SessionRecord.queue`, `SessionRecord.summary`, `SessionRecord.tier`, `SessionRecord.updated_at`, `SessionRecord.verbatim`, `SessionRecord.workspace`, `TurnRecord.answer`, `TurnRecord.completion_tokens`, `TurnRecord.files_changed`, `TurnRecord.prompt`, `TurnRecord.prompt_tokens`, `TurnRecord.requirements`, `TurnRecord.route`, `TurnRecord.stop_reason`, `TurnRecord.tier`
- **Dead-code candidates:** `SessionRecord.title` L285 (L285->L283), `SessionRecord.files_changed` L297 (L297->L298), `FileSessionStore._read` L578 (L578->L579), `_change_from_dict` L704 (L704->L705)

</details>

### Batch 50: `logic.config`

Effort: about 33 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.config` | 957 | 35 | 22 | 5 | 81/144 | 2/25 | 0 | 0 | 14 |

`logic.config`:

- **Mirror:** `AutoSEConfig.describe_source`, `AutoSEConfig.keyless_addresses`, `AutoSEConfig.resolve_workspace_root`, `AutoSEConfig.with_inference`, `_address`, `_api_key_override`, `_bool`, `_check_key`, `_float`, `_is_workspace_file`, `_mapping`, `_optional_float`, `_optional_int`, `_other_workspaces`, `_prompt_override_warnings`, `_prompt_overrides`, `_read_yaml`, `_sandbox_settings`, `_section`, `_usable_key`, `config_search_paths`, `find_config_file`
- **Add a differential test:** `_from_document`, `_same_target`, `_withhold_key_from_workspace_address`, `_without_approval_grant`, `_workspace_inference`
- **Cover:** `_apply_environment` (L671->L672, L680->L681); `load_config` (L201->L202, L211->L212, L221->L222, L228->L229, L245->L251; raise L202); `save_workspace_context_limit` (L928->L929; raise L929, L945; except ValueError L945)
- **Dead-code candidates:** `config_search_paths` L156 (L156->L158), `load_config` L228 (L228->L229), `_withhold_key_from_workspace_address` L316 (L316->L317), `_read_yaml` L533 (excluded from coverage by a pragma), `_prompt_overrides` L626 (L626->L627), `_sandbox_settings` L690 (L690->L691), `_sandbox_settings` L699 (L699->L700), `_sandbox_settings` L708 (L708->L709), `_bool` L758 (L758->L760), `_bool` L760 (L760->L761), `_bool` L760 (L760->L762), `_mapping` L768 (L768->L769), `_optional_float` L776 (L776->L777), `save_workspace_context_limit` L928 (L928->L929)

### Batch 51: `logic.common.trace`

Effort: about 36 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.trace` | 723 | 39 | 29 | 5 | 37/104 | 0/3 | 20 | 2 | 15 |

<details><summary><code>logic.common.trace</code>: full list</summary>

- **Mirror:** `RunTrace.from_dict`, `RunTrace.has_steps`, `RunTrace.to_dict`, `TraceRecorder.__init__`, `TraceRecorder._approval_requested`, `TraceRecorder._cancelled`, `TraceRecorder._drain`, `TraceRecorder._finish`, `TraceRecorder._loopback`, `TraceRecorder._note`, `TraceRecorder._process_started`, `TraceRecorder._record`, `TraceRecorder._reset`, `TraceRecorder._round_usage`, `TraceRecorder._stage_finished`, `TraceRecorder._stage_started`, `TraceRecorder._tool_called`, `TraceRecorder._tool_completed`, `TraceRecorder._verdict`, `TraceRecorder._workflow_started`, `_Kept.__init__`, `_Kept.last`, `_field`, `_float`, `_int`, `_items`, `_mapping`, `_round_from`, `_step_from`
- **Add a differential test:** `TraceRecorder._approval_resolved`, `TraceRecorder.emit`, `TraceRecorder.finish`, `TraceRecorder.start`, `_compact`
- **Map or declare abstracted:** `RunTrace.dropped_after`, `RunTrace.finished_at`, `RunTrace.stages`, `RunTrace.started_at`, `TraceRecorder._asked`, `TraceRecorder._busy`, `TraceRecorder._calls`, `TraceRecorder._clock`, `TraceRecorder._deferred`, `TraceRecorder._handlers`, `TraceRecorder._ledger`, `TraceRecorder._lock`, `TraceRecorder._max_rounds`, `TraceRecorder._max_steps`, `TraceRecorder._rounds`, `TraceRecorder._stage`, `TraceRecorder._stage_times`, `TraceRecorder._stages`, `TraceRecorder._started_at`, `TraceRecorder._unmet`
- **Lean-only fields to map or mark `py_model_only`:** `Kept.tailCap`, `STrace.size`
- **Dead-code candidates:** `RunTrace.from_dict` L190 (L190->L191), `_Kept.last` L263 (L263->L264), `_Kept.last` L264 (L264->L263), `_Kept.last` L264 (L264->L265), `TraceRecorder.emit` L379 (L379->L383), `TraceRecorder._drain` L399 (L399->L400), `TraceRecorder._drain` L403 (L403->L405), `TraceRecorder._stage_started` L463 (L463->L465), `TraceRecorder._stage_started` L465 (L465->L469), `TraceRecorder._stage_started` L470 (L470->L472), `TraceRecorder._stage_finished` L477 (L477->L476), `TraceRecorder._tool_completed` L543 (L543->L544), `_compact` L624 (L624->L625), `_compact` L631 (L631->L633), `_step_from` L644 (L644->L645)

</details>

### Batch 52: `gui.server`

Effort: about 36 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `gui.server` | 773 | 42 | 33 | 4 | 35/110 | 6/33 | 4 | 2 | 27 |

<details><summary><code>gui.server</code>: full list</summary>

- **Mirror:** `Dashboard.__init__`, `Dashboard.url`, `DashboardHandler._allowances`, `DashboardHandler._approval`, `DashboardHandler._automation`, `DashboardHandler._bridge`, `DashboardHandler._clear`, `DashboardHandler._context`, `DashboardHandler._guarded`, `DashboardHandler._interrupt`, `DashboardHandler._model`, `DashboardHandler._plan`, `DashboardHandler._plan_review`, `DashboardHandler._processes`, `DashboardHandler._prompt`, `DashboardHandler._queue`, `DashboardHandler._read_body`, `DashboardHandler._reload`, `DashboardHandler._respond`, `DashboardHandler._send_json`, `DashboardHandler._session`, `DashboardHandler._stream_events`, `DashboardHandler._tier`, `DashboardHandler._write_frame`, `DashboardHandler.do_GET`, `DashboardHandler.do_POST`, `_dump`, `_first`, `_int_or_zero`, `_optional_str`, `_optional_url`, `_serves_every_interface`, `_session_of`
- **Add a differential test:** `Dashboard.allowed_hosts`, `DashboardHandler._host_allowed`, `DashboardHandler._undo`, `_turn_of`
- **Map or declare abstracted:** `Dashboard.bridge`, `Dashboard.stopping`, `Dashboard.verbose`, `DashboardHandler.close_connection`
- **Lean-only fields to map or mark `py_model_only`:** `Request.origin`, `Request.scheme`
- **Dead-code candidates:** `Dashboard.url` L126 (L126->L128), `DashboardHandler.do_POST` L253 (L253->L254), `DashboardHandler.do_POST` L257 (L257->L258), `DashboardHandler._queue` L273 (L273->L274), `DashboardHandler._queue` L273 (L273->L275), `DashboardHandler._approval` L287 (L287->L288), `DashboardHandler._approval` L287 (L287->L289), `DashboardHandler._plan` L298 (L298->L299), `DashboardHandler._plan` L298 (L298->L300), `DashboardHandler._allowances` L324 (L324->L325), `DashboardHandler._allowances` L327 (L327->L328), `DashboardHandler._model` L335 (L335->L336), `DashboardHandler._context` L404 (L404->L405), `DashboardHandler._context` L410 (L410->L412), `DashboardHandler._session` L443 (L443->L444), `DashboardHandler._session` L444 (L444->L445), `DashboardHandler._session` L444 (L444->L446), `DashboardHandler._session` L454 (L454->L455), `DashboardHandler._session` L458 (L458->L459), `DashboardHandler._stream_events` L496 (L496->L497), `DashboardHandler._stream_events` L496 (L496->L501), `DashboardHandler._read_body` L607 (L607->L608), `DashboardHandler._read_body` L614 (L614->L615), `DashboardHandler._read_body` L624 (L624->L625), `DashboardHandler._respond` L674 (L674->exit), `_serves_every_interface` L699 (L699->L700), `_turn_of` L762 (L762->L763)

</details>

### Batch 53: `logic.common.processes`

Effort: about 37 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.common.processes` | 1088 | 44 | 31 | 10 | 38/78 | 3/11 | 27 | 6 | 16 |

<details><summary><code>logic.common.processes</code>: full list</summary>

- **Mirror:** `BackgroundProcess.__init__`, `BackgroundProcess._alive`, `BackgroundProcess._group_exists`, `BackgroundProcess._signal`, `BackgroundProcess._wait`, `BackgroundProcess.alive`, `BackgroundProcess.await_end`, `BackgroundProcess.describe`, `BackgroundProcess.finish_stop`, `BackgroundProcess.line_count`, `BackgroundProcess.pid`, `BackgroundProcess.running`, `BackgroundProcess.sandboxed`, `BackgroundProcess.signal_stop`, `BackgroundProcess.status`, `BackgroundProcess.tail`, `BackgroundProcess.to_dict`, `ProcessManager.__init__`, `ProcessManager._close`, `ProcessManager._on_end`, `ProcessManager._on_exit`, `ProcessManager.get`, `ProcessManager.processes`, `ProcessManager.stop`, `_as_shown`, `_next_id`, `_sandboxed_members`, `_stop_together`, `_unfinished`, `stop_every_process`, `stop_managers`
- **Add a differential test:** `BackgroundProcess._append`, `BackgroundProcess._feed`, `BackgroundProcess._tell_end_if_owed`, `BackgroundProcess.launch`, `ProcessManager._emit`, `ProcessManager.clear`, `ProcessManager.running`, `ProcessManager.start`, `ProcessManager.started_by`, `ProcessManager.stop_all`
- **Map or declare abstracted:** `BackgroundProcess._argv`, `BackgroundProcess._breakable`, `BackgroundProcess._end_told`, `BackgroundProcess._job`, `BackgroundProcess._lock`, `BackgroundProcess._on_end`, `BackgroundProcess._pipe_may_close`, `BackgroundProcess._popen`, `BackgroundProcess._status`, `BackgroundProcess._stop_requested`, `BackgroundProcess.command`, `BackgroundProcess.cwd`, `BackgroundProcess.ended_at`, `BackgroundProcess.exit_code`, `BackgroundProcess.id`, `BackgroundProcess.origin`, `BackgroundProcess.shown_cwd`, `BackgroundProcess.shown_lines`, `BackgroundProcess.started_at`, `ProcessManager._closed`, `ProcessManager._events`, `ProcessManager._lock`, `ProcessManager._max_lines`, `ProcessManager._max_running`, `ProcessManager._origin`, `ProcessManager._processes`, `ProcessManager._stop_grace`
- **Lean-only fields to map or mark `py_model_only`:** `EndSt.told`, `Slice.cursor`, `Slice.lines`, `Slice.partial_`, `Slice.skipped`, `Slice.start`
- **Dead-code candidates:** `BackgroundProcess._group_exists` L283 (L283->L284), `BackgroundProcess._group_exists` L285 (L285->L286), `BackgroundProcess._group_exists` L286 (L286->L287), `BackgroundProcess._group_exists` L286 (L286->L288), `BackgroundProcess.describe` L305 (L305->L306), `BackgroundProcess.tail` L348 (L348->L349), `BackgroundProcess.launch` L362 (L362->L366), `BackgroundProcess._signal` L449 (L449->L450), `BackgroundProcess._signal` L451 (L451->L452), `BackgroundProcess._append` L543 (L543->L544), `BackgroundProcess._append` L550 (L550->L548), `_sandboxed_members` L777 (L777->L769), `_unfinished` L792 (L792->L793), `_unfinished` L794 (L794->L795), `_unfinished` L794 (L794->L796), `_as_shown` L815 (L815->L817)

</details>

### Batch 54: `tui.activity`

Effort: about 52 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `tui.activity` | 806 | 52 | 52 | 0 | 0/88 | 0/0 | 0 | 0 | 16 |

<details><summary><code>tui.activity</code>: full list</summary>

- **Mirror:** `ActivityIndicator.__init__`, `ActivityIndicator._append_thought`, `ActivityIndicator._flush_thought`, `ActivityIndicator._hint`, `ActivityIndicator._on_agent_cancelled`, `ActivityIndicator._on_agent_context_thrashing`, `ActivityIndicator._on_agent_nudged`, `ActivityIndicator._on_agent_reasoning`, `ActivityIndicator._on_agent_reasoning_delta`, `ActivityIndicator._on_agent_round_cap_reached`, `ActivityIndicator._on_agent_stalled`, `ActivityIndicator._on_approval_requested`, `ActivityIndicator._on_approval_resolved`, `ActivityIndicator._on_classification_finished`, `ActivityIndicator._on_classification_started`, `ActivityIndicator._on_context_window_changed`, `ActivityIndicator._on_history_dropped`, `ActivityIndicator._on_loopback`, `ActivityIndicator._on_process_started`, `ActivityIndicator._on_round_usage`, `ActivityIndicator._on_stage_finished`, `ActivityIndicator._on_stage_output_delta`, `ActivityIndicator._on_stage_retry`, `ActivityIndicator._on_stage_started`, `ActivityIndicator._on_stream_resent`, `ActivityIndicator._on_tool_call_malformed`, `ActivityIndicator._on_tool_call_repeated`, `ActivityIndicator._on_tool_called`, `ActivityIndicator._on_tool_completed`, `ActivityIndicator._on_validation_verdict`, `ActivityIndicator._on_workflow_started`, `ActivityIndicator._print_above`, `ActivityIndicator._queued_input`, `ActivityIndicator._resume`, `ActivityIndicator._thought_block`, `ActivityIndicator.begin_answer`, `ActivityIndicator.close_row`, `ActivityIndicator.cycle_thinking`, `ActivityIndicator.elapsed`, `ActivityIndicator.emit`, `ActivityIndicator.end_row`, `ActivityIndicator.ends_on_discarded`, `ActivityIndicator.finish_turn`, `ActivityIndicator.flush_notes`, `ActivityIndicator.note`, `ActivityIndicator.pump_keys`, `ActivityIndicator.start`, `ActivityIndicator.streamed`, `ActivityIndicator.take_typed`, `ActivityIndicator.thoughts`, `_clip_at_word`, `_describe_arguments`
- **Dead-code candidates:** `_clip_at_word` L79 (L79->L83), `_clip_at_word` L83 (L83->L91), `ActivityIndicator.streamed` L230 (L230->exit), `ActivityIndicator._on_stage_finished` L359 (L359->L361), `ActivityIndicator._on_tool_completed` L424 (L424->L425), `ActivityIndicator._on_stream_resent` L463 (L463->exit), `ActivityIndicator._on_tool_call_malformed` L490 (L490->L501), `ActivityIndicator.pump_keys` L618 (L618->L619), `ActivityIndicator.pump_keys` L630 (L630->L620), `ActivityIndicator._append_thought` L656 (L656->L657), `ActivityIndicator._thought_block` L702 (L702->L703), `ActivityIndicator._thought_block` L713 (L713->L716), `ActivityIndicator._hint` L735 (L735->L737), `_describe_arguments` L800 (L800->L801), `_describe_arguments` L802 (L802->L806), `_describe_arguments` L804 (L804->L802)

</details>

### Batch 55: `logic.workflows.staged`

Effort: about 59 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.workflows.staged` | 1798 | 81 | 53 | 7 | 118/206 | 3/23 | 10 | 0 | 9 |

<details><summary><code>logic.workflows.staged</code>: full list</summary>

- **Mirror:** `StagedWorkflow.__init__`, `StagedWorkflow._bounds_for`, `StagedWorkflow._build_agent`, `StagedWorkflow._call_stage`, `StagedWorkflow._check_cancelled`, `StagedWorkflow._check_time`, `StagedWorkflow._index_of`, `StagedWorkflow._judge`, `StagedWorkflow._out_of_time`, `StagedWorkflow._precedes`, `StagedWorkflow.run`, `StagedWorkflow.stages`, `StagedWorkflow.tier`, `WorkflowBounds.stage_attempts`, `WorkflowBounds.time_budget`, `WorkflowBounds.validation_iterations`, `_Clock.__init__`, `_Clock.elapsed`, `_Clock.exhausted`, `_Clock.remaining`, `_Emitter.__init__`, `_Emitter._emit`, `_Emitter.add_usage`, `_Emitter.loopback`, `_Emitter.plan_review_requested`, `_Emitter.plan_reviewed`, `_Emitter.stage_finished`, `_Emitter.stage_output`, `_Emitter.stage_repaired`, `_Emitter.stage_retry`, `_Emitter.stage_started`, `_Emitter.verdict`, `_Emitter.workflow_finished`, `_Emitter.workflow_started`, `_StageStop.__bool__`, `_StageStop.__init__`, `_StageStop.clear`, `_StageStop.reason`, `_StageStop.request`, `_as_sentence`, `_bound_reason`, `_cancellation_message`, `_keep_checks`, `_recorded_changes`, `_restore_checks`, `_revision_feedback`, `_track_changes`, `_track_commands`, `_unchecked_attempt`, `_what_was_kept`, `_with_unconfirmed`, `_words`, `_write_fresh`
- **Add a differential test:** `StagedWorkflow._adopt`, `StagedWorkflow._keep_ledger`, `StagedWorkflow._repair_format`, `StagedWorkflow._review_plan`, `StagedWorkflow._run_stage`, `StagedWorkflow._stage_prompt`, `WorkflowBounds.unlimited`
- **Cover:** `StagedWorkflow.stream` (L598->L699, L605->L610, L628->L629, L633->L639, L633->L643, L656->L661, L662->L663, L670->L679; raise L663; except RunCancelled L719, StageExecutionError L748); `_after_made` (L445->L446, L447->L448); `_asks_at` (L496->L497); `_changes_end` (L461->L462); `_object_ends` (L436->L437); `_plain_ends` (L420->L421); `_remove_scratch` (except Exception L1529)
- **Map or declare abstracted:** `StagedWorkflow._clock_source`, `StagedWorkflow._explicit_bounds`, `StagedWorkflow._pause`, `StagedWorkflow._tier`, `WorkflowBounds.max_format_retries`, `WorkflowBounds.max_tool_rounds`, `WorkflowBounds.max_validation_iterations`, `WorkflowBounds.time_budget_seconds`, `_StageStop._fired`, `_StageStop._parent`
- **Dead-code candidates:** `_Clock.remaining` L286 (L286->L287), `_Clock.remaining` L286 (L286->L288), `StagedWorkflow._review_plan` L787 (L787->L789), `StagedWorkflow._adopt` L1173 (L1173->L1177), `StagedWorkflow._precedes` L1253 (L1253->L1254), `_keep_checks` L1468 (L1468->L1469), `_keep_checks` L1470 (L1470->L1471), `_restore_checks` L1489 (L1489->L1490), `_track_commands` L1558 (L1558->L1559)

</details>

### Batch 56: `logic.session`

Effort: about 61 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.session` | 2151 | 99 | 57 | 17 | 116/174 | 8/22 | 30 | 6 | 7 |

<details><summary><code>logic.session</code>: full list</summary>

- **Mirror:** `Session.__init__`, `Session._allowances_file`, `Session._compress_history`, `Session._emit`, `Session._rebuild_model`, `Session._require_usable_context`, `Session._set_tier`, `Session.allowances`, `Session.available_models`, `Session.cancel_token`, `Session.classify`, `Session.clear_history`, `Session.context_floor`, `Session.dropped_allowances`, `Session.history`, `Session.implemented_tiers`, `Session.inference`, `Session.keyless_addresses`, `Session.last_changes`, `Session.memory`, `Session.model_info`, `Session.name`, `Session.processes`, `Session.queued`, `Session.refresh_api_key`, `Session.refresh_model_info`, `Session.rename`, `Session.request_stop`, `Session.review_changes_with`, `Session.review_plans_with`, `Session.reviews_plans`, `Session.run`, `Session.session_id`, `Session.stop_requested`, `Session.store`, `Session.tier`, `Session.usage`, `Session.window_matched`, `Session.workspace`, `SessionSetup.available_models`, `SessionSetup.is_ready`, `SessionSetup.runtime_for`, `SessionSetup.with_model`, `Turn.changed_anything`, `Turn.succeeded`, `TurnStream.__init__`, `TurnStream.__iter__`, `TurnStream.turn`, `_enumerate`, `_no_runtime_message`, `_one_line`, `_raise_it`, `_shared_offer_message`, `_usual_address`, `failure_message`, `setup_for_provider`, `shared_offer`
- **Add a differential test:** `Session._run`, `Session.approval_policy`, `Session.choose_tier`, `Session.clear_stop`, `Session.close`, `Session.context_limit`, `Session.from_setup`, `Session.keep_allowances`, `Session.keep_queue`, `Session.persist`, `Session.request_tier`, `Session.restore`, `Session.select_model`, `Session.snapshot`, `_configured_window`, `_unusable_reason`, `failure_stop_reason`
- **Cover:** `Session._loaded_window` (L1366->L1367, L1366->L1368; except Exception L1370); `Session.return_to_recorded_model` (L1151->L1152, L1179->L1180); `Session.stream` (L1654->L1658, L1660->L1664, L1669->L1671, L1669->L1672, L1672->L1673, L1672->L1689); `Session.use_provider` (L1079->L1080, L1089->L1090; except Exception L1093)
- **Map or declare abstracted:** `Session._allowance_file`, `Session._approval_gate`, `Session._approval_policy`, `Session._cancel`, `Session._chosen_window`, `Session._classifier`, `Session._configured_base_url`, `Session._configured_window`, `Session._created_at`, `Session._credentials`, `Session._dropped_allowances`, `Session._inference`, `Session._key_elsewhere`, `Session._keyless`, `Session._memory`, `Session._model_info`, `Session._plan_review`, `Session._processes`, `Session._prompt_overrides`, `Session._queued`, `Session._review_changes`, `Session._save_lock`, `Session._store`, `Session._tier`, `Session._trace`, `Session._tuning`, `Session._usage`, `Session._window_matched`, `Session._workspace`, `Session.auto_classify`
- **Lean-only fields to map or mark `py_model_only`:** `Recorded.interrupted`, `Recorded.recorded`, `Recorded.saved`, `Recorded.session`, `Sess.disk`, `Sess.named`
- **Dead-code candidates:** `SessionSetup.available_models` L202 (L202->L203), `SessionSetup.with_model` L214 (L214->L215), `Session.from_setup` L667 (L667->L668), `Session.match_loaded_window` L1343 (L1343->L1351), `Session._loaded_window` L1366 (L1366->L1367), `Session.refresh_model_info` L1404 (L1404->L1405), `Session._run` L1702 (L1702->L1703)

</details>

### Batch 57: `logic.automation`

Effort: about 75 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `logic.automation` | 1291 | 87 | 66 | 15 | 61/152 | 8/33 | 30 | 8 | 23 |

<details><summary><code>logic.automation</code>: full list</summary>

- **Mirror:** `AutomationStore.__init__`, `AutomationStore._after_check`, `AutomationStore._fresh`, `AutomationStore._schedule`, `AutomationStore._stamp`, `AutomationStore._watcher`, `AutomationStore.add_schedule`, `AutomationStore.delete_schedule`, `AutomationStore.delete_watcher`, `AutomationStore.path`, `AutomationStore.payload`, `AutomationStore.record_schedule_skipped`, `AutomationStore.record_watcher_skipped`, `AutomationStore.record_watcher_started`, `AutomationStore.schedule`, `AutomationStore.schedules`, `AutomationStore.summary`, `AutomationStore.trusted`, `AutomationStore.watcher`, `AutomationStore.watchers`, `AutomationStore.workspace_root`, `Cadence.describe`, `Cadence.next_after`, `Cadence.spec`, `CommandRunner.__call__`, `CommandTrust.allows`, `CommandTrust.trust`, `CronCadence._search`, `CronCadence.describe`, `CronCadence.next_after`, `CronCadence.spec`, `Due.__bool__`, `IntervalCadence.describe`, `IntervalCadence.spec`, `RememberedTrust.__init__`, `RememberedTrust.allows`, `RememberedTrust.trust`, `Schedule.cadence`, `Schedule.to_dict`, `TrustFile.__init__`, `TrustFile._read`, `TrustFile.allows`, `TrustFile.trust`, `WatchOutcome.to_dict`, `WatchTrigger.fires`, `Watcher.next_check_at`, `Watcher.to_dict`, `_collect`, `_command`, `_digest`, `_enabled`, `_interval`, `_list`, `_minutes`, `_new_id`, `_optional_float`, `_schedule_from`, `_schedule_record`, `_schedule_values`, `_text`, `_tier`, `_trigger`, `_watcher_from`, `_watcher_record`, `_watcher_values`, `parse_cadence`
- **Add a differential test:** `AutomationStore._load`, `AutomationStore._mark_unreadable`, `AutomationStore.add_watcher`, `AutomationStore.check_watcher`, `AutomationStore.due`, `AutomationStore.record_schedule_run`, `AutomationStore.update_schedule`, `AutomationStore.update_watcher`, `IntervalCadence.next_after`, `OnChange.fires`, `Schedule.refresh`, `Watcher.has_baseline`, `_cron_number`, `bound_output`, `run_watch_command`
- **Cover:** `CronCadence.parse` (L192->L193; raise L193); `_parse_cron_field` (L280->L281; raise L281)
- **Map or declare abstracted:** `AutomationStore._lock`, `AutomationStore._path`, `AutomationStore._root`, `AutomationStore._schedules`, `AutomationStore._seen`, `AutomationStore._trust`, `AutomationStore._unreadable`, `AutomationStore._watchers`, `AutomationStore.problems`, `CronCadence.expression`, `Schedule.every`, `Schedule.id`, `Schedule.last_outcome`, `Schedule.last_run_at`, `Schedule.last_session`, `Schedule.next_run_at`, `Schedule.prompt`, `Schedule.tier`, `Watcher.every_minutes`, `Watcher.id`, `Watcher.last_checked_at`, `Watcher.last_exit_code`, `Watcher.last_outcome`, `Watcher.last_output_digest`, `Watcher.last_session`, `Watcher.last_triggered_at`, `Watcher.pending_prompt`, `Watcher.prompt_template`, `Watcher.tier`, `Watcher.trigger`
- **Lean-only fields to map or mark `py_model_only`:** `Fields.enabled`, `Schedule.lastRun`, `Schedule.next`, `Watcher.digest`, `Watcher.enabled`, `Watcher.lastExit`, `Watcher.onFail`, `Watcher.pending`
- **Dead-code candidates:** `CronCadence.next_after` L228 (excluded from coverage by a pragma), `CronCadence.next_after` L228 (L228->L229), `CronCadence._search` L248 (L248->L241), `run_watch_command` L407 (L407->L408), `CommandTrust.allows` L463 (L463->exit), `CommandTrust.trust` L465 (L465->exit), `TrustFile.trust` L502 (L502->L503), `TrustFile._read` L513 (L513->L514), `Watcher.next_check_at` L602 (L602->L603), `AutomationStore.update_watcher` L885 (L885->L887), `AutomationStore.update_watcher` L894 (L894->L895), `AutomationStore._after_check` L993 (L993->L996), `AutomationStore._load` L1048 (L1048->L1049), `_text` L1109 (L1109->L1110), `_enabled` L1124 (L1124->L1125), `_minutes` L1130 (L1130->L1131), `_minutes` L1132 (L1132->L1133), `_minutes` L1134 (L1134->L1135), `_minutes` L1136 (L1136->L1137), `_minutes` L1138 (L1138->L1139), `_trigger` L1190 (L1190->L1191), `_schedule_from` L1237 (L1237->L1238), `_watcher_from` L1275 (L1275->L1276)

</details>

### Batch 58: `gui.bridge`

Effort: about 147 h

| Module | Lines | In-scope functions | To mirror | Mirrored, no differential test | Branch arcs taken | raise/except arms taken | Fields to map | Lean-only fields | Dead-code candidates |
|---|---|---|---|---|---|---|---|---|---|
| `gui.bridge` | 3078 | 124 | 67 | 50 | 31/414 | 7/136 | 43 | 12 | 72 |

<details><summary><code>gui.bridge</code>: full list</summary>

- **Mirror:** `BridgeError.__init__`, `SessionBridge._add_schedule`, `SessionBridge._add_watcher`, `SessionBridge._automation_store`, `SessionBridge._broadcast_state`, `SessionBridge._check_now`, `SessionBridge._default_payload`, `SessionBridge._default_window`, `SessionBridge._delete_schedule`, `SessionBridge._delete_watcher`, `SessionBridge._deny_pending`, `SessionBridge._keep_allowances`, `SessionBridge._live_payload`, `SessionBridge._offer_payload`, `SessionBridge._on_default_provider`, `SessionBridge._on_event`, `SessionBridge._process`, `SessionBridge._publish`, `SessionBridge._publish_for`, `SessionBridge._registered`, `SessionBridge._resolve`, `SessionBridge._retry_if_idle`, `SessionBridge._return_to_record`, `SessionBridge._revoke_workspace_allowance`, `SessionBridge._run_now`, `SessionBridge._target`, `SessionBridge._update_schedule`, `SessionBridge._update_watcher`, `SessionBridge._workspace_allowances_payload`, `SessionBridge._workspace_rules`, `SessionBridge.automation`, `SessionBridge.automation_action`, `SessionBridge.doctor`, `SessionBridge.files`, `SessionBridge.is_running`, `SessionBridge.processes`, `SessionBridge.publish_automation`, `SessionBridge.rename_session`, `SessionBridge.resolve_plan`, `SessionBridge.sessions`, `SessionBridge.set_plan_review`, `SessionBridge.shutdown`, `SessionBridge.snapshot`, `SessionBridge.start_automation`, `SessionBridge.subscribe`, `SessionBridge.unsubscribe`, `_BridgePlanGate.__init__`, `_Bus.__init__`, `_Bus.unsubscribe`, `_Live.__init__`, `_Live._note_strip`, `_Live.id`, `_Live.mark`, `_Live.queue_payload`, `_Live.strip_payload`, `_Pending.__init__`, `_Pending.payload`, `_PlanPending.__init__`, `_PlanPending.payload`, `_Subscriber.__init__`, `_allowances_payload`, `_apply_overrides`, `_context_payload`, `_id_of`, `_remote_host`, `_setup_with_window`, `dashboard_review_changes`
- **Add a differential test:** `SessionBridge.__init__`, `SessionBridge._add_workspace_allowance`, `SessionBridge._adopt_key`, `SessionBridge._ask`, `SessionBridge._make_room_for_unattended`, `SessionBridge._open_on_file`, `SessionBridge._open_session`, `SessionBridge._pick_up_keys`, `SessionBridge._require_desk_room`, `SessionBridge._require_nothing_running`, `SessionBridge._review_plan`, `SessionBridge._rules_for`, `SessionBridge._start_for_person`, `SessionBridge._start_queued`, `SessionBridge._work`, `SessionBridge.add_allowance`, `SessionBridge.ask_for_process`, `SessionBridge.changes`, `SessionBridge.clear_history`, `SessionBridge.close_session`, `SessionBridge.connect`, `SessionBridge.delete_session`, `SessionBridge.file_text`, `SessionBridge.focus`, `SessionBridge.interrupt`, `SessionBridge.new_session`, `SessionBridge.process_action`, `SessionBridge.providers`, `SessionBridge.queue_action`, `SessionBridge.reload`, `SessionBridge.request_tier`, `SessionBridge.resolve_approval`, `SessionBridge.resume`, `SessionBridge.revoke_allowance`, `SessionBridge.save_context_default`, `SessionBridge.set_context_window`, `SessionBridge.set_yolo`, `SessionBridge.start_process`, `SessionBridge.start_unattended`, `SessionBridge.steps`, `SessionBridge.submit`, `SessionBridge.undo`, `SessionBridge.undo_file`, `_BridgePlanGate.review`, `_Bus.publish`, `_Bus.sequence`, `_Live.reset_turn`, `_keep_queue`, `_require_scope`, `_restore_queue`
- **Cover:** `SessionBridge._require_idle` (L2875->exit, L2875->L2876; raise L2876); `SessionBridge.delete_key` (L1944->L1946; except ConfigurationError L1951); `SessionBridge.save_key` (raise L1929; except ConfigurationError L1929); `SessionBridge.select_model` (L1842->L1852, L1842->L1853, L1866->L1867, L1866->L1868, L1868->L1869, L1868->L1870; raise L1856; except AutoSEError L1856); `SessionBridge.set_default` (L1977->L1978, L1991->L1994, L2021->L2022; raise L1978, L1994, L2004; except OSError L2004); `_Bus.subscribe` (L280->L281; raise L281; except queue.Full L289)
- **Map or declare abstracted:** `SessionBridge._approval_timeout`, `SessionBridge._automation`, `SessionBridge._bus`, `SessionBridge._clock`, `SessionBridge._config`, `SessionBridge._config_path`, `SessionBridge._credentials`, `SessionBridge._default_key`, `SessionBridge._default_key_at`, `SessionBridge._default_tier`, `SessionBridge._environment_key_for`, `SessionBridge._lock`, `SessionBridge._problem`, `SessionBridge._runner`, `SessionBridge._setup`, `SessionBridge._store`, `SessionBridge._yolo`, `_BridgePlanGate._ask`, `_Bus._history`, `_Bus._lock`, `_Bus._sequence`, `_Bus._subscribers`, `_Live.answer`, `_Live.context_pct`, `_Live.current`, `_Live.events`, `_Live.lane`, `_Live.models`, `_Live.notice`, `_Live.opened_at`, `_Live.origin`, `_Live.plan_pending`, `_Live.queue_held`, `_Live.queue_reopened`, `_Live.requirement_counts`, `_Live.review_plans`, `_Live.session`, `_Live.stage`, `_Live.stage_names`, `_Live.title`, `_Pending.answered`, `_Pending.created_at`, `_Pending.request`
- **Lean-only fields to map or mark `py_model_only`:** `Live.id`, `Live.plan`, `Live.stopped`, `Pending.req`, `Live.sess`, `Desk.ready`, `Live.id`, `Live.queued`, `Live.id`, `Live.model`, `Live.held`, `Live.started`
- **Dead-code candidates:** `_Bus.subscribe` L280 (L280->L281), `_Bus.subscribe` L288 (excluded from coverage by a pragma), `_Bus.unsubscribe` L295 (L295->exit), `_Live.mark` L443 (L443->L444), `_Live._note_strip` L483 (L483->exit), `SessionBridge._resolve` L610 (L610->L613), `SessionBridge._resolve` L622 (L622->L623), `SessionBridge._open_session` L650 (excluded from coverage by a pragma), `SessionBridge._open_session` L650 (L650->L651), `SessionBridge.connect` L780 (L780->L781), `SessionBridge.connect` L782 (L782->L783), `SessionBridge.connect` L824 (L824->L830), `SessionBridge.connect` L833 (L833->L834), `SessionBridge.connect` L835 (L835->L836), `SessionBridge.connect` L835 (L835->L839), `SessionBridge.connect` L840 (L840->L845), `SessionBridge.connect` L841 (L841->L842), `SessionBridge.new_session` L875 (L875->L876), `SessionBridge.new_session` L878 (L878->L879), `SessionBridge.resume` L899 (L899->L900), `SessionBridge.resume` L904 (L904->L905), `SessionBridge.resume` L907 (L907->L908), `SessionBridge.resume` L910 (L910->L911), `SessionBridge.focus` L918 (L918->L919), `SessionBridge.close_session` L940 (L940->L941), `SessionBridge.delete_session` L1008 (L1008->L1009), `SessionBridge.steps` L1309 (L1309->L1310), `SessionBridge.file_text` L1325 (L1325->L1326), `SessionBridge.file_text` L1325 (L1325->L1327), `SessionBridge.submit` L1368 (L1368->L1369), `SessionBridge.resolve_approval` L1480 (L1480->L1485), `SessionBridge.resolve_approval` L1489 (L1489->L1490), `SessionBridge.resolve_plan` L1574 (L1574->L1575), `SessionBridge.set_yolo` L1610 (L1610->L1611), `SessionBridge.set_yolo` L1613 (L1613->L1612), `SessionBridge.set_yolo` L1619 (L1619->L1620), `SessionBridge._review_plan` L1631 (L1631->L1633), `SessionBridge._review_plan` L1639 (L1639->L1640), `SessionBridge._review_plan` L1640 (L1640->L1639), `SessionBridge._review_plan` L1640 (L1640->L1641), `SessionBridge._review_plan` L1645 (L1645->L1649), `SessionBridge._review_plan` L1647 (L1647->L1649), `SessionBridge.select_model` L1866 (L1866->L1868), `SessionBridge.select_model` L1868 (L1868->L1869), `SessionBridge.select_model` L1868 (L1868->L1870), `SessionBridge.set_default` L1977 (L1977->L1978), `SessionBridge.set_default` L2021 (L2021->L2022), `SessionBridge._offer_payload` L2032 (L2032->L2034), `SessionBridge._registered` L2043 (L2043->L2044), `SessionBridge.request_tier` L2228 (L2228->L2229), `SessionBridge.request_tier` L2231 (L2231->L2232), `SessionBridge.start_unattended` L2397 (L2397->L2398), `SessionBridge.start_unattended` L2406 (L2406->L2407), `SessionBridge._make_room_for_unattended` L2428 (L2428->L2429), `SessionBridge.process_action` L2496 (L2496->L2504), `SessionBridge._work` L2595 (L2595->L2639), `SessionBridge._work` L2621 (L2621->L2630), `SessionBridge._work` L2660 (L2660->L2662), `SessionBridge.queue_action` L2706 (L2706->L2707), `SessionBridge.queue_action` L2708 (L2708->L2709), `SessionBridge.queue_action` L2714 (L2714->L2719), `SessionBridge.queue_action` L2716 (L2716->L2720), `SessionBridge._ask` L2738 (L2738->L2741), `SessionBridge._ask` L2778 (L2778->L2780), `SessionBridge._ask` L2786 (L2786->L2789), `SessionBridge._deny_pending` L2807 (L2807->L2808), `SessionBridge._deny_pending` L2811 (L2811->L2813), `SessionBridge._on_event` L2843 (L2843->exit), `_apply_overrides` L2944 (L2944->L2946), `_setup_with_window` L2999 (L2999->L3000), `_setup_with_window` L3002 (L3002->L3007), `_id_of` L3076 (L3076->L3077)

</details>

