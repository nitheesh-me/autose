/-
DR-030: Every Cap Is Unlimited by Default, and the User Holds the Stop.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-030.toml`, with their reasons:
* DR-030.c14: Browser UI state rendering.
* DR-030.c18 (stated as written, `stuckModelLoops`, and refuted by c20, `stuck_loop_superseded`): Superseded by the 2026-12-11 amendment (#130): an empty turn or a malformed ledger five times in a row for the same reason now fails the stage (DR-030.c20), and what still loops is a model whose failures keep changing reason (DR-030.c22). The old behaviour is kept as the untagged AutoSE.Pipeline.Runner.malformed_ledger_loops_until_stopped_before and empty_turns_loop_until_stopped_before.
* DR-030.c19: Browser-side state in gui/static/app.js (`stopsRequested`, `stopPending`, `requestStop`, `renderCardStop`); tested in node by tests/model/test_findings_dashboard.py (Dashboard-13, fixed by #131).
* DR-030.c23: Timing: the runner model (runStageFrom) has no clock. The schedule is _retry_pause, mirrored by the untagged AutoSE.Pipeline.Runner.retryPause and pause_after_first_retry with a differential test; that both retry paths take it is tested in tests/test_limits.py (test_a_stage_refused_the_same_way_five_times_in_a_row_fails, test_an_empty_turn_every_time_stops_after_five_and_is_paced, test_the_first_format_retry_is_not_delayed, test_a_configured_retry_cap_applies_exactly_and_alone, test_an_attempt_cut_off_by_a_configured_round_cap_is_not_counted).
-/
import AutoSEModel.Pipeline.Messages
import AutoSEModel.Pipeline.Runner
import AutoSEModel.Pipeline.Wait
import AutoSEModel.Session.Limits
import AutoSEModel.Session.Store
import AutoSEModel.Staged
import AutoSEModel.Tools
import AutoSEModel.Tools.SearchBound
import AutoSEModel.DR.DR030Py

namespace AutoSE.DR.DR_030

/-- "a config file writes `-1`, which normalises to `None` internally, which is what enforcing code branches on. Any negative value reads the same way" (DR-030.c1) -/
def c1 : Prop := type_of% @AutoSE.Session.Limits.negative_is_none

/-- "`counted(limit)` gives a loop that either stops at a count or never stops" (DR-030.c2) -/
def c2 : Prop := type_of% @AutoSE.Session.Limits.counted_stops_or_never

/-- "`describe_limit` renders a cap for a person as a number or as the word "unlimited", so no user-facing string ever prints `-1`." (DR-030.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.Limits.describe_never_minus_one

/-- "Zero is treated as unlimited for a *duration* (a budget of no seconds is not a budget, it is a run that could never start) and clamped up to the minimum for a *count*" (DR-030.c4) -/
def c4 : Prop := type_of% @AutoSE.Session.Limits.zero_duration_unlimited_zero_count_clamped

/-- "`max_tool_rounds`, `max_validation_iterations`, `max_format_retries` and `time_budget_seconds` are `-1` for every tier." (DR-030.c5) -/
def c5 : Prop := type_of% @AutoSE.Session.Limits.tiers_unlimited_by_default

/-- "`max_edits_per_call` and the classifier's `max_output_tokens` accept `-1` and keep small defaults, since they refuse work rather than end it." (DR-030.c6) -/
def c6 : Prop := type_of% @AutoSE.Session.Limits.refusing_caps_small_but_liftable

/-- "The context budget (DR-010/DR-022), tool-output bounding (DR-011), session memory (DR-004) and `command_timeout_seconds` are unchanged, and each accepts `-1` for a repo that knows better." (DR-030.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.configured_timeout_holds

/-- "A session owns one for its lifetime and clears it at the start of every turn." (DR-030.c8) -/
def c8 : Prop := type_of% @AutoSE.Session.Limits.cleared_at_every_turn

/-- "The agent loop checks it before each round and between tool calls; the staged runner checks it between stages and between stage attempts." (DR-030.c9) -/
def c9 : Prop := type_of% @AutoSE.Staged.cancel_at_boundary

/-- "Stopping unwinds through `logic.errors.RunCancelled` and produces a `stop_reason` of `"cancelled"` carrying the partial answer, the artifacts each finished stage wrote, the changed-file list, and the change journal `/undo` reverts from (DR-024)." (DR-030.c10) -/
def c10 : Prop := type_of% @AutoSE.Staged.spark_stopped_is_cancelled

/-- "Per DR-009 it is **not** a success — `succeeded` stays false and the JSON adapter still exits non-zero" (DR-030.c11) -/
def c11 : Prop := type_of% @AutoSE.Staged.stopped_run_never_completes

/-- "the first `ctrl-c` asks the session to stop and renders the partial outcome; a second aborts as before." (DR-030.c12) -/
def c12 : Prop := type_of% @AutoSE.Session.Limits.first_asks_second_aborts

/-- "`SIGINT` asks the turn to stop, so a piped run still emits a well-formed `result` line a script can act on." (DR-030.c13) -/
def c13 : Prop := type_of% @AutoSE.Session.Limits.sigint_still_emits_result

/-- "Session memory's two counts, `max_history_exchanges` and `max_summary_chars`, are the exception: their minimum is zero, since a session that remembers no exchange still works, and only leaving them unset picks the default." (DR-030.c15) -/
def c15 : Prop := type_of% @AutoSE.Session.Store.zero_session_memory_keeps_nothing

/-- "once more before it reports a run as completed; `spark` checks it before it reports how its run ended. A run the person stopped is never reported as completed" (DR-030.c16) -/
def c16 : Prop := type_of% @AutoSE.Staged.stopped_run_never_completes

/-- "The classifier's `max_history_messages` is a third such count: `0` sends no history at all, since a classification needs only the request, and `-1` sends the whole history." (DR-030.c17) -/
def c17 : Prop := type_of% @AutoSE.Session.Limits.classifier_history_follows_setting

/-- "With `max_format_retries` unset, a stage whose attempt fails for the same reason five times in a row fails as a typed stage failure (DR-009)" (DR-030.c20) -/
def c20 : Prop := type_of% @AutoSE.Pipeline.Runner.same_failure_stops_stage

/-- "Two failures have the same reason when the complaint is the same once case is ignored, runs of whitespace count as one space and whitespace at either end is dropped, or when both name the same missing section." (DR-030.c21) -/
def c21 : Prop := type_of% @AutoSE.Pipeline.Runner.same_reason_when

/-- "A model whose failures change reason from one attempt to the next is not stopped: it still loops until someone stops it." (DR-030.c22) -/
def c22 : Prop := type_of% @AutoSE.Pipeline.Runner.changing_refusals_loop_until_stopped

/-- "a stop during the wait ends the run without waiting it out" (DR-030.c24) -/
def c24 : Prop := type_of% @AutoSE.Pipeline.Wait.wait_cut_short_by_stop

/-- "A configured `max_format_retries` allows the same number of attempts and gives the same message as before, and the same-reason stop does not apply to it." (DR-030.c25) -/
def c25 : Prop := type_of% @AutoSE.Pipeline.Runner.configured_cap_unchanged

/-- "and the message names the reason" (DR-030.c26) -/
def c26 : Prop := type_of% @AutoSE.Pipeline.Messages.stuck_names_reason

/-- "An attempt fails when its reply is refused or when it ends incomplete, as an empty turn does." (DR-030.c27) -/
def c27 : Prop := type_of% @AutoSE.Pipeline.Runner.same_failure_stops_stage

/-- "An attempt cut off by a configured `max_tool_rounds` is not counted, since it may still be making progress, and the count starts again after it." (DR-030.c28) -/
def c28 : Prop := type_of% @AutoSE.Pipeline.Runner.round_capped_not_counted

/-- "What varies with the model's output in a complaint does not count: two complaints of the same kind have the same reason whatever they quote, when the kind is a malformed ledger line, a duplicate requirement ID or changed requirement IDs; two that an artifact is over the size limit have the same reason when they name the same artifact, whatever its length; and two that refuse a requirement's status have the same reason when they name the same requirement and the same allowed statuses, whatever status they quote." (DR-030.c29) -/
def c29 : Prop := type_of% @AutoSE.Pipeline.Runner.quoted_text_does_not_count

/-- "Like the shell's timeout, these limits bound a wait that a stop cannot cut short: a stop asked for while a search matches is seen within 60 s." (DR-030.c901) -/
def c901 : Prop := type_of% @AutoSE.Tools.SearchBound.search_bounded

/-- "A configured cap holds against the model's arguments: the executor refuses, before the approval gate, any argument a tool's schema does not offer, so a call cannot set `run_command`'s `timeout`, `edit_file`'s `max_edits_per_call`, `read_file`'s `max_chars` or `process_output`'s `wait` for itself." (DR-030.c910) -/
def c910 : Prop := type_of% @AutoSE.Tools.unoffered_arguments_refused

open AutoSE.Pipeline.Runner in
/-- "A genuinely stuck model — one that returns an empty turn or a malformed ledger forever —
now loops until someone stops it, where before it failed on its own." (DR-030.c18, as written;
superseded by the #130 amendment, DR-030.c20): attempts that keep failing for one reason never
fail the stage. -/
def stuckModelLoops : Prop :=
  ∀ (rescope : Bool) (m : Mem) (r : Reason) (xs : List AttemptObs),
    (∀ a ∈ xs, FailsFor rescope m r a) → runStage none rescope m 0 xs ≠ .failed

open AutoSE.Pipeline.Runner in
/-- DR-030.c18 as written and DR-030.c20 cannot both hold: five turns that end incomplete fail
the stage. -/
theorem stuck_loop_superseded : ¬ (stuckModelLoops ∧ c20) := by
  rintro ⟨h18, h20⟩
  let xs : List AttemptObs := List.replicate sameFailureLimit ⟨false, .incomplete 0⟩
  have hall : ∀ a ∈ xs, FailsFor false {} (none, 0) a := by
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    exact .incomplete 0
  have hf := (h20 false {} (none, 0) 0 xs [] hall).1 (by simp [xs])
  simp only [List.append_nil] at hf
  exact h18 false {} (none, 0) xs hall hf

/-- "It now matches in a child process, which is killed after `SEARCH_STALL_SECONDS` (5 s) without
progress, or after `SEARCH_TIMEOUT_SECONDS` (60 s) in all." (DR-030.c30) -/
def c30 : Prop := type_of% @search_killed_after_its_limits

/-- DR-030 decides: every cap that ends work is unlimited by default in every tier (`-1`, or any
negative, means no cap and is shown as "unlimited"; zero is no cap for a duration and the minimum
for a count, session memory and classifier history excepted), caps that refuse work keep small
liftable defaults, and a configured cap holds against the model's arguments; the person holds the
stop: one per session, checked between rounds, tool calls, stages and attempts and within bounded
waits, reached by ctrl-c or SIGINT, ending the run as `cancelled` and never as a success; and with
no format-retry cap, a stage failing for the same reason five times in a row fails, naming the
reason, while changing reasons loop until stopped. -/
def spec : Prop := (c1 ∧ c2 ∧ c3 ∧ c4 ∧ c15 ∧ c17) ∧ (c5 ∧ c6 ∧ c7 ∧ c910) ∧ (c8 ∧ c9 ∧ c10 ∧ c11 ∧ c16 ∧ c12 ∧ c13 ∧ c24 ∧ c901) ∧ (c20 ∧ c21 ∧ c22 ∧ c25 ∧ c26 ∧ c27 ∧ c28 ∧ c29) ∧ c30

/-- **DR-030**, the headline. -/
@[dr_claim "DR-030"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Session.Limits.negative_is_none, @AutoSE.Session.Limits.counted_stops_or_never, @AutoSE.Session.Limits.describe_never_minus_one, @AutoSE.Session.Limits.zero_duration_unlimited_zero_count_clamped, @AutoSE.Session.Store.zero_session_memory_keeps_nothing, @AutoSE.Session.Limits.classifier_history_follows_setting⟩, ⟨@AutoSE.Session.Limits.tiers_unlimited_by_default, @AutoSE.Session.Limits.refusing_caps_small_but_liftable, @AutoSE.Tools.configured_timeout_holds, @AutoSE.Tools.unoffered_arguments_refused⟩, ⟨@AutoSE.Session.Limits.cleared_at_every_turn, @AutoSE.Staged.cancel_at_boundary, @AutoSE.Staged.spark_stopped_is_cancelled, @AutoSE.Staged.stopped_run_never_completes, @AutoSE.Staged.stopped_run_never_completes, @AutoSE.Session.Limits.first_asks_second_aborts, @AutoSE.Session.Limits.sigint_still_emits_result, @AutoSE.Pipeline.Wait.wait_cut_short_by_stop, @AutoSE.Tools.SearchBound.search_bounded⟩, ⟨@AutoSE.Pipeline.Runner.same_failure_stops_stage, @AutoSE.Pipeline.Runner.same_reason_when, @AutoSE.Pipeline.Runner.changing_refusals_loop_until_stopped, @AutoSE.Pipeline.Runner.configured_cap_unchanged, @AutoSE.Pipeline.Messages.stuck_names_reason, @AutoSE.Pipeline.Runner.same_failure_stops_stage, @AutoSE.Pipeline.Runner.round_capped_not_counted, @AutoSE.Pipeline.Runner.quoted_text_does_not_count⟩, search_killed_after_its_limits⟩

end AutoSE.DR.DR_030

