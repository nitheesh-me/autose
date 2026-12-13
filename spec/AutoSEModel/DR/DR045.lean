/-
DR-045: A Person Can Review the Plan Before Anything Is Changed.

DR-045.c15 is refuted (#207): stated below as `c15`, its negation proved from the witness, and
the headline proved without it as `holds_except`.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-045.toml`, with their reasons:
* DR-045.c11: Browser-side rendering in gui/static/app.js (`planNode`, `planWaitNote`) and palette.js; tested in tests/test_gui.py.
* DR-045.c13: Browser-side rendering in gui/static/app.js (`planNode`, `planWaitNote`) and palette.js; tested in tests/test_gui.py.
* DR-045.c18: Browser labels and message text: the bridge's `dashboard_review_changes` against gui/static (index.html, app.js, diff.js); tested in tests/test_gui.py and tests/model/test_findings_dashboard.py.
-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Messages
import AutoSEModel.Pipeline.Review

namespace AutoSE.DR.DR_045

/-- "after the Plan stage succeeds, the staged runner asks it, showing the plan with its ledger." (DR-045.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Runner.review_after_plan

/-- "**revise** with feedback — Plan runs again with the reviewer's words;" (DR-045.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Runner.revise_replans

/-- "**edit** with a replacement plan — adopted through the same checks as the model's own plan; if it fails them (no valid ledger, say) the reviewer is asked again with the reason;" (DR-045.c3) -/
def c3 : Prop := type_of% @AutoSE.Pipeline.Runner.edit_checked

/-- "**stop** — the run ends as a stop does (DR-030), with nothing changed." (DR-045.c4) -/
def c4 : Prop := type_of% @AutoSE.Pipeline.Runner.stop_at_review_tells_what_changed

/-- "With no gate attached — the default for the terminal, the JSON adapter and evaluation harnesses — nothing waits and behaviour is unchanged." (DR-045.c5) -/
def c5 : Prop := type_of% @AutoSE.Pipeline.Runner.no_gate_no_wait

/-- "A plan the person edited, or asked to have rewritten, may add or remove requirements: the ledger from before is not a contract they made. A re-plan the validator asks for still keeps the IDs." (DR-045.c6) -/
def c6 : Prop := type_of% @AutoSE.Pipeline.Runner.scope_rules

/-- "A plan waits without a timeout, unlike an approval: nothing has been changed, so waiting costs nothing, and Stop ends the wait." (DR-045.c7) -/
def c7 : Prop := type_of% @AutoSE.Pipeline.Facts.plan_waits_until_answer_or_stop

/-- "Review is off by default and per session" (DR-045.c8) -/
def c8 : Prop := type_of% @AutoSE.Pipeline.Facts.review_off_by_default

/-- "A refused edit comes back with the parser's reason, and the plan is unchanged." (DR-045.c9) -/
def c9 : Prop := type_of% @AutoSE.Pipeline.Runner.refused_edit_unchanged

/-- "A stop at that review ends the run with the message any other stop gives (DR-030)." (DR-045.c10) -/
def c10 : Prop := type_of% @AutoSE.Pipeline.Runner.stop_message_names_changes

/-- "Files a shell command changed are not tracked, so once Execute has run a stop at that review never says nothing has changed, even when no file is listed." (DR-045.c12) -/
def c12 : Prop := type_of% @AutoSE.Pipeline.Runner.after_execute_never_nothing_changed

/-- "A re-plan Validate asks for (DR-003) is reviewed too" (DR-045.c14) -/
def c14 : Prop := type_of% @AutoSE.Pipeline.Runner.replan_reviewed

/-- "How to review or revert them is said in the words of the Adapter that shows the message." (DR-045.c16) -/
def c16 : Prop := type_of% @AutoSE.Pipeline.Messages.review_in_adapter_words

/-- "The terminal names `/diff` and `/undo` (DR-024)." (DR-045.c17) -/
def c17 : Prop := type_of% @AutoSE.Pipeline.Messages.terminal_names_diff_and_undo

/-- "It does not name the session bar's Changes button, whose label is hidden on a narrow screen." (DR-045.c19) -/
def c19 : Prop := type_of% @AutoSE.Pipeline.Messages.dashboard_never_names_changes_button

/-- "A stop's message keeps the words of the Adapter it ran under, even when another Adapter shows the stored run later, and the JSON adapter keeps the terminal's words." (DR-045.c20) -/
def c20 : Prop := type_of% @AutoSE.Pipeline.Messages.stop_keeps_its_adapter_words

/-- ""Undo these changes" is named only when undo could put back one of the stopped run's changes, which makes that run the one the button reverts (DR-024, #102)." (DR-045.c21) -/
def c21 : Prop := type_of% @AutoSE.Pipeline.Messages.undo_named_only_when_restorable

/-- "When AutoSE kept no copy of any of the run's changes, the message names no control and says why they cannot be reviewed or undone there." (DR-045.c22) -/
def c22 : Prop := type_of% @AutoSE.Pipeline.Messages.no_copy_names_no_control

/-- "That message names the files already changed and how to review or revert them." (DR-045.c15):
a stop's message on the dashboard that names files also says how to review or revert them. -/
def c15 : Prop :=
  ∀ (stage reason : String) (arts files : List String) (j : Session.Journal.Journal),
    files ≠ [] → ∃ w, Pipeline.Messages.Seg.review w ∈ Pipeline.Messages.cancellationMessage stage
      arts files reason (Pipeline.Messages.reviewWords (Pipeline.Messages.sessionReview true) j.changes)

/-- c15 fails: a file written and written back is named, with no word on reviewing it (#207). -/
theorem c15_refuted : ¬ c15 := by
  intro h
  obtain ⟨w, hw⟩ := h "execute" "" ["plan"] Pipeline.Messages.editedBackFiles
    Pipeline.Messages.editedBack (by decide)
  have := Pipeline.Messages.edited_back_file_named_without_review.2.2
  rw [List.all_eq_true] at this
  exact absurd (this _ hw) (by simp)

/-- DR-045 decides: a person can review the plan before anything changes: off by default and per
session, and with no gate attached nothing waits; after Plan, and after a re-plan Validate asks
for, the run waits without a timeout for revise (Plan again with their words), edit (a replacement
plan through the same checks, a refused one sent back with the reason, requirements free to
change) or stop; a stop there ends the run as any stop does, its message saying what changed
(never "nothing" once Execute has run) and how to review or revert it in the words of the Adapter
it ran under, naming undo only when undo could put something back and no control when no copy was
kept. -/
def spec : Prop := (c8 ∧ c5 ∧ c1 ∧ c14 ∧ c7) ∧ (c2 ∧ c3 ∧ c9 ∧ c6 ∧ c4) ∧ (c10 ∧ c12 ∧ c15 ∧ c16 ∧ c17 ∧ c19 ∧ c20 ∧ c21 ∧ c22)

/-- `spec` without c15. -/
def specExcept : Prop :=
  (c8 ∧ c5 ∧ c1 ∧ c14 ∧ c7) ∧ (c2 ∧ c3 ∧ c9 ∧ c6 ∧ c4) ∧ (c10 ∧ c12 ∧ c16 ∧ c17 ∧ c19 ∧ c20 ∧ c21 ∧ c22)

/-- The headline cannot hold: c15 is refuted. -/
theorem not_spec : ¬ spec := fun h => c15_refuted h.2.2.2.2.1

/-- **DR-045**, the headline except the refuted rule c15 (#207). -/
@[dr_claim "DR-045"]
theorem holds_except : specExcept :=
  ⟨⟨@AutoSE.Pipeline.Facts.review_off_by_default, @AutoSE.Pipeline.Runner.no_gate_no_wait, @AutoSE.Pipeline.Runner.review_after_plan, @AutoSE.Pipeline.Runner.replan_reviewed, @AutoSE.Pipeline.Facts.plan_waits_until_answer_or_stop⟩, ⟨@AutoSE.Pipeline.Runner.revise_replans, @AutoSE.Pipeline.Runner.edit_checked, @AutoSE.Pipeline.Runner.refused_edit_unchanged, @AutoSE.Pipeline.Runner.scope_rules, @AutoSE.Pipeline.Runner.stop_at_review_tells_what_changed⟩, ⟨@AutoSE.Pipeline.Runner.stop_message_names_changes, @AutoSE.Pipeline.Runner.after_execute_never_nothing_changed, @AutoSE.Pipeline.Messages.review_in_adapter_words, @AutoSE.Pipeline.Messages.terminal_names_diff_and_undo, @AutoSE.Pipeline.Messages.dashboard_never_names_changes_button, @AutoSE.Pipeline.Messages.stop_keeps_its_adapter_words, @AutoSE.Pipeline.Messages.undo_named_only_when_restorable, @AutoSE.Pipeline.Messages.no_copy_names_no_control⟩⟩

end AutoSE.DR.DR_045

