/-
DR-024: File Changes Are Journalled, Reviewable, and Revertible — Not Gated by Default.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Amended by #102: undo passes over newer turns that hold only changes it can never put back
(c15, c16). c11 read as written before it, the newest turn that wrote, is `newestWritingTurn`,
and `newest_writing_turn_superseded` refutes it against the model.

-/
import AutoSEModel.Outcome
import AutoSEModel.Session.Journal
import AutoSEModel.Session.Store
import AutoSEModel.DR.DR024Py

namespace AutoSE.DR.DR_024

/-- "It snapshots the target file before the call and after it, and keeps the pair as a `FileChange` holding `before`/`after` as **bytes**, so a file that is not valid UTF-8 is still restorable exactly." (DR-024.c1) -/
def c1 : Prop := type_of% @AutoSE.Session.Journal.bytes_restored_exactly

/-- "A refused write returns an `Error:` string, which is how a refusal is distinguished from a change." (DR-024.c2) -/
def c2 : Prop := type_of% @AutoSE.Session.Journal.refusal_not_recorded

/-- "`track_changes` wraps `write_file` and `edit_file` only, so a file a shell command creates or rewrites never becomes a `FileChange`." (DR-024.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.Journal.shell_writes_not_journalled

/-- "Five edits to one file coalesce into one change whose `before` is what the file said when the turn started and whose `after` is its current content." (DR-024.c4) -/
def c4 : Prop := type_of% @AutoSE.Session.Journal.edits_coalesce

/-- "A file edited back to exactly where it started leaves no change at all." (DR-024.c5) -/
def c5 : Prop := type_of% @AutoSE.Session.Journal.back_to_start_leaves_nothing_past_the_cap

/-- "`revert()` compares each file's current content against what the journal last wrote." (DR-024.c6) -/
def c6 : Prop := type_of% @AutoSE.Session.Journal.revert_only_own_content

/-- "If they differ, the file has been touched by someone else — the user, a formatter, a later turn — and it is **skipped and reported**, never overwritten." (DR-024.c7) -/
def c7 : Prop := type_of% @AutoSE.Session.Journal.mid_turn_edit_not_overwritten

/-- "A partial revert keeps what it could not restore, so a second attempt retries only those." (DR-024.c8) -/
def c8 : Prop := type_of% @AutoSE.Session.Journal.partial_revert_keeps_only_skipped

/-- "the object that can revert it is *reconstructible from the record* (`ChangeJournal.from_changes`) rather than having to be kept alive" (DR-024.c9) -/
def c9 : Prop := type_of% @AutoSE.Session.Journal.rebuilt_journal_reverts_alike

/-- "a workspace that sets `approval.require_edit_approval: true` gets `write_file`/`edit_file` added to its gate without that stricter posture leaking into another session in the same process." (DR-024.c10) -/
def c10 : Prop := type_of% @AutoSE.Session.Journal.edit_approval_per_session

/-- "Undo is not a general history: it reverts the most recent turn that wrote, not an arbitrary point." (DR-024.c11) -/
def c11 : Prop := type_of% @AutoSE.Session.Journal.undo_passes_over_only_what_never_can_be_undone

/-- "Snapshots are capped (2 MiB per file, 500 files per turn). A file past the cap is still *reported* as changed and explicitly marked not restorable, rather than being silently held or silently dropped" (DR-024.c12) -/
def c12 : Prop := type_of% @AutoSE.Session.Journal.past_file_cap_reported_not_restorable

/-- "If a file tool finds a file no longer holding what the journal last recorded for it, something else changed it in between, and undo skips that file and says why, since putting back what it said when the turn started would also discard that change." (DR-024.c13) -/
def c13 : Prop := type_of% @AutoSE.Session.Journal.mid_turn_edit_not_overwritten

/-- "A run that ends in an exception, such as a model call that keeps failing after it has written files, is recorded as a turn too, with the changes its journal holds and a stop reason that is never a success: `inference_failed` for a model call, `error` for anything else." (DR-024.c14) -/
def c14 : Prop := type_of% @AutoSE.Outcome.raised_run_recorded_as_failure

/-- "`/undo` reverts the most recent turn that still holds a change it could put back, and passes over the newer turns that hold only changes it never can, naming their files and why. A change also never can be put back when a newer turn holds such a change to the same file. A file a passed-over turn also changed is left alone, with a reason naming that turn, since putting it back would throw that turn's change away." (DR-024.c15) -/
def c15 : Prop := type_of% @AutoSE.Session.Journal.undo_puts_back_what_it_could

/-- "When no turn holds a change undo could put back, `/undo` reverts the most recent turn that still holds any change, as before, and says why each file stays. It still never passes over a turn it could undo, so it is not a general history." (DR-024.c16) -/
def c16 : Prop := type_of% @AutoSE.Session.Journal.undo_puts_back_what_it_could

/-- "A second ctrl-c can also land after the run is recorded, most often in the history summary that recording it asks for (DR-004). The turn is then kept, with its changes, and saved, and the TUI says that `/undo` can revert it rather than that the turn was not recorded." (DR-024.c17) -/
def c17 : Prop := type_of% @AutoSE.Session.Store.summary_abort_keeps_turn

open AutoSE.Session.Journal in
/-- DR-024.c11 read as written, before the #102 amendment: undo "reverts the most recent turn
that wrote", whatever that turn holds. -/
def newestWritingTurn : Prop :=
  ∀ (turns : List TurnR) (i : Nat), i < turns.length → (turns.getD i {}).changes ≠ [] →
    (∀ j, i < j → j < turns.length → (turns.getD j {}).changes = []) → turnToUndo turns = some i

open AutoSE.Session.Journal in
/-- Since #102 (DR-024.c15) undo passes over a newest turn holding only a change it can never
put back, so the rule as written no longer holds: here the older turn is undone. -/
theorem newest_writing_turn_superseded : ¬ newestWritingTurn := by
  intro h
  let t0 : TurnR := { changes := [{ path := "a", before := none, after := some [] }] }
  let t1 : TurnR := { changes := [{ path := "b", before := none, after := some [], restorable := false }] }
  have hu := h [t0, t1] 1 (by decide) (by decide) (by intro j h1 h2; simp at h2; omega)
  have : turnToUndo [t0, t1] = some 0 := by decide +kernel
  rw [this] at hu; simp at hu

/-- The modules that call the shared `track_changes` helper. Read from `src/` by
`test_dr024_facts`. -/
def trackChangesCallers : List String := ["logic.workflows.spark", "logic.workflows.staged"]

/-- "Tracking moved from the staged runner into the shared `track_changes` helper, which `spark`
now uses too." (DR-024.c18) -/
@[dr_claim "DR-024.c18"]
theorem both_runners_track_alike :
    "logic.workflows.spark" ∈ trackChangesCallers ∧ "logic.workflows.staged" ∈ trackChangesCallers := by
  decide

def c18 : Prop := type_of% @both_runners_track_alike

/-- DR-024 decides: every `write_file` and `edit_file` call, and only those, is journalled as
before/after bytes, coalesced per file per turn, capped with a file past the cap still reported,
and kept with the turn even when the run raises or a late ctrl-c lands; revert puts back only
files still holding what the journal wrote, skipping and naming any other, keeps what it could not
restore, and works from the record alone; undo reverts the most recent turn it can put back, never
an arbitrary point; and edits are not gated unless a workspace asks, without that leaking into
another session. -/
def spec : Prop := (c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c12 ∧ c14 ∧ c17) ∧ (c6 ∧ c7 ∧ c13 ∧ c8 ∧ c9) ∧ (c11 ∧ c15 ∧ c16) ∧ c10 ∧ c18

/-- **DR-024**, the headline. -/
@[dr_claim "DR-024"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Session.Journal.bytes_restored_exactly, @AutoSE.Session.Journal.refusal_not_recorded, @AutoSE.Session.Journal.shell_writes_not_journalled, @AutoSE.Session.Journal.edits_coalesce, @AutoSE.Session.Journal.back_to_start_leaves_nothing_past_the_cap, @AutoSE.Session.Journal.past_file_cap_reported_not_restorable, @AutoSE.Outcome.raised_run_recorded_as_failure, @AutoSE.Session.Store.summary_abort_keeps_turn⟩, ⟨@AutoSE.Session.Journal.revert_only_own_content, @AutoSE.Session.Journal.mid_turn_edit_not_overwritten, @AutoSE.Session.Journal.mid_turn_edit_not_overwritten, @AutoSE.Session.Journal.partial_revert_keeps_only_skipped, @AutoSE.Session.Journal.rebuilt_journal_reverts_alike⟩, ⟨@AutoSE.Session.Journal.undo_passes_over_only_what_never_can_be_undone, @AutoSE.Session.Journal.undo_puts_back_what_it_could, @AutoSE.Session.Journal.undo_puts_back_what_it_could⟩, @AutoSE.Session.Journal.edit_approval_per_session, both_runners_track_alike⟩

end AutoSE.DR.DR_024

