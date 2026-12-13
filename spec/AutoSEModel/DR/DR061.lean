/-
DR-061: Undo One File of One Run.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Session.Journal

namespace AutoSE.DR.DR_061

/-- "`Session.undo_file(turn, path)` restores the file's content from before that run: an edited file gets its old content, a file the run created is removed, a file it deleted comes back. The run's other files are not touched." (DR-061.c1) -/
def c1 : Prop := type_of% @AutoSE.Session.Journal.undo_one_file_restores_only_it

/-- "The file must still hold exactly what that run wrote. If it does not, nothing is written and the reason is given." (DR-061.c2) -/
def c2 : Prop := type_of% @AutoSE.Session.Journal.undo_one_file_needs_own_bytes

/-- "A later run whose record still holds a change to the file comes first, and the reason names it" (DR-061.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.Journal.later_run_comes_first

/-- "That holds even when the file's bytes match this run's again (a later run wrote them back)" (DR-061.c4) -/
def c4 : Prop := type_of% @AutoSE.Session.Journal.later_run_comes_first

/-- "A change whose content was not kept (too large, or trimmed from a stored session by `SessionRecord.bounded`) is refused with the reason it carries." (DR-061.c5) -/
def c5 : Prop := type_of% @AutoSE.Session.Journal.unkept_refused_with_its_reason

/-- "The change moves from the run's `changes` to its `undone` list, the session is saved, and `changes_reverted` is emitted with the one path and the run's index." (DR-061.c6) -/
def c6 : Prop := type_of% @AutoSE.Session.Journal.undone_moves_and_saves

/-- "The whole-run undo reverts `changes`, so it passes a file already undone this way by; a run whose files have all been undone one by one is no longer the one it undoes." (DR-061.c7) -/
def c7 : Prop := type_of% @AutoSE.Session.Journal.whole_undo_passes_undone

/-- "With neither it undoes the last run that wrote, exactly as before. With both it undoes that file: a file that cannot be put back is a 409 with the reason, a run or file that is not there a 404, and one without the other a 400. It is refused while any session is running" (DR-061.c8) -/
def c8 : Prop := type_of% @AutoSE.Session.Journal.api_undo_statuses

/-- "A change that something else edited between two of its run's writes (DR-024) is refused too, with a reason that says so, even when the file still holds what the run wrote." (DR-061.c9) -/
def c9 : Prop := type_of% @AutoSE.Session.Journal.undo_one_file_refuses_marked

/-- "("run 3 changed it afterwards; undo run 3's change to it first"), since undoing that change first is what makes this one possible" (DR-061.c10) -/
def c10 : Prop := type_of% @AutoSE.Session.Journal.later_advice_moves_closer

/-- "When a later run's change to the file can never be undone (it is too large to keep, past the file cap, or changed outside the file tools during its run), the reason says so and names that run" (DR-061.c11) -/
def c11 : Prop := type_of% @AutoSE.Session.Journal.later_unrestorable_change_named

/-- "Such a change is named even when a newer run also changed the file." (DR-061.c12) -/
def c12 : Prop := type_of% @AutoSE.Session.Journal.later_unrestorable_change_named

/-- DR-061 decides: one file of any run can be put back (`Session.undo_file`): it gets its content
from before that run and nothing else is touched, the change moves to the run's `undone` list, and
the whole-run undo then passes it by; it is refused, writing nothing and saying why, when the file
no longer holds what the run wrote, when a later run still holds a change to it (named, with
advice to undo that first, also when that change can never be undone), when the content was not
kept, or when something else edited it during its run; and the HTTP endpoint undoes a file given
run and path, the last run given neither, and answers 400, 404 or 409 otherwise. -/
def spec : Prop := (c1 ∧ c6 ∧ c7) ∧ (c2 ∧ c3 ∧ c4 ∧ c5 ∧ c9 ∧ c10 ∧ c11 ∧ c12) ∧ c8

/-- **DR-061**, the headline. -/
@[dr_claim "DR-061"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Session.Journal.undo_one_file_restores_only_it, @AutoSE.Session.Journal.undone_moves_and_saves, @AutoSE.Session.Journal.whole_undo_passes_undone⟩, ⟨@AutoSE.Session.Journal.undo_one_file_needs_own_bytes, @AutoSE.Session.Journal.later_run_comes_first, @AutoSE.Session.Journal.later_run_comes_first, @AutoSE.Session.Journal.unkept_refused_with_its_reason, @AutoSE.Session.Journal.undo_one_file_refuses_marked, @AutoSE.Session.Journal.later_advice_moves_closer, @AutoSE.Session.Journal.later_unrestorable_change_named, @AutoSE.Session.Journal.later_unrestorable_change_named⟩, @AutoSE.Session.Journal.api_undo_statuses⟩

end AutoSE.DR.DR_061

