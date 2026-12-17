/-
DR-040: The Inspector's Changes Tab Lists Every Turn's Writes and Reads Any Turn's Diff on Demand.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-040.toml`, with their reasons:
* DR-040.c4: Dashboard Changes-tab rendering.
* DR-040.c5: Superseded by DR-061: POST /api/undo can put back one file of an older run
  (Session.undo_file). Stated as written (`olderTurnsNotReverted`) and refuted by its successor
  (`older_turn_revert_superseded`).
* DR-040.c6: Dashboard Changes-tab rendering; the state's `undo_turn` is the run `_turn_to_undo` picks (DR-024.c15), and tests/test_gui.py checks the page offers Undo only there.
-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Session.Journal

namespace AutoSE.DR.DR_040

/-- "`GET /api/changes` takes an optional `turn` (an index into the session's history) and returns that turn's changes with diffs; without it, the last turn's, as before." (DR-040.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Facts.changes_of_turn

/-- "An index outside the history is a 404; one that is not a number, a 400." (DR-040.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Facts.bad_turns

/-- "Diffs stay out of the state snapshot" (DR-040.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Facts.no_diffs_in_state

open AutoSE.Session.Journal in
/-- "Undo is still the latest writing turn only; an older turn's changes can be read but not
reverted from here." (DR-040.c5, as written; superseded by DR-061): no file of a turn before the
last is ever put back. -/
def olderTurnsNotReverted : Prop :=
  ∀ (turns : List TurnR) (t : Nat) (p : Path) (fs : FS), t + 1 < turns.length →
    ∀ ts fs' s e, undoFile turns t p fs ≠ .restored ts fs' s e

open AutoSE.Session.Journal in
/-- DR-040.c5 as written cannot hold of DR-061's `undo_file`: with two runs, the first run's file
is put back while it still holds what that run wrote. -/
theorem older_turn_revert_superseded : ¬ olderTurnsNotReverted := by
  intro h
  let turns : List TurnR :=
    [{ changes := [{ path := "a", before := none, after := some [1] }] },
     { changes := [{ path := "b", before := none, after := some [2] }] }]
  let fs : FS := fun q => if q = "a" then some [1] else if q = "b" then some [2] else none
  have hr : ∃ ts fs' s e, undoFile turns 0 "a" fs = .restored ts fs' s e :=
    ⟨_, _, _, _, rfl⟩
  obtain ⟨ts, fs', s, e, he⟩ := hr
  exact h turns 0 "a" fs (by decide) ts fs' s e he

/-- DR-040 decides: the dashboard fetches any turn's changes, with diffs, on demand from
`GET /api/changes`, refusing an index outside the history or not a number, and keeps diffs out
of the state snapshot. -/
def spec : Prop := c1 ∧ c2 ∧ c3

/-- **DR-040**, the headline. -/
@[dr_claim "DR-040"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Facts.changes_of_turn, @AutoSE.Dashboard.Facts.bad_turns, @AutoSE.Dashboard.Facts.no_diffs_in_state⟩

end AutoSE.DR.DR_040

