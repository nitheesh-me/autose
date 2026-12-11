/-
Decision #162 (https://github.com/nitheesh-me/autose/discussions/162): should a file over 2 MiB
written back unchanged count as a change for Execute?

A small explicit abstraction: a write to a file past the 2 MiB snapshot cap is its content
before and after (abstract numbers, so equal means byte for byte), and `sameMeta`, whether size
and modification time are the same before and after. A judge `E` says whether the write counts
as a change.

* Execute's accounting today is `track_changes` with `_file_digest`
  (`AutoSE.Tools.Slips.recorded`): `_file_digest` gives `None` past the cap, and an unknown
  before-digest counts as a change.
* The journal since #153 compares fingerprints (`AutoSE.Pipeline.Inputs.differs` on a change
  that is not restorable).

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Tools.Slips
import AutoSEModel.Pipeline.Inputs

namespace AutoSE.Decisions.D162

abbrev Judge := Nat → Nat → Bool → Bool

/-- Execute's accounting today: both digests are `None` past the cap. -/
def execToday : Judge := fun _ _ _ => AutoSE.Tools.Slips.recorded "ok" none none

/-- The journal today: a change past the cap, compared by fingerprint. -/
def journalToday : Judge := fun x y _ =>
  AutoSE.Pipeline.Inputs.differs
    { path := [], before := none, after := none, restorable := false,
      beforePrint := some (some x), afterPrint := some (some y) }

/-- Option A: Execute uses the journal's fingerprint: a change exactly when the bytes differ. -/
def optionA (E : Judge) : Prop := ∀ x y m, E x y m = (x != y)

/-- Option B: past the cap every accepted write counts as a change (DR-085.c10 says so). -/
def optionB (E : Judge) : Prop := ∀ x y m, E x y m = true

/-- Option C: past the cap, size and modification time decide, in both places. -/
def optionC (E : Judge) : Prop := ∀ x y m, E x y m = !m

theorem current_exec_satisfies_B : optionB execToday := by
  intro x y m; rfl

theorem current_journal_satisfies_A : optionA journalToday := by
  intro x y m
  simp [journalToday, AutoSE.Pipeline.Inputs.differs, AutoSE.Pipeline.Inputs.Change.original]
  cases h : x == y <;> simp_all

/-- Today the two disagree on a large file written back unchanged. -/
theorem today_disagree : execToday 7 7 true ≠ journalToday 7 7 true := by
  rw [current_exec_satisfies_B, current_journal_satisfies_A]; decide

/-- A and B conflict on a file written back unchanged. -/
theorem A_conflicts_B (E : Judge) : optionA E → optionB E → False := by
  intro ha hb; have := ha 7 7 true; rw [hb] at this; cases this

/-- A and C conflict both ways: a same-size rewrite within the clock's resolution is missed by
C, and an unchanged rewrite that moved the timestamp is counted by C. -/
theorem A_conflicts_C (E : Judge) : optionA E → optionC E → False := by
  intro ha hc; have := ha 1 2 true; rw [hc] at this; cases this

theorem C_misses_same_size_rewrite (E : Judge) (hc : optionC E) : E 1 2 true = false := by
  rw [hc]; rfl

theorem B_conflicts_C (E : Judge) : optionB E → optionC E → False := by
  intro hb hc; have := hb 7 7 true; rw [hc] at this; cases this

end AutoSE.Decisions.D162
