/-
Decision #162 (https://github.com/nitheesh-me/autose/discussions/162): should a file over 2 MiB
written back unchanged count as a change for Execute?

A small explicit abstraction: a write to a file past the 2 MiB snapshot cap is its content
before and after (abstract numbers, so equal means byte for byte), and `sameMeta`, whether size
and modification time are the same before and after. A judge `E` says whether the write counts
as a change.

* Execute's accounting is `track_changes` with `_file_digest` (`AutoSE.Tools.Slips.recorded`
  over `fileDigest`). Before the decision `_file_digest` gave `None` past the cap
  (`fileDigestBefore`), and an unknown before-digest counts as a change. Decided A: since then it
  is the journal's `file_fingerprint` for a file of any size (`fileDigest`).
* The journal since #153 compares fingerprints (`AutoSE.Pipeline.Inputs.differs` on a change
  that is not restorable).

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Tools.Slips
import AutoSEModel.Pipeline.Inputs

namespace AutoSE.Decisions.D162

abbrev Judge := Nat → Nat → Bool → Bool

/-- A file's content for the number `n`: equal numbers, equal bytes. -/
def contentOf (n : Nat) : String := String.ofList (List.replicate n 'a')

theorem contentOf_inj {x y : Nat} (h : contentOf x = contentOf y) : x = y := by
  have := congrArg String.length h; simpa [contentOf] using this

open AutoSE.Tools.Slips in
/-- Execute's accounting before #162: both digests are `None` past the cap. -/
def execToday : Judge := fun x y _ =>
  recorded "ok" (fileDigestBefore (.file (contentOf x) true))
    (fileDigestBefore (.file (contentOf y) true))

open AutoSE.Tools.Slips in
/-- Execute's accounting since #162 (option A): the journal's fingerprint past the cap too. -/
def execNow : Judge := fun x y _ =>
  recorded "ok" (fileDigest (.file (contentOf x) true)) (fileDigest (.file (contentOf y) true))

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

/-- Before #162 Execute's accounting satisfied B. -/
theorem current_exec_satisfies_B : optionB execToday := by
  intro x y m; rfl

/-- Since #162 it satisfies A, as the journal does. -/
theorem exec_now_satisfies_A : optionA execNow := by
  intro x y m
  simp only [execNow, AutoSE.Tools.Slips.recorded, AutoSE.Tools.Slips.fileDigest]
  by_cases h : x = y
  · subst h; simp [AutoSE.Tools.Slips.startsWith]
  · have hne : ("print:" ++ contentOf x) ≠ ("print:" ++ contentOf y) := fun e => by
      have := congrArg String.toList e
      simp only [String.toList_append] at this
      exact h (contentOf_inj (String.toList_inj.mp (List.append_cancel_left this)))
    have hp : AutoSE.Tools.Slips.isPrefixL ['E', 'r', 'r', 'o', 'r', ':'] ['o', 'k'] = false := by
      decide
    have hb : (some ("print:" ++ contentOf x) != some ("print:" ++ contentOf y)) = true :=
      bne_iff_ne.mpr (fun e => hne (Option.some.inj e))
    have hxy : (x != y) = true := bne_iff_ne.mpr h
    simp only [AutoSE.Tools.Slips.startsWith, hp, hb, hxy]; rfl

theorem current_journal_satisfies_A : optionA journalToday := by
  intro x y m
  simp [journalToday, AutoSE.Pipeline.Inputs.differs, AutoSE.Pipeline.Inputs.Change.original]
  cases h : x == y <;> simp_all

/-- Before #162 the two disagreed on a large file written back unchanged. Untagged "before". -/
theorem today_disagree_before : execToday 7 7 true ≠ journalToday 7 7 true := by
  rw [current_exec_satisfies_B, current_journal_satisfies_A]; decide

/-- Since #162 Execute and the journal agree on every write to a file past the cap. -/
theorem exec_agrees_with_journal (x y : Nat) (m : Bool) :
    execNow x y m = journalToday x y m := by
  rw [exec_now_satisfies_A, current_journal_satisfies_A]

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
