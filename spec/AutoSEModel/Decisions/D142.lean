/-
Decision #142 (https://github.com/nitheesh-me/autose/discussions/142, issue #36): how many files
may one spark turn change?

A small explicit abstraction: a spark turn is the list of files its `edit_file` calls name, in
order, and a turn policy `S` returns the files it lets the turn change. The model's spark facts
(`AutoSE.Pipeline.Facts.spark`) say the registry has `edit_file` and the round cap defaults to
unlimited; nothing in the code counts files, so today's policy is `capped none`, which accepts
every edit. Writes through `run_command` are outside this abstraction (see the discussion).

Writing the options down showed that option A is option B with the budget fixed at 1: at the
default they ask for the same behaviour; B only adds the setting.

Decided: A (#142). Spark's `edit_file` is now `OneFileEdits`, modelled as
`AutoSE.Pipeline.Facts.sparkTurn` with a cap of 1, so `today` meets A (`current_code_satisfies_A`).
The policy as it was is kept as `before` (`code_before_satisfied_C`, `code_before_violated_A`).

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Pipeline.Facts

namespace AutoSE.Decisions.D142

abbrev Policy := List String → List String

/-- Accept an edit to a file already changed in this turn, or to a new file while fewer than
`cap` files have been changed (`none`: no cap). -/
def capped (cap : Option Nat) (edits : List String) : List String :=
  edits.foldl (fun changed f =>
    if f ∈ changed then changed
    else match cap with
      | some n => if changed.length < n then changed ++ [f] else changed
      | none => changed ++ [f]) []

/-- Spark before #36: `edit_file` was in the registry and nothing capped files. -/
def before : Policy := capped none

/-- Spark now: every edit that succeeds goes through `OneFileEdits` (`sparkTurn`, cap 1). -/
def today : Policy := fun edits => AutoSE.Pipeline.Facts.sparkTurn 1 (edits.map fun f => (f, true))

theorem before_from_facts :
    AutoSE.Pipeline.Facts.spark.hasEditFile = true ∧
      AutoSE.Pipeline.Facts.countLimit (some AutoSE.Pipeline.Facts.spark.defaultMaxToolRounds) =
        none := AutoSE.Pipeline.Facts.spark_edits_unbounded

/-- The issue's turn: three files. -/
def threeFiles : List String := ["a.py", "b.py", "c.py"]

/-- On the issue's turn, at most `n` files change, and the first one is among them. -/
def atMost (n : Nat) (S : Policy) : Prop :=
  (S threeFiles).length ≤ n ∧ "a.py" ∈ S threeFiles

/-- Option A, DR-003: spark makes "at most one small, self-contained edit". One file per turn. -/
def optionA (S : Policy) : Prop := atMost 1 S

/-- Option B: a configurable budget `n` (`tuning.spark.max_files_changed`, say), default 1 or 3. -/
def optionB (n : Nat) (S : Policy) : Prop := atMost n S

/-- Option C, DR-003 amended: no cap; every edited file is changed. -/
def optionC (S : Policy) : Prop := S threeFiles = threeFiles

/-- The policy before #36 satisfied C (and B with a budget of 3), and violated A. -/
theorem code_before_satisfied_C : optionC before ∧ optionB 3 before := by
  unfold optionC optionB atMost before capped threeFiles; decide

theorem code_before_violated_A : ¬ optionA before := by
  unfold optionA atMost before capped threeFiles; decide

/-- Today's policy satisfies A, the decision, and so violates C. -/
theorem current_code_satisfies_A : optionA today ∧ ¬ optionC today := by
  unfold optionA optionC atMost today threeFiles; decide

/-- A is B with a budget of 1. -/
theorem A_is_B_one (S : Policy) : optionA S ↔ optionB 1 S := Iff.rfl

/-- A one-file cap meets A. -/
theorem capped_one_satisfies_A : optionA (capped (some 1)) := by
  unfold optionA atMost capped threeFiles; decide

/-- A and C conflict: three files changed is more than one. -/
theorem A_conflicts_C (S : Policy) : optionA S → optionC S → False := by
  intro ⟨h, _⟩ hc
  rw [hc] at h; revert h; decide

end AutoSE.Decisions.D142
