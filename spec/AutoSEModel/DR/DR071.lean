/-
DR-071: Validate Gets the Run's Diff.

Every rule of the DR as a named `Prop` over the pipeline inputs model
(`AutoSEModel.Pipeline.Inputs`, `Pipeline.Facts.flags`), each quoting the sentence it states,
and the headline `spec`.

DR-083 stopped running Validate in `craft` and `forge`. That makes this DR's rules dormant, not
false: they describe Validate's input whenever a Validate stage runs, and the code that builds it
is left in place (DR-083.c8). The two DRs are compatible: `compatible_with_DR_083` shows both
headlines hold together.

Not about code (out of scope in `spec/claims/DR-071.toml`): the consequences and the
alternatives considered.
-/
import AutoSEModel.Pipeline.Inputs
import AutoSEModel.Pipeline.Facts

namespace AutoSE.DR.DR_071
open AutoSE.Pipeline.Inputs

/-- "AutoSE diffs that against the file on disk now and adds the result to Validate's input under
\"What changed in this run\", saying it was computed by AutoSE and is not the implementation
stage's account." -/
def labelledForValidate : Prop :=
  Pipeline.Facts.flags.diffSectionValidateOnly = true ∧
  Pipeline.Facts.flags.diffNoteSaysComputed = true ∧
  Pipeline.Facts.flags.diffNoteSaysNotExecuteAccount = true

/-- "Reading the disk, not the journal's last write, means a file a command changed afterwards is
shown as it now is. A file put back as it was is not shown." -/
def diskNotJournal : Prop :=
  (∀ (c : Change) (x : Nat), c.restorable = true → (asOnDisk (.file x) c).after = some x) ∧
  (∀ (c : Change) (d : Disk), putBack c d → differs (asOnDisk d c) = false) ∧
  (∀ cs : List (Change × Disk), (∀ p ∈ cs, putBack p.1 p.2) → runChanges (some cs) = none) ∧
  (∀ (c : Change) (d : Disk), c.restorable = false →
    (c.original = none ∨ diskPrint d ≠ c.original) → differs (asOnDisk d c) = true)

/-- "At most 12,000 characters of diff are included; a file whose diff would go over is named,
and Validate reads it itself." -/
def withinBudget : Prop :=
  ∀ cs s, runChanges (some cs) = some s → fencedLength s ≤ maxChars ∧
    s.shown.length + s.leftOut.length =
      ((cs.map fun (c, d) => asOnDisk d c).filter differs).length

/-- "Files changed only by a shell command are not journalled, so they are not shown, and the
section says so. Without a journal, Validate's input is as before." -/
def journalOnly : Prop :=
  runChanges none = none ∧
  ∀ cs, (runChanges (some cs)).isSome =
    !((cs.map fun (c, d) => asOnDisk d c).filter differs).isEmpty

/-- DR-071 decides that Validate's input carries this run's changes as a diff of the journal's
before against the disk now, labelled as AutoSE's, bounded at 12,000 characters, and absent when
nothing journalled differs. -/
def spec : Prop := labelledForValidate ∧ diskNotJournal ∧ withinBudget ∧ journalOnly

/-- **DR-071**, the headline. -/
@[dr_claim "DR-071"]
theorem holds : spec :=
  ⟨Pipeline.Facts.diff_section_labelled, put_back_large_file_not_shown,
   diff_within_budget.1, no_journal_no_section⟩

/-- DR-083 (craft and forge run no Validate) and DR-071 hold together: DR-071 is about the
input of a Validate stage, whichever workflow runs one. -/
theorem compatible_with_DR_083 :
    spec ∧ Pipeline.Facts.craftStages = ["plan", "execute"] ∧
      Pipeline.Facts.forgeStages = ["design", "plan", "execute"] :=
  ⟨holds, Pipeline.Facts.no_validate_stage.1, Pipeline.Facts.no_validate_stage.2.1⟩

end AutoSE.DR.DR_071
