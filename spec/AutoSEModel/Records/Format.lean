/-
The Decision Records themselves (DR-001): what `docs/DecisionRecords/` holds, as facts read
from the files by `tests/model/test_differential_records.py`. The records are the repository's
own record of its decisions, so DR-001's rules about them are checked here like the code's.
-/
import AutoSEModel.Trace

namespace AutoSE.Records

/-- Each record whose `Status` reads "Superseded by DR-Y", with Y. -/
def supersededBy : List (String × String) := [("DR-013", "DR-032")]

/-- The records each superseding record names (the `DR-NNN` it mentions), for the records in
`supersededBy`. -/
def references : List (String × List String) :=
  [("DR-032", ["DR-002", "DR-003", "DR-004", "DR-013", "DR-018", "DR-028", "DR-054"])]

/-- Files in the folder not named `DR-NNN-short-slug.md`, records whose first line is not
`# DR-NNN: <title>`, and records missing one of `Status`, `Date`, `Decision owners`, `Scope`. -/
def misnamed : List String := []
def badTitles : List String := []
def missingMetadata : List String := []

/-- `## Context`, `## Decision`, `## Consequences`, `## Alternatives considered`. -/
def requiredSections : List String :=
  ["Context", "Decision", "Consequences", "Alternatives considered"]

/-- Records missing a required section, with the sections they lack. -/
def missingSections : List (String × List String) :=
  ["DR-050", "DR-051", "DR-052", "DR-053", "DR-054", "DR-055", "DR-057", "DR-058", "DR-059",
   "DR-061", "DR-062", "DR-063", "DR-064", "DR-065", "DR-083", "DR-084", "DR-085", "DR-086"].map
    fun n => (n, ["Alternatives considered"])

/-- DR-001.c1: every superseded record's successor names it. -/
@[dr_claim "DR-001.c1"]
theorem superseding_names_what_it_replaces :
    ∀ p ∈ supersededBy, ∃ refs, references.lookup p.2 = some refs ∧ p.1 ∈ refs := by
  decide

/-- DR-001.c2: every record is a file named `DR-NNN-short-slug.md`, titled `DR-NNN: <title>`,
with `Status`, `Date`, `Decision owners` and `Scope`. -/
@[dr_claim "DR-001.c2"]
theorem records_named_titled_with_metadata :
    misnamed = [] ∧ badTitles = [] ∧ missingMetadata = [] := ⟨rfl, rfl, rfl⟩

/-- Each record has the four sections DR-001 lists. -/
def everyRecordHasItsSections : Prop := missingSections = []

/-- DR-001.c3 refuted (#217): eighteen records, from DR-050 on, have no "Alternatives considered". -/
@[dr_refutes "DR-001.c3" 217]
theorem records_lack_alternatives : ¬ everyRecordHasItsSections ∧
    ("DR-050", ["Alternatives considered"]) ∈ missingSections := by
  refine ⟨fun h => ?_, by decide⟩
  unfold everyRecordHasItsSections missingSections at h
  simp at h

end AutoSE.Records
