/-
The Decision Records themselves (DR-001): what `docs/DecisionRecords/` holds, as facts read
from the files by `tests/model/test_differential_records.py`. The records are the repository's
own record of its decisions, so DR-001's rules about them are checked here like the code's.
-/
import AutoSEModel.Trace

namespace AutoSE.Records

/-- Every supersession the records and the claim register state, as `(replaced, successor,
whether the successor's record names the replaced one)`: a record's `Status` "Superseded by
DR-Y" (or "partly superseded by"), a record's `Scope` "Supersedes DR-X", and a claim whose
register entry is "Superseded by DR-Y". -/
def supersessions : List (String × String × Bool) :=
  [("DR-003", "DR-083", true), ("DR-013", "DR-032", true), ("DR-015", "DR-035", true),
   ("DR-032", "DR-054", true),
   ("DR-037", "DR-055", true), ("DR-040", "DR-061", true), ("DR-044", "DR-048", true),
   ("DR-044", "DR-057", true), ("DR-050", "DR-048", true), ("DR-050", "DR-057", true),
   ("DR-052", "DR-048", true), ("DR-054", "DR-083", false), ("DR-057", "DR-048", true),
   ("DR-062", "DR-048", true)]

/-- Files in the folder not named `DR-NNN-short-slug.md`, records whose first line is not
`# DR-NNN: <title>`, and records missing one of `Status`, `Date`, `Decision owners`, `Scope`. -/
def misnamed : List String := []
def badTitles : List String := []
def missingMetadata : List String := []

/-- Records whose `Status` does not start with a stage of DR-001's lifecycle: `Proposed`,
`Accepted`, `Superseded by DR-NNN` or `Deprecated`. -/
def badStatuses : List String := []

/-- DR-001.c4: "`Status` follows a simple lifecycle: `Proposed` → `Accepted` → optionally
`Superseded by DR-NNN` or `Deprecated`." Every record's status is one of them. -/
@[dr_claim "DR-001.c4"]
theorem statuses_follow_the_lifecycle : badStatuses = [] := rfl

/-- `## Context`, `## Decision`, `## Consequences`, `## Alternatives considered`. -/
def requiredSections : List String :=
  ["Context", "Decision", "Consequences", "Alternatives considered"]

/-- Records missing a required section, with the sections they lack. -/
def missingSections : List (String × List String) :=
  ["DR-050", "DR-051", "DR-052", "DR-053", "DR-054", "DR-055", "DR-057", "DR-058", "DR-059",
   "DR-061", "DR-062", "DR-063", "DR-064", "DR-065", "DR-083", "DR-084", "DR-085", "DR-086"].map
    fun n => (n, ["Alternatives considered"])

/-- Every superseding record names each record it supersedes. -/
def supersedingNamesReplaced : Prop := ∀ p ∈ supersessions, p.2.2 = true

/-- DR-001.c1 refuted (#218): DR-083 replaces DR-054's stage list (`DR_054.superseded_by_DR_083`), and
its record never names DR-054. -/
@[dr_refutes "DR-001.c1" 218]
theorem dr083_does_not_name_dr054 :
    ¬ supersedingNamesReplaced ∧ ("DR-054", "DR-083", false) ∈ supersessions := by
  refine ⟨fun h => ?_, by decide⟩
  have := h _ (by decide : ("DR-054", "DR-083", false) ∈ supersessions)
  cases this

/-- Every other supersession is named by its successor. -/
theorem others_named :
    ∀ p ∈ supersessions, p ≠ ("DR-054", "DR-083", false) → p.2.2 = true := by decide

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
