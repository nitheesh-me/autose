/-
DR-001: Maintain Decision Records for Notable Changes.

DR-001 is about the records themselves, so its rules are stated over facts read from
`docs/DecisionRecords/` (`AutoSEModel.Records.Format`, checked against the files by
`tests/model/test_differential_records.py`), each quoting the sentence it states. c1 (#218: DR-083
replaced DR-054's stage list without naming it) and c3 (#217: eighteen records had no "Alternatives
considered") were refuted, and are proved since the records were fixed. Not modelled: what counts as notable and the process of writing a record,
which are about people's judgement, not the files.
-/
import AutoSEModel.Records.Format

namespace AutoSE.DR.DR_001

/-- "Superseding decisions must reference the DR(s) they replace instead of silently contradicting them." (DR-001.c1) -/
def c1 : Prop := AutoSE.Records.supersedingNamesReplaced

/-- "Metadata: `Status`, `Date`, `Decision owners`, `Scope`" (DR-001.c2), with the file name and
title the same list gives. -/
def c2 : Prop := type_of% @AutoSE.Records.records_named_titled_with_metadata

/-- "**Alternatives considered** — options rejected and why" (DR-001.c3), with the other three
sections. -/
def c3 : Prop := AutoSE.Records.everyRecordHasItsSections

/-- "`Status` follows a simple lifecycle: `Proposed` → `Accepted` → optionally `Superseded by
DR-NNN` or `Deprecated`." (DR-001.c4) -/
def c4 : Prop := type_of% @AutoSE.Records.statuses_follow_the_lifecycle

/-- DR-001 decides: notable decisions are kept as records in one folder, each named, titled and
dated the same way with its four sections and a status that is a stage of the lifecycle, and a
record that supersedes another names it. -/
def spec : Prop := (c2 ∧ c3 ∧ c4) ∧ c1

/-- **DR-001**, the headline. -/
@[dr_claim "DR-001"]
theorem holds : spec :=
  ⟨⟨AutoSE.Records.records_named_titled_with_metadata, AutoSE.Records.records_have_their_sections,
    AutoSE.Records.statuses_follow_the_lifecycle⟩, AutoSE.Records.superseding_records_name_what_they_replace⟩

end AutoSE.DR.DR_001
