/-
DR-001: Maintain Decision Records for Notable Changes.

DR-001 is about the records themselves, so its rules are stated over facts read from
`docs/DecisionRecords/` (`AutoSEModel.Records.Format`, checked against the files by
`tests/model/test_differential_records.py`), each quoting the sentence it states. c3 is refuted
(#217): eighteen records have no "Alternatives considered", so the headline is proved without
it as `holds_except`. Not modelled: what counts as notable and the process of writing a record,
which are about people's judgement, not the files.
-/
import AutoSEModel.Records.Format

namespace AutoSE.DR.DR_001

/-- "Superseding decisions must reference the DR(s) they replace instead of silently contradicting them." (DR-001.c1) -/
def c1 : Prop := type_of% @AutoSE.Records.superseding_names_what_it_replaces

/-- "Metadata: `Status`, `Date`, `Decision owners`, `Scope`" (DR-001.c2), with the file name and
title the same list gives. -/
def c2 : Prop := type_of% @AutoSE.Records.records_named_titled_with_metadata

/-- "**Alternatives considered** — options rejected and why" (DR-001.c3), with the other three
sections. -/
def c3 : Prop := AutoSE.Records.everyRecordHasItsSections

/-- DR-001 decides: notable decisions are kept as records in one folder, each named, titled and
dated the same way with its four sections, and a record that supersedes another names it. -/
def spec : Prop := (c2 ∧ c3) ∧ c1

/-- `spec` without c3. -/
def specExcept : Prop := c2 ∧ c1

/-- The headline cannot hold: c3 is refuted. -/
theorem not_spec : ¬ spec := fun h => AutoSE.Records.records_lack_alternatives.1 h.1.2

/-- **DR-001**, the headline except the refuted rule c3 (#217). -/
@[dr_claim "DR-001"]
theorem holds_except : specExcept :=
  ⟨AutoSE.Records.records_named_titled_with_metadata,
   AutoSE.Records.superseding_names_what_it_replaces⟩

end AutoSE.DR.DR_001
