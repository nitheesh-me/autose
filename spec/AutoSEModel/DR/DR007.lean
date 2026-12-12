/-
DR-007: Validated, Batch Single-File Edit Tool.

Every rule of the DR as a named `Prop`, each quoting the sentence it states, and the headline
`spec`, their conjunction: the rules are independent decisions, each already conditional or
universal in its statement. c1 to c7 are the statements of the theorems that prove those claims;
c8 and c9, one edit tool and the write tool beside it, are facts about the catalog.

-/
import AutoSEModel.Tools
import AutoSEModel.Tools.EditClaims

namespace AutoSE.DR.DR_007

/-- "a target file path plus an array of one to twenty `{old_str, new_str}` replacement pairs in a single call." (DR-007.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.configured_edit_cap_holds

/-- "Resolves the target inside the workspace via existing path-boundary checks." (DR-007.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Edit.escape_refused

/-- "Requires every `old_str` in the batch to match exactly once against the *original* file content (not against intermediate results of earlier replacements in the same batch)." (DR-007.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.accepted_only_when_exactly_once

/-- "Rejects the entire batch — leaving the file byte-for-byte unchanged — on any empty match, no-op replacement, ambiguous match, or overlapping range." (DR-007.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.Edit.rejects_whole_batch

/-- "Applies all validated replacements in one pass, from the end of the file toward the beginning, so replacement order in the request cannot affect the result." (DR-007.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Edit.order_independent

/-- "Preserves file encoding characteristics (UTF-8 BOM, consistent CRLF line endings) through a successful edit." (DR-007.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Edit.encoding_preserved

/-- "Writes the file once per successful call and reports a concise changed-block count." (DR-007.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.Edit.writes_once_and_counts

/-- The built-in tools that take a batch of replacements (`edits`): only `edit_file`. Read from
the catalog by `test_dr007_facts`. -/
def batchEditTools : List String := ["edit_file"]

/-- Whether `write_file` is in the catalog and its description keeps it to new files and full
rewrites and points to `edit_file`. Read from the catalog by `test_dr007_facts`. -/
def writeFileSteersToEdit : Bool := true

/-- "Keep one edit tool, and give it a bounded batch schema" -/
def c8 : Prop := batchEditTools = ["edit_file"]

/-- "A full-file write tool remains available separately for new files and intentional complete
rewrites, with its own description explicitly steering targeted modifications toward the batch
edit tool instead." -/
def c9 : Prop := writeFileSteersToEdit = true

/-- **DR-007.c8.** -/
@[dr_claim "DR-007.c8"]
theorem c8_claim : c8 := rfl

/-- **DR-007.c9.** -/
@[dr_claim "DR-007.c9"]
theorem c9_claim : c9 := rfl

/-- DR-007 decides: Validated, Batch Single-File Edit Tool. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9

/-- **DR-007**, the headline. -/
@[dr_claim "DR-007"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.configured_edit_cap_holds, @AutoSE.Tools.Edit.escape_refused, @AutoSE.Tools.accepted_only_when_exactly_once, @AutoSE.Tools.Edit.rejects_whole_batch, @AutoSE.Tools.Edit.order_independent, @AutoSE.Tools.Edit.encoding_preserved, @AutoSE.Tools.Edit.writes_once_and_counts, rfl, rfl⟩

end AutoSE.DR.DR_007

