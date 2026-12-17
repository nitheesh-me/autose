/-
DR-007: Validated, Batch Single-File Edit Tool.

Every rule of the DR as a named `Prop`, each quoting the sentence it states, and the headline
`spec`, their conjunction: the rules are independent decisions, each already conditional or
universal in its statement. c1 to c7 are the statements of the theorems that prove those claims;
c8 and c9, one edit tool and the write tool beside it, are facts about the catalog.

Amended by DR-066: a no-op entry beside real edits is skipped, not a reason to reject the batch.
c4 is proved as amended (`Edit.rejects_whole_batch` rejects a batch made only of no-ops); the
rule as written (`noopRejectsBatch`) is stated beside DR-066's (`noopSkipped`), and
`amended_by_DR_066` proves they cannot both hold.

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

/-- DR-007.c4 as written: "Rejects the entire batch … on any … no-op replacement": a batch
with a no-op entry beside a real edit is an error. -/
def noopRejectsBatch : Prop :=
  ∀ (bom : Bool) (o : AutoSE.Tools.Edit.Text) (cap : Option Nat) (es : List AutoSE.Tools.Edit.Entry),
    (∃ e ∈ es, AutoSE.Tools.Edit.isNoop (AutoSE.Tools.Edit.norm (AutoSE.Tools.Edit.isConsistentlyCrlf o) o) (AutoSE.Tools.Edit.isConsistentlyCrlf o) e
      = true) → ∃ x, AutoSE.Tools.Edit.editFile (.file bom (some o)) cap (.array es) = .error x

/-- DR-066, which amends it: "An entry whose `old_str` equals its `new_str` is skipped. The other
entries are validated and applied exactly as DR-007 describes": a no-op beside a real edit is
skipped and the edit made. -/
def noopSkipped : Prop :=
  (AutoSE.Tools.Edit.editFile (.file false (some "ab".toList)) none
    (.array [.pair "a".toList "x".toList, .pair "b".toList "b".toList])).toOption.isSome = true

/-- The rule as written and DR-066's cannot both hold. -/
theorem amended_by_DR_066 : ¬ (noopRejectsBatch ∧ noopSkipped) := by
  rintro ⟨h1, h2⟩
  unfold noopRejectsBatch at h1
  obtain ⟨x, hx⟩ := h1 false "ab".toList none [.pair "a".toList "x".toList, .pair "b".toList "b".toList]
    ⟨.pair "b".toList "b".toList, by simp, by decide +kernel⟩
  unfold noopSkipped at h2
  rw [hx] at h2
  simp [Except.toOption] at h2

theorem noop_skipped : noopSkipped := by unfold noopSkipped; decide +kernel

/-- **DR-007.c8.** -/
@[dr_claim "DR-007.c8"]
theorem c8_claim : c8 := rfl

/-- **DR-007.c9.** -/
@[dr_claim "DR-007.c9"]
theorem c9_claim : c9 := rfl

/-- DR-007 decides: there is one edit tool, `edit_file`, taking one file and a batch of one to
twenty exact replacements; it resolves the target inside the workspace, matches every `old_str`
exactly once against the original content, rejects the whole batch on any bad entry and leaves the
file untouched, applies the rest end-first so their order cannot matter, keeps the BOM and CRLF
endings, and writes once, reporting how many blocks changed; a separate write tool stays for new
files and whole rewrites and points targeted changes to `edit_file`. -/
def spec : Prop := (c8 ∧ c1) ∧ (c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7) ∧ c9

/-- **DR-007**, the headline. -/
@[dr_claim "DR-007"]
theorem holds : spec :=
  ⟨⟨rfl, @AutoSE.Tools.configured_edit_cap_holds⟩, ⟨@AutoSE.Tools.Edit.escape_refused, @AutoSE.Tools.accepted_only_when_exactly_once, @AutoSE.Tools.Edit.rejects_whole_batch, @AutoSE.Tools.Edit.order_independent, @AutoSE.Tools.Edit.encoding_preserved, @AutoSE.Tools.Edit.writes_once_and_counts⟩, rfl⟩

end AutoSE.DR.DR_007

