/-
DR-030 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Tools.SearchBound
import PyExtracted.Src.Logic.Common.Tools.Filesystem
import PyExtracted.Src.Logic.Workflows.Staged

namespace AutoSE.DR.DR_030

/-- "It now matches in a child process, which is killed after `SEARCH_STALL_SECONDS` (5 s) without
progress, or after `SEARCH_TIMEOUT_SECONDS` (60 s) in all." (DR-030.c30): the two limits are the
extracted constants, 5 s and 60 s, and the matching they bound is bounded
(`Tools.SearchBound.search_bounded`, DR-030.c901). -/
@[dr_claim "DR-030.c30"]
theorem search_killed_after_its_limits :
    Py.«logic».«common».«tools».«filesystem».«SEARCH_STALL_SECONDS» = 5.0 ∧
    Py.«logic».«common».«tools».«filesystem».«SEARCH_TIMEOUT_SECONDS» = 60.0 ∧
    (∀ limit lines, AutoSE.Tools.SearchBound.searchFilesNewC limit lines ≤
      1 * AutoSE.Tools.SearchBound.size lines + limit) :=
  ⟨rfl, rfl, AutoSE.Tools.SearchBound.search_bounded⟩

/-- DR-030.c21 on the extracted `_failure_reason`: it reads a complaint only through
`" ".join(complaint.split()).casefold()`, so two complaints that are the same once case is ignored,
runs of whitespace count as one space and whitespace at either end is dropped give the same
computation, the same reason for every answer of the oracle (the patterns it matches against). -/
@[dr_claim "DR-030.c21"]
theorem extracted_failure_reason_normalised (c1 c2 : String)
    (h : Py.Str.casefold (Py.Str.join " " (Py.Str.splitWs c1)) =
      Py.Str.casefold (Py.Str.join " " (Py.Str.splitWs c2))) :
    Py.«logic».«workflows».«staged».«_failure_reason» c1 =
      Py.«logic».«workflows».«staged».«_failure_reason» c2 := by
  unfold Py.«logic».«workflows».«staged».«_failure_reason»
  simp only [h]

end AutoSE.DR.DR_030
