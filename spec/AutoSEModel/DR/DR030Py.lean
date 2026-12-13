/-
DR-030 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Tools.SearchBound
import PyExtracted.Src.Logic.Common.Tools.Filesystem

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

end AutoSE.DR.DR_030
