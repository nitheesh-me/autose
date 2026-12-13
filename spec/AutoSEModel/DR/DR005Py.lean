/-
DR-005 rules restated on the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Requirements

namespace AutoSE.DR.DR_005

/-- DR-005.c3 on the extracted `unverified_ids`: the IDs a claimed pass is overridden for are
exactly those of the requirements not `Verified`, in order. -/
@[dr_claim "DR-005.c3"]
theorem extracted_unverified_ids (rs : List Py.«logic».«requirements».«Requirement») :
    Py.«logic».«requirements».«unverified_ids» rs =
      pure ((rs.filter (·.«status» != "Verified")).map (·.«id»)) := by
  unfold Py.«logic».«requirements».«unverified_ids»
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [Py.«logic».«requirements».«Requirement».«is_verified»] at ih ⊢
    by_cases h : r.«status» = "Verified"
    · simp only [h, ↓reduceIte, pure_bind, List.nil_append]
      simpa [h] using ih
    · simp only [h, ↓reduceIte, pure_bind, ← Functor.map_map, ih, map_pure]
      simp [h]

end AutoSE.DR.DR_005
