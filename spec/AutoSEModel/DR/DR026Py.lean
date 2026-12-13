/-
DR-026 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Session.Store
import AutoSEModel.Py.StrLemmas
import PyExtracted.Src.Logic.Persistence

namespace AutoSE.DR.DR_026

/-- The extracted `_safe_id` is the model's `safeId`. -/
theorem safe_id_refines (s : String) :
    Py.«logic».«persistence».«_safe_id» s = pure (AutoSE.Session.Store.safeId s) := by
  have hf : (s.toList.map String.singleton).filter
        (fun ch => Py.Str.isalnum ch || Py.Str.contains "-_" ch) =
      (s.toList.filter AutoSE.Session.Store.safeChar).map String.singleton := by
    rw [List.filter_map]
    have e : ((fun ch => Py.Str.isalnum ch || Py.Str.contains "-_" ch) ∘ String.singleton) =
        AutoSE.Session.Store.safeChar := by
      funext c
      simp only [Function.comp, Py.Str.isalnum_singleton, Py.Str.contains_dash_underscore,
        AutoSE.Session.Store.safeChar, Bool.or_assoc]
    rw [e]
  have hj : Py.Str.join "" ((s.toList.filter AutoSE.Session.Store.safeChar).map String.singleton) =
      String.ofList (s.toList.filter AutoSE.Session.Store.safeChar) :=
    Py.Str.join_empty_singletons _
  unfold Py.«logic».«persistence».«_safe_id» AutoSE.Session.Store.safeId
  simp only [List.map_id', hf, hj, Py.bool_string, pure_bind, Py.Str.truthy_ofList]
  cases h : (s.toList.filter AutoSE.Session.Store.safeChar).isEmpty <;> rfl

/-- DR-026.c5 on the extracted `_safe_id`: what it gives is one non-empty path component with no
`/`, `.` or `\`, so nothing derived from an id can name a file outside the sessions directory. -/
@[dr_claim "DR-026.c5"]
theorem extracted_safe_id_cannot_escape (s : String) :
    ∃ out, Py.«logic».«persistence».«_safe_id» s = pure out ∧
      '/' ∉ out.toList ∧ '.' ∉ out.toList ∧ '\\' ∉ out.toList ∧ out.toList ≠ [] :=
  ⟨_, safe_id_refines s, AutoSE.Session.Store.safe_id_cannot_escape s⟩

end AutoSE.DR.DR_026
