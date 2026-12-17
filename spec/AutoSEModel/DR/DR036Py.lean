/-
DR-036 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Providers.Credentials
import AutoSEModel.Py.StrLemmas
import PyExtracted.Src.Logic.Credentials

namespace AutoSE.DR.DR_036

open AutoSE.Providers.Credentials in
/-- The extracted `mask_key` is the model's `maskKey`. -/
@[py_refines "logic.credentials.mask_key"]
theorem mask_key_refines (k : List Char) :
    Py.«logic».«credentials».«mask_key» (String.ofList k) = pure (String.ofList (maskKey k)) := by
  unfold Py.«logic».«credentials».«mask_key» maskKey
  simp only [Py.bool_string, pure_bind]
  rw [Py.Str.truthy_ofList]
  cases hk : k.isEmpty
  · have hne : k ≠ [] := by simpa using hk
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Py.len_string,
      String.length_ofList, pure_bind]
    by_cases h12 : 12 ≤ k.length
    · have : ((k.length : Int) ≥ 12) := by omega
      simp only [this, decide_true, ↓reduceIte, h12]
      rw [show (-4 : Int) = -((4 : Nat) : Int) from rfl, Py.Str.slice_neg_tail k 4 (by omega) (by omega)]
      simp [bullets]
      rfl
    · have : ¬ ((k.length : Int) ≥ 12) := by omega
      simp only [this, decide_false, h12, ↓reduceIte, List.append_nil]
      simp [bullets]
  · simp at hk; subst hk; rfl

open AutoSE.Providers.Credentials in
/-- DR-036.c3 on the extracted `mask_key`: a key of 12 characters or more shows only its last four
behind `••••`, and a shorter one nothing behind them. -/
@[dr_claim "DR-036.c3"]
theorem extracted_mask_shows_at_most_the_tail (k : List Char) (h : k ≠ []) :
    (k.length < 12 → Py.«logic».«credentials».«mask_key» (String.ofList k) = pure "••••") ∧
    (12 ≤ k.length → Py.«logic».«credentials».«mask_key» (String.ofList k) =
      pure ("••••" ++ String.ofList (k.drop (k.length - 4)))) := by
  rw [mask_key_refines]
  have := mask_shows_at_most_the_tail k h
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rw [this.1 hl]; rfl
  · rw [(this.2 hl).1, String.ofList_append]; rfl

end AutoSE.DR.DR_036
