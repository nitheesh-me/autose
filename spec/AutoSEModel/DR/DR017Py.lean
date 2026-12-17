/-
DR-017 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`): the extracted
`_resolve_target`, on stage names, gives what the model's `resolveTarget` gives
(`AutoSEModel/Verdict.lean`).
-/
import AutoSEModel.Verdict
import PyExtracted.Src.Logic.Workflows.Verdict

namespace AutoSE.DR.DR_017
open AutoSE

/-- A stage as the Python names it. -/
def sname : Stage → String
  | .design => "design" | .plan => "plan" | .execute => "execute" | .validate => "validate"
theorem sname_inj : ∀ a b, sname a = sname b → a = b := by
  intro a b; cases a <;> cases b <;> simp [sname]
theorem contains_map (av : List Stage) (s : Stage) : (av.map sname).contains (sname s) = decide (s ∈ av) := by
  induction av with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.contains_cons, ih, List.mem_cons]
    by_cases h : s = x
    · subst h; simp
    · have : (sname s == sname x) = false := by
        simp; intro e; exact h (sname_inj _ _ e)
      simp [this, h]
theorem resolve_target_refines (s : Stage) (av : List Stage) :
    Py.«logic».«workflows».«verdict».«_resolve_target» (sname s) (av.map sname) = pure (sname (resolveTarget (some s) av)) := by
  have hs : Py.truthy (sname s) = true := by cases s <;> decide
  have tv : ∀ b : Bool, Py.Value.truthy (Py.toValue b) = b := fun _ => rfl
  have d1 := contains_map av s
  have d2 : (av.map sname).contains "execute" = decide (Stage.execute ∈ av) := contains_map av .execute
  unfold Py.«logic».«workflows».«verdict».«_resolve_target» resolveTarget
  simp only [Py.bool_string, Py.bool_list, Py.bool_value, pure_bind, hs, ite_true, tv, d1, d2]
  by_cases h1 : s ∈ av
  · simp only [h1, decide_true, Bool.and_self, ite_true]
  · simp only [h1, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
    by_cases h2 : Stage.execute ∈ av
    · simp only [h2, decide_true, ite_true]; rfl
    · simp only [h2, decide_false, Bool.false_eq_true, ite_false]
      cases av with
      | nil => rfl
      | cons x xs =>
        have ht : Py.truthy (List.map sname (x :: xs)) = true := rfl
        simp only [ht, ite_true]
        simp [Py.List.getItem, Py.normIndex]

/-- DR-017.c12 on the extracted definition: a loopback naming a stage the tier does not have goes
to Execute, or to the tier's first stage when it has no Execute. -/
@[dr_claim "DR-017.c12"]
theorem extracted_missing_stage_goes_to_execute (s : Stage) (av : List Stage) (h : s ∉ av) :
    Py.«logic».«workflows».«verdict».«_resolve_target» (sname s) (av.map sname) =
      pure (sname (if Stage.execute ∈ av then .execute else av.headD .execute)) := by
  rw [resolve_target_refines, missing_stage_goes_to_execute s av h]

end AutoSE.DR.DR_017
