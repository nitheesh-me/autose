/-
DR-066 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import PyExtracted.Src.Logic.Common.Tools.Editing

namespace AutoSE.DR.DR_066

open Py Py.Effects

/-- DR-066.c2, c3 and c7 on the extracted `_no_change_message`: a batch whose edits change nothing
is an error (`Error: …`); it says whether that text is already in the file; if it is, it tells the
model the edit is already done and to go on, or to send a `new_str` that differs; if not, it says
so and asks for a `new_str` that differs. -/
@[dr_claim "DR-066.c2" "DR-066.c3" "DR-066.c7"]
theorem no_change_message_eq (sk : List Int) (path : String) (ap : Bool) :
    ∃ subject, Py.«logic».«common».«tools».«editing».«_no_change_message» sk path ap =
      pure (if !ap then "Error: " ++ subject ++ " identical, and that text is not in " ++ path ++
          ". If you meant to change something, send a new_str that differs."
        else "Error: " ++ subject ++ " identical, and that text is already in " ++ path ++
          ". If that is the result you want, the edit is already done: do not send it again, and go on to your next step. If you meant to change it, send a new_str that differs.") := by
  unfold Py.«logic».«common».«tools».«editing».«_no_change_message»
  simp only [Py.len_list, Py.eq_int, pure_bind]
  match sk with
  | [i] =>
    refine ⟨"edits[" ++ Py.PyStr.str i ++ "] changes nothing: its old_str and new_str are", ?_⟩
    simp [Py.List.getItem, Py.normIndex]
    cases ap <;> rfl
  | [] => exact ⟨"No edit in this batch changes anything: each old_str and new_str are", by cases ap <;> rfl⟩
  | a :: b :: rest =>
    have h : ((((a :: b :: rest).length : Nat) : Int) == 1) = false := by
      rw [beq_eq_false_iff_ne]; simp; omega
    refine ⟨"No edit in this batch changes anything: each old_str and new_str are", ?_⟩
    simp only [h, Bool.false_eq_true, ite_false]
    cases ap <;> rfl

end AutoSE.DR.DR_066
