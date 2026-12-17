/-
DR-070 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import PyExtracted.Src.Logic.Common.Agent

namespace AutoSE.DR.DR_070

open Py Py.Effects

/-- DR-070.c5 on the extracted `_may_have_changed_files`, the call that clears the failed-write
record besides a write: whatever the oracle answers, it says yes only for a shell command
(`run_command`) or a background one (`process_output`, `stop_process`); a read, a git query or a
web call never clears it. -/
@[dr_claim "DR-070.c5"]
theorem may_have_changed_only_shell (call : Py.«logic».«inference».«types».«ToolCall») (result : Value) :
    Triple (fun _ => True) (Py.«logic».«common».«agent».«_may_have_changed_files» call result)
      (fun b => b = true → call.name = "run_command" ∨ call.name ∈ ["process_output", "stop_process"])
      (fun _ => True) := by
  unfold Py.«logic».«common».«agent».«_may_have_changed_files»
  simp only [Py.eq_string]
  refine triple_bind (Q := fun _ => True) ?_ fun d _ => ?_
  · refine triple_bind (Q := fun _ => True) ?_ fun _ _ => triple_pure _ trivial
    refine triple_bind (triple_seq (triple_of_silent (silent_getAttr _ _)) fun v => quiet_bool v _ _)
      fun b _ => ?_
    split
    · exact triple_seq (triple_of_silent (silent_getAttr _ _)) fun v => quiet_bool v _ _
    · exact triple_pure _ trivial
  simp only [pure_bind]
  split
  · exact triple_pure _ (fun h => by cases h)
  split
  · rename_i _ hn; exact triple_pure _ (fun _ => Or.inl (by simpa using hn))
  split
  · rename_i _ _ hb
    have hmem : call.name ∈ ["process_output", "stop_process"] := by
      simpa [Py.«logic».«common».«tools».«BACKGROUND_TOOL_NAMES»] using hb
    refine triple_weaken (Q := fun _ => True) ?_ (fun _ _ _ => Or.inr hmem) (fun _ h => h)
    refine triple_bind (Q := fun _ => True) ?_ fun _ _ => ?_
    · refine triple_seq (triple_seq (triple_seq (triple_of_silent (silent_getAttr _ _)) fun v =>
        quiet_string v _ _) fun c => ?_) fun _ => triple_pure _ trivial
      unfold Py.«logic».«common».«agent».«_is_error_result»
      exact triple_pure _ trivial
    · split
      · exact triple_seq (triple_seq (triple_of_silent (silent_getAttr _ _)) fun v => quiet_string v _ _)
          fun _ => triple_pure _ trivial
      · exact triple_pure _ trivial
  · exact triple_pure _ (fun h => by cases h)

end AutoSE.DR.DR_070
