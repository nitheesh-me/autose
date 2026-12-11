/-
Spark's one-file rule and the approval gate (#200, DR-003.c10).

`ToolExecutor.execute` asks a tool's `precheck` (`Tool.precheck`, #200) before anything else; a
call it refuses is answered with that refusal and never put to the gate. Spark's `edit_file` is
`OneFileEdits`, whose precheck is `sparkEdit`'s refusal (`AutoSE.Pipeline.Facts.sparkEdit`). Before
#200 the refusal came from the handler, after the gate had asked.
-/
import AutoSEModel.Approval.Gate
import AutoSEModel.Pipeline.Facts

namespace AutoSE.Pipeline.SparkGate

open AutoSE.Approval.Gate
open AutoSE.Pipeline.Facts (sparkEdit)

/-- `ToolExecutor.execute` with the tool's precheck: `refused` is whether it refuses this call.
A refused call emits `tool_called` and `tool_completed` around the refusal, as a handler's own
refusal does, with no approval events and without running the handler. -/
@[py_mirror "logic.common.execution.ToolExecutor.execute"
  "logic.common.execution.ToolExecutor._precheck"]
def executeChecked (refused : Bool) (tools : List String) (policy : Policy) (gate : Option Gate)
    (call : Call) : Result × List Ev :=
  if tools.contains call.name && !call.parseError && refused then
    (⟨true, true, none⟩, [.toolCalled call.name (filtered call.args), .toolCompleted call.name])
  else execute tools policy gate call

/-- A call the precheck lets through is executed exactly as before: every gate claim carries
over. -/
theorem unrefused_is_execute (tools : List String) (policy : Policy) (gate : Option Gate)
    (call : Call) : executeChecked false tools policy gate call = execute tools policy gate call := by
  simp [executeChecked]

/-- Whatever the precheck says, a call whose handler runs is run exactly as `Gate.execute` runs it:
a refused call never runs its handler, so every DR-012 claim about what runs, and after which
approval, holds of `executeChecked` too. -/
theorem runs_only_as_execute (refused : Bool) (tools : List String) (policy : Policy)
    (gate : Option Gate) (call : Call)
    (h : ∃ a, Ev.handlerRan call.name a ∈ (executeChecked refused tools policy gate call).2) :
    executeChecked refused tools policy gate call = execute tools policy gate call := by
  unfold executeChecked at h ⊢
  split
  · rename_i hr
    rw [if_pos hr] at h
    obtain ⟨a, ha⟩ := h
    simp at ha
  · rfl

/-- Before #200, with edit approval on: the gate asked about the edit to a second file, and the
person approved it, before the handler refused it. -/
theorem asked_before_refusing_before (gate : Gate) (args : Args)
    (hg : ∀ r, gate r = .decides ⟨true, ""⟩) :
    ((execute ["edit_file"] (Policy.resolve true) (some gate) ⟨"edit_file", args, false⟩).2.any
      fun e => match e with | .approvalRequested .. => true | _ => false) = true := by
  simp [execute, Policy.requires, Policy.resolve, decisionOf, hg, resolveApproval, editApproval]

/-- DR-003, amended for #200: "The refusal comes before the approval gate: with
`approval.require_edit_approval: true`, an edit to a second file is refused without asking the
person, since no answer would let it run." Once a spark turn has changed a file, `sparkEdit`
refuses an edit to another one; the executor, given that refusal as the precheck, answers the call
with `tool_called` and `tool_completed` only: no `approval_requested`, whatever the gate and the
policy, and the handler does not run. -/
@[dr_claim "DR-003.c10"]
theorem second_file_refused_before_the_gate (changed : List String) (file : String) (ok : Bool)
    (hfull : 1 ≤ changed.length) (hnew : file ∉ changed) (tools : List String) (policy : Policy)
    (gate : Option Gate) (args : Args) (htool : "edit_file" ∈ tools) :
    (sparkEdit 1 changed file ok).1 = false ∧
    (executeChecked (!(sparkEdit 1 changed file ok).1) tools policy gate
        ⟨"edit_file", args, false⟩).2 =
      [.toolCalled "edit_file" (filtered args), .toolCompleted "edit_file"] := by
  have h : (sparkEdit 1 changed file ok).1 = false := by
    simp [sparkEdit, hfull, hnew]
  refine ⟨h, ?_⟩
  rw [h]
  simp [executeChecked, htool]

end AutoSE.Pipeline.SparkGate
