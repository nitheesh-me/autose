/-
DR-009 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Session
import PyExtracted.Src.Logic.Workflows.Base

namespace AutoSE.DR.DR_009

/-- DR-009.c4 and DR-030.c11 on the extracted `Turn.succeeded` and `WorkflowOutcome.succeeded`: a
turn or an outcome is a success only when it completed; one stopped for any other reason (a bound
hit, a stage failed, a stop) is not, so the runner never presents it as successful. -/
@[dr_claim "DR-009.c4" "DR-030.c11"]
theorem extracted_success_only_completed (t : Py.«logic».«session».«Turn»)
    (o : Py.«logic».«workflows».«base».«WorkflowOutcome») :
    Py.«logic».«session».«Turn».«succeeded» t = pure (t.stop_reason == "completed") ∧
    Py.«logic».«workflows».«base».«WorkflowOutcome».«succeeded» o =
      pure (o.stop_reason == "completed") :=
  ⟨by simp [Py.«logic».«session».«Turn».«succeeded»],
   by simp [Py.«logic».«workflows».«base».«WorkflowOutcome».«succeeded»]⟩

end AutoSE.DR.DR_009
