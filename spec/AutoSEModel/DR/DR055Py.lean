/-
DR-055 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Common.Trace

namespace AutoSE.DR.DR_055

/-- "Per tool call: the tool, its arguments, the stage, `done` / `failed` / `refused`, the elapsed
milliseconds, and the result preview the event carried." (DR-055.c9): a stored step keeps those
keys, and its status is one of the three. -/
@[dr_claim "DR-055.c9"]
theorem step_keeps_what_the_event_carried :
    (["tool", "args", "stage", "status", "elapsed_ms", "preview"].all
      (· ∈ Py.«logic».«common».«trace».«_TOOL_KEYS»)) = true ∧
    Py.«logic».«common».«trace».«_STEP_STATUSES» = ["done", "failed", "refused"] := by
  decide +kernel

end AutoSE.DR.DR_055
