/-
DR-012 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Approval.Gate
import PyExtracted.Src.Logic.Common.Approval

namespace AutoSE.DR.DR_012

set_option maxRecDepth 100000 in
/-- The extracted `APPROVAL_REQUIRED_TOOLS` is the model's list. -/
theorem approval_tools_refine :
    Py.«logic».«common».«approval».«APPROVAL_REQUIRED_TOOLS» = AutoSE.Approval.Gate.approvalRequired := by
  decide +kernel

/-- DR-012.c1 on the extracted definitions: one set, `run_command`, `web_search` and `fetch_url`,
defined once, and `requires_approval` is membership in it, as the model's `requiresApproval`. -/
@[dr_claim "DR-012.c1"]
theorem extracted_requires_approval (t : String) :
    Py.«logic».«common».«approval».«APPROVAL_REQUIRED_TOOLS» = ["run_command", "web_search", "fetch_url"] ∧
    Py.«logic».«common».«approval».«requires_approval» t =
      pure (AutoSE.Approval.Gate.requiresApproval t) := by
  refine ⟨approval_tools_refine, ?_⟩
  simp [Py.«logic».«common».«approval».«requires_approval», approval_tools_refine,
    AutoSE.Approval.Gate.requiresApproval]

end AutoSE.DR.DR_012
