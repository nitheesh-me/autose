/-
Bridges (`@[py_refines]`) for the extracted Python's fixed values: tables and the values a
constructor makes from nothing. Each says the translated definition (`spec/PyExtracted`) gives what
the model's mirror gives, so every claim proved with the mirror holds of the translated code.
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import AutoSEModel.Tier
import AutoSEModel.Approval.Gate
import AutoSEModel.Pipeline.Review
import PyExtracted.Src.Logic.Tiers
import PyExtracted.Src.Logic.Common.Approval
import PyExtracted.Src.Logic.Workflows.Review

namespace AutoSE.Bridge.Values

/-- A tier's name, as `logic.tiers` spells it (`SPARK`, `CRAFT`, `FORGE`). -/
def tierName : AutoSE.Tier → String
  | .spark => Py.«logic».«tiers».«SPARK»
  | .craft => Py.«logic».«tiers».«CRAFT»
  | .forge => Py.«logic».«tiers».«FORGE»

/-- `TIER_RANK` holds exactly the three tiers, each at the rank the model orders tiers by. -/
@[py_refines "logic.tiers.TIER_RANK"]
theorem tier_rank :
    (∀ t : AutoSE.Tier, Py.«logic».«tiers».«TIER_RANK».get? (tierName t) = some (t.rank : Int)) ∧
    Py.«logic».«tiers».«TIER_RANK».entries.length = 3 := by
  refine ⟨fun t => ?_, ?_⟩
  · cases t <;> decide +kernel
  · decide +kernel

/-- `ApprovalPolicy.default()` gates the model's default tools, and changes nothing else. -/
@[py_refines "logic.common.approval.ApprovalPolicy.default"]
theorem approval_policy_default (w : Py.World) :
    Py.run Py.«logic».«common».«approval».«ApprovalPolicy».«default» w =
      some (.ok { «tools» := AutoSE.Approval.Gate.Policy.default.tools }, w) := by
  have h : Py.«logic».«common».«approval».«APPROVAL_REQUIRED_TOOLS» =
      AutoSE.Approval.Gate.Policy.default.tools := by decide +kernel
  simp only [Py.«logic».«common».«approval».«ApprovalPolicy».«default», h]
  rfl

/-- `PlanDecision.approve()` is the model's approval, field for field, and changes nothing else. -/
@[py_refines "logic.workflows.review.PlanDecision.approve"]
theorem plan_decision_approve (w : Py.World) :
    Py.run Py.«logic».«workflows».«review».«PlanDecision».«approve» w =
      some (.ok { «action» := AutoSE.Pipeline.Runner.PlanDecision.approve.action,
                  «feedback» := AutoSE.Pipeline.Runner.PlanDecision.approve.feedback,
                  «plan» := AutoSE.Pipeline.Runner.PlanDecision.approve.plan }, w) := rfl

end AutoSE.Bridge.Values
