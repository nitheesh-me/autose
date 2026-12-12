/-
DR-020: Request Minimal Reasoning Effort for the Classification Call.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.AgentLoop.Prompts
import AutoSEModel.AgentLoop.Stream

namespace AutoSE.DR.DR_020

/-- "sent as the standard OpenAI `reasoning_effort` field when set and omitted entirely otherwise." (DR-020.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.effort_sent_iff_set

/-- "`TaskClassifier` sets `reasoning_effort="none"` on its one call. No other caller does" (DR-020.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.only_classifier_sets_effort

/-- "The reasoning-channel scan added to `TaskClassifier._read()` stays as a second line of defence for providers that do not honour `reasoning_effort`" (DR-020.c3) -/
def c3 : Prop := type_of% @AutoSE.AgentLoop.reasoning_scan_second

/-- DR-020 decides: the classification call, and only it, asks for no reasoning, through an optional
`reasoning_effort` field that is sent only when set; the reasoning-channel scan stays as the
fallback for providers that ignore it. -/
def spec : Prop := c1 ∧ c2 ∧ c3

/-- **DR-020**, the headline. -/
@[dr_claim "DR-020"]
theorem holds : spec :=
  ⟨@AutoSE.AgentLoop.effort_sent_iff_set, @AutoSE.AgentLoop.only_classifier_sets_effort, @AutoSE.AgentLoop.reasoning_scan_second⟩

end AutoSE.DR.DR_020

