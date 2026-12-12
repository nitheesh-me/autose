/-
DR-044: Approvals Are Answered Inline, Listed Under "Needs You", and Can Be Granted for the Session.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-044.toml`, with their reasons:
* DR-044.c2: Browser rendering behaviour.
* DR-044.c3: Superseded by DR-048: a session yes now covers calls like the one answered (same command words, host), not the whole tool; see DR-048.c2-c8.
* DR-044.c5: Superseded by DR-057: allowances are saved with the session and can be workspace-wide; the per-session dict, revoke and scope are DR-048.c10 and DR-057.c8.
* DR-044.c7: Superseded by DR-057: a session's rules are saved with it (sealed) and restored on resume; see DR-057.c1, DR-057.c2.
-/
import AutoSEModel.Approval.BridgeClaims
import AutoSEModel.Approval.GateClaims
import AutoSEModel.Approval.Tui

namespace AutoSE.DR.DR_044

/-- "an optional reason that goes back to the model on a refusal" (DR-044.c1) -/
def c1 : Prop := type_of% @AutoSE.Approval.Bridge.refusal_reason_reaches_model

/-- "The executor still records the request and the answer as events, so an allowed call is never invisible." (DR-044.c4) -/
def c4 : Prop := type_of% @AutoSE.Approval.Gate.request_and_answer_recorded

/-- "A run the person asked to stop still refuses every call (DR-030)." (DR-044.c6) -/
def c6 : Prop := type_of% @AutoSE.Approval.Bridge.stop_refuses_late_allow

/-- "In the dashboard, a call waiting in a run the person stopped is refused, and an Allow that reaches its card after the stop is refused too (409): the first answer stands." (DR-044.c9) -/
def c9 : Prop := type_of% @AutoSE.Approval.Bridge.stop_refuses_late_allow

/-- "In the terminal, a stop asked while the approval prompt is up refuses the call, whatever is typed after it: a bare Enter, `y` or `a`." (DR-044.c8) -/
def c8 : Prop := type_of% @AutoSE.Approval.Tui.stop_at_the_prompt_refuses

/-- DR-044 decides: Approvals Are Answered Inline, Listed Under "Needs You", and Can Be Granted for the Session. -/
def spec : Prop := c1 ∧ c4 ∧ c6 ∧ c9 ∧ c8

/-- **DR-044**, the headline. -/
@[dr_claim "DR-044"]
theorem holds : spec :=
  ⟨@AutoSE.Approval.Bridge.refusal_reason_reaches_model, @AutoSE.Approval.Gate.request_and_answer_recorded, @AutoSE.Approval.Bridge.stop_refuses_late_allow, @AutoSE.Approval.Bridge.stop_refuses_late_allow, @AutoSE.Approval.Tui.stop_at_the_prompt_refuses⟩

end AutoSE.DR.DR_044

