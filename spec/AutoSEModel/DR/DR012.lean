/-
DR-012: Approval-Gated Execution for Side-Effecting and Network Tools.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Approval.Config
import AutoSEModel.Approval.Facts
import AutoSEModel.Approval.GateClaims
import AutoSEModel.Approval.Tui
import AutoSEModel.DR.DR012Py

namespace AutoSE.DR.DR_012

/-- "A single, shared set of **approval-required tools** — currently `run_command`, `web_search`, and `fetch_url` — is defined once in the shared agent/tool layer and read by every client, never re-declared or re-decided per adapter." (DR-012.c1) -/
def c1 : Prop := type_of% @AutoSE.Approval.Facts.gated_set_defined_once

/-- "The client must surface the concrete call — the tool name and its actual arguments (the exact shell command; the exact query/URL) — to the user, not a generic "a tool wants to run" notice." (DR-012.c2) -/
def c2 : Prop := type_of% @AutoSE.Approval.Gate.summary_is_the_call

/-- "Execution blocks until the user approves or denies that specific call." (DR-012.c3) -/
def c3 : Prop := type_of% @AutoSE.Approval.Gate.gated_handler_runs_only_after_yes

/-- "A denied call never reaches the underlying tool implementation; the model instead receives an explicit denial string as the tool result, so it can adapt rather than silently retry." (DR-012.c4) -/
def c4 : Prop := type_of% @AutoSE.Approval.Gate.denied_never_runs

/-- "The request and its resolution are both recorded as auditable events (e.g. `approval_requested` / `approval_resolved`)" (DR-012.c5) -/
def c5 : Prop := type_of% @AutoSE.Approval.Gate.request_and_answer_recorded

/-- "it must be a deliberate flag set by the invoking user/operator for that run — never a default, and never inferred from context." (DR-012.c6) -/
def c6 : Prop := type_of% @AutoSE.Approval.Config.workspace_file_never_grants

/-- "Now a config file in the workspace (its own `.autose/config.yaml`, or any other file in it named with `--config` or `AUTOSE_CONFIG`) cannot turn on auto-approval or say who authorized it: its `approval.auto_approve: true` and `approval.authorized_by` are ignored, with a warning, whether it is layered over another file, is the only file found, or is named explicitly." (DR-012.c7) -/
def c7 : Prop := type_of% @AutoSE.Approval.Config.workspace_grant_ignored

/-- "In the terminal, an empty answer refuses the call: a bare Enter, or a newline typed ahead while the model was still streaming, never approves it." (DR-012.c12) -/
def c12 : Prop := type_of% @AutoSE.Approval.Tui.empty_line_refuses

/-- "Auto-approval comes only from `--yes` or a file outside the workspace that the user keeps."
(DR-012.c9) -/
def c9 : Prop := type_of% @AutoSE.Approval.Config.workspace_file_never_grants

open AutoSE.Approval AutoSE.Approval.Tui in
/-- "`y` runs the call once, as before." (DR-012.c10): `y` approves this call and adds no
allowance. -/
@[dr_claim "DR-012.c10"]
theorem y_runs_once (url : Url) (g : TuiGate) (r : Req) :
    (Tui.decide url g r "y").1.approved = true ∧ (Tui.decide url g r "y").2.1 = g := by
  have h0 : strip ['y'] = ['y'] := by decide
  have h1 : String.ofList ['y'] = "y" := by decide +kernel
  have h2 : keywordOf "y" ∈ allowOnce := by decide +kernel
  simp [Tui.decide, h0, h1, h2, Gate.Decision.allow]

def c10 : Prop := type_of% @y_runs_once

/-- DR-012 decides: one shared set of tools (`run_command`, `web_search`, `fetch_url`) waits for
the person: the exact call is shown, execution blocks until it is approved or denied, a denied
call never runs and the model is told so, both sides are recorded, and approving everything is a
deliberate flag for the run, never a default, a workspace config or an empty answer. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c12 ∧ c9 ∧ c10

/-- **DR-012**, the headline. -/
@[dr_claim "DR-012"]
theorem holds : spec :=
  ⟨@AutoSE.Approval.Facts.gated_set_defined_once, @AutoSE.Approval.Gate.summary_is_the_call, @AutoSE.Approval.Gate.gated_handler_runs_only_after_yes, @AutoSE.Approval.Gate.denied_never_runs, @AutoSE.Approval.Gate.request_and_answer_recorded, @AutoSE.Approval.Config.workspace_file_never_grants, @AutoSE.Approval.Config.workspace_grant_ignored, @AutoSE.Approval.Tui.empty_line_refuses, @AutoSE.Approval.Config.workspace_file_never_grants, y_runs_once⟩

end AutoSE.DR.DR_012

