/-
DR-044: Approvals Are Answered Inline, Listed Under "Needs You", and Can Be Granted for the Session.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`.

Three rules were superseded. Each is stated as written beside its successor, and the conflict is
proved: c3 (a session yes covers the whole tool) against DR-048.c11 (it covers only the approved
command), c5 (allowances are per session, never global) against DR-057.c8 (a rule can be made
workspace-wide, shown on the model's `addAllowance`), and c7 (allowances are not stored with the session) against DR-057.c1 (every
change is saved with it).

Registered out of scope in `spec/claims/DR-044.toml`, with their reasons:
* DR-044.c2: Browser rendering behaviour.
* DR-044.c3: Superseded by DR-048: a session yes now covers calls like the one answered (same command words, host), not the whole tool; see DR-048.c2-c8.
* DR-044.c5: Superseded by DR-057: allowances are saved with the session and can be workspace-wide; the per-session dict, revoke and scope are DR-048.c10 and DR-057.c8.
* DR-044.c7: Superseded by DR-057: a session's rules are saved with it (sealed) and restored on resume; see DR-057.c1, DR-057.c2.
-/
import AutoSEModel.Approval.BridgeClaims
import AutoSEModel.Approval.GateClaims
import AutoSEModel.Approval.Tui
import AutoSEModel.DR.DR048
import AutoSEModel.DR.DR057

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

open AutoSE.Approval in
/-- "Answering with `scope: \"session\"` approves the call and records the tool on that session;
later calls of that tool in that session are allowed without asking." (DR-044.c3, as written;
superseded by DR-048): holding an allowance for a tool covers every later call of it. -/
def sessionYesCoversTool : Prop :=
  ∀ (url : Url) (r : Req) (held : List Allow), (∃ a ∈ held, a.tool = r.tool) →
    (standingFor url r held).isSome

open AutoSE.Approval in
/-- DR-044.c3 as written and DR-048.c11 cannot both hold: an allowance for `pytest` does not cover
`ls`. -/
theorem whole_tool_superseded : ¬ (sessionYesCoversTool ∧ DR_048.c11) := by
  rintro ⟨h, h11⟩
  have hs := h noUrl { tool := "run_command", command := some "ls" } [⟨"run_command", "pytest"⟩]
    ⟨_, List.mem_singleton_self _, rfl⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hm, c, hc, -, -, hp⟩ := h11 noUrl _ _ a rfl ha
  simp only [List.mem_singleton] at hm
  simp only [Option.some.injEq] at hc
  subst hm; subst hc
  revert hp; decide +kernel

open AutoSE.Approval in
/-- "Allowances are per session and per tool, never global" (DR-044.c5, as written; superseded
by DR-057): adding one never changes the workspace's rules. -/
def allowancesNeverGlobal : Prop :=
  ∀ (b b' : Bridge.Bridge) (lid : Nat) (tool pattern scope : String),
    Bridge.addAllowance noUrl b lid tool pattern scope = .ok b' → b'.ws = b.ws

open AutoSE.Approval in
/-- DR-044.c5 as written cannot hold of the code DR-057 brought: adding a rule with scope
`"workspace"` (DR-057.c8) changes the workspace's rules. -/
theorem never_global_superseded : ¬ allowancesNeverGlobal := by
  intro h
  let b : Bridge.Bridge := { lives := [{ id := 1, allowances := [] }] }
  have hw : (match Bridge.addAllowance noUrl b 1 "run_command" "pytest" "workspace" with
      | .ok b' => b'.ws != b.ws | .error _ => false) = true := by decide +kernel
  revert hw
  cases hc : Bridge.addAllowance noUrl b 1 "run_command" "pytest" "workspace" with
  | error e => simp
  | ok b' => simp [h b b' 1 "run_command" "pytest" "workspace" hc]

open AutoSE.Approval in
/-- "Allowances are not stored with the session: a resumed session asks again." (DR-044.c7, as
written; superseded by DR-057): at the end of a turn the session's record holds no rules. -/
def allowancesNotStored : Prop :=
  ∀ (s : Saved.Sess) (as : List Allow), (Saved.finishTurn (Saved.keepAllowances s as)).disk = none

/-- DR-044.c7 as written and DR-057.c1 cannot both hold. -/
theorem not_stored_superseded : ¬ (allowancesNotStored ∧ DR_057.c1) := by
  rintro ⟨h, h1⟩
  have := (h1 {} []).2.1
  rw [h {} []] at this
  cases this

/-- DR-044 decides: a waiting call is answered where it is shown, with a reason going back on a
refusal, and every answer is recorded; a stop refuses every call still waiting, in the dashboard
and the terminal, whatever answer comes after it. -/
def spec : Prop := c1 ∧ c4 ∧ c6 ∧ c9 ∧ c8

/-- **DR-044**, the headline. -/
@[dr_claim "DR-044"]
theorem holds : spec :=
  ⟨@AutoSE.Approval.Bridge.refusal_reason_reaches_model, @AutoSE.Approval.Gate.request_and_answer_recorded, @AutoSE.Approval.Bridge.stop_refuses_late_allow, @AutoSE.Approval.Bridge.stop_refuses_late_allow, @AutoSE.Approval.Tui.stop_at_the_prompt_refuses⟩

end AutoSE.DR.DR_044

