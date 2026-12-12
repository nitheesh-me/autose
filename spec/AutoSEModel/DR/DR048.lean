/-
DR-048: "Allow for This Session" Covers Calls Like This One, Not the Whole Tool.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-048.toml`, with their reasons:
* DR-048.c2: Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies.
* DR-048.c3: Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies.
* DR-048.c4: Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies.
* DR-048.c5: Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies.
-/
import AutoSEModel.Approval.BridgeClaims
import AutoSEModel.Approval.Facts
import AutoSEModel.Approval.NoSandbox
import AutoSEModel.Approval.OfferClaims
import AutoSEModel.Approval.Rules
import AutoSEModel.Approval.Tui

namespace AutoSE.DR.DR_048

/-- "One rule, in `logic/`, read by every adapter: `offer_for(request)` returns what a standing yes for this call would cover, or why it can only be answered once." (DR-048.c1) -/
def c1 : Prop := type_of% @AutoSE.Approval.Facts.one_offer_rule

/-- "**Page fetches** are covered by host: "pages on docs.python.org"." (DR-048.c6) -/
def c6 : Prop := type_of% @AutoSE.Approval.fetch_covered_by_host

/-- "**Other gated tools** (`web_search`, and the edit tools when a workspace gates them) are covered as a whole, as before." (DR-048.c7) -/
def c7 : Prop := type_of% @AutoSE.Approval.other_tools_whole

/-- "Allowing answers any waiting call the new allowance covers." (DR-048.c8) -/
def c8 : Prop := type_of% @AutoSE.Approval.Bridge.allowing_answers_waiting

/-- "In the terminal, `a` on a call with no offer runs it once and says why the next one will still ask." (DR-048.c9) -/
def c9 : Prop := type_of% @AutoSE.Approval.Tui.always_without_offer_runs_once

/-- "Every allowed call is still recorded as an approval event, and the chips show what runs unasked, with one-click revoke." (DR-048.c10) -/
def c10 : Prop := type_of% @AutoSE.Approval.Bridge.allowed_recorded_and_revocable

/-- "An allowance only admits the approved command: a later command is covered only when its text, normalised, is the text that was approved (the ends stripped and, on a single line, each run of spaces and tabs outside quotes and comments made one space). A call with a `cwd` other than the workspace root (absent, empty or `.`) gets no standing yes, since an allowance holds only the command's text." (DR-048.c11) -/
def c11 : Prop := type_of% @AutoSE.Approval.allowance_admits_only_approved

/-- "A command with a shell expansion whose result is not in its text is only once, and no allowance covers it: outside quotes `$`, a backtick, `*`, `?`, `[`, `{`, `~`, `\`, `!`, `<(`, `>(`, `@(`, `+(`, `<<` (a here-document) or `((` (arithmetic); inside double quotes `$`, a backtick or `\`." (DR-048.c12) -/
def c12 : Prop := type_of% @AutoSE.Approval.expansion_is_only_once

/-- "A rule written by hand is held to the same rule: it is the allowance a card for that command would give, so it covers exactly the command it names." (DR-048.c13) -/
def c13 : Prop := type_of% @AutoSE.Approval.rule_is_the_exact_command

/-- "A saved command rule keeps its format and now means exactly that command: a rule `pytest` covers `pytest`, not `pytest -q`." (DR-048.c14) -/
def c14 : Prop := type_of% @AutoSE.Approval.saved_rule_means_exactly

/-- "Without a sandbox, no allowance admits a `run_command` call: `offer_for` gives a command no standing yes, with the reason "commands do not run in a sandbox here, so every command is shown to you", and `standing_for` finds none for it, whatever allowances are held." (DR-048.c15) -/
def c15 : Prop := type_of% @AutoSE.Approval.NoSandbox.no_allowance_admits_a_command

/-- "A rule written by hand is still checked against the command's text alone, so rules are kept and cover their command again once a sandbox is there." (DR-048.c16) -/
def c16 : Prop := type_of% @AutoSE.Approval.NoSandbox.rules_kept_without_a_sandbox

/-- DR-048 decides: "Allow for This Session" Covers Calls Like This One, Not the Whole Tool. -/
def spec : Prop := c1 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10 ∧ c11 ∧ c12 ∧ c13 ∧ c14 ∧ c15 ∧ c16

/-- **DR-048**, the headline. -/
@[dr_claim "DR-048"]
theorem holds : spec :=
  ⟨@AutoSE.Approval.Facts.one_offer_rule, @AutoSE.Approval.fetch_covered_by_host, @AutoSE.Approval.other_tools_whole, @AutoSE.Approval.Bridge.allowing_answers_waiting, @AutoSE.Approval.Tui.always_without_offer_runs_once, @AutoSE.Approval.Bridge.allowed_recorded_and_revocable, @AutoSE.Approval.allowance_admits_only_approved, @AutoSE.Approval.expansion_is_only_once, @AutoSE.Approval.rule_is_the_exact_command, @AutoSE.Approval.saved_rule_means_exactly, @AutoSE.Approval.NoSandbox.no_allowance_admits_a_command, @AutoSE.Approval.NoSandbox.rules_kept_without_a_sandbox⟩

end AutoSE.DR.DR_048

