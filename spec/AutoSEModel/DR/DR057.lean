/-
DR-057: Allow Rules That Last: Saved With the Session, and for a Workspace.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-057.toml`, with their reasons:
* DR-057.c5: Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies.

DR-057.c5 (rules of today's matching dropped) was superseded by DR-048's amendment: stated as
written and refuted (`risky_rules_superseded`).
-/
import AutoSEModel.Approval.BridgeClaims
import AutoSEModel.Approval.Facts
import AutoSEModel.Approval.Rules
import AutoSEModel.Approval.Saved

namespace AutoSE.DR.DR_057

/-- "Every change, from a question card, the Allowed page or the terminal's `a`, is saved at once when the session is already on disk, else with its first turn." (DR-057.c1) -/
def c1 : Prop := type_of% @AutoSE.Approval.Saved.change_saved

/-- "its rules are sealed with an HMAC over the workspace path, the session id and the rules, made with a key kept in the user's config directory. A session whose rules do not match their seal (one that came in a clone, was edited by hand, or was saved on another computer) reopens with none of them, and says so." (DR-057.c2) -/
def c2 : Prop := type_of% @AutoSE.Approval.Saved.seal_guards_rules

/-- "They live in `<user config dir>/allowances.json`, keyed by the workspace's resolved path, never in the workspace" (DR-057.c3) -/
def c3 : Prop := type_of% @AutoSE.Approval.Saved.rules_never_from_workspace

/-- "Every read goes back to the file, so a rule added in the dashboard reaches a terminal open on the same workspace at its next question." (DR-057.c4) -/
def c4 : Prop := type_of% @AutoSE.Approval.Saved.next_question_reads_file

/-- "A call runs without asking when `standing_for(request, session rules + workspace rules)` covers it: in the dashboard's `_ask`, for calls already waiting when a rule is added, and in the terminal gate. A chain may be covered by parts from both." (DR-057.c6) -/
def c6 : Prop := type_of% @AutoSE.Approval.Bridge.session_plus_workspace

/-- "Scheduled and watched runs (DR-047) do not use workspace rules: their gated calls are still refused unless the dashboard was started with `--yes`." (DR-057.c7) -/
def c7 : Prop := type_of% @AutoSE.Approval.Bridge.unattended_ignore_workspace

/-- "`POST /api/allowances` takes `scope` (`"session"`, the default, or `"workspace"`) for add and revoke. Adding a session's own rule for the workspace moves it there" (DR-057.c8) -/
def c8 : Prop := type_of% @AutoSE.Approval.Bridge.workspace_scope_moves_rule

/-- "The terminal has no command to add a workspace rule; it honours them and lists them in `/tools`." (DR-057.c9) -/
def c9 : Prop := type_of% @AutoSE.Approval.Facts.terminal_reads_workspace_rules

/-- "Now a rules file that resolves inside the workspace is never used: no workspace rule is read from it or saved to it, and session rules are neither sealed nor restored, with a note saying why." (DR-057.c10) -/
def c10 : Prop := type_of% @AutoSE.Approval.Saved.inside_rules_file_unused

/-- "Separately, `write_file`, `edit_file`, `read_file` and `search_files` refuse any path in AutoSE's own settings folder (the user's config directory), also when it is spelled in another case or Unicode form or reached by another name, so the agent can neither write the rules, `config.yaml` or the stored keys there nor read the key that seals session rules for every workspace. `git_diff` refuses a path there too, and checks every file a diff covers (listed raw by git, then matched as the edit and read tools match it) and leaves out those in the folder, so a repository that tracks the folder (a dotfiles repository at the home directory, the workspace at or below it) cannot show them whatever pathspec reaches git." (DR-057.c11) -/
def c11 : Prop := type_of% @AutoSE.Approval.Saved.settings_folder_not_writable

/-- "A stored rule still goes through `allowance_for_rule` and must come back exactly as written; under DR-048's amended rule a command rule means exactly that command, and one that expands something (`rm *`) is dropped with its reason." (DR-057.c12) -/
def c12 : Prop := type_of% @AutoSE.Approval.stored_rules_rechecked

open AutoSE.Approval in
/-- "A rule today's rules would refuse (`rm`, a wrapper, a tidied URL) is dropped with its reason,
not trusted." (DR-057.c5, as written; superseded by DR-048's 2026-12-12 amendment): a stored
`rm` or `sudo` rule is refused. -/
def riskyRulesDropped : Prop :=
  ["rm build.log", "sudo ls"].all fun c => (allowanceForRule noUrl "run_command" c).toOption.isNone

/-- DR-057.c5 as written fails of the amended code: a rule covers exactly its command, so an
`rm` or `sudo` rule is kept. -/
theorem risky_rules_superseded : ¬ riskyRulesDropped := by
  unfold riskyRulesDropped; decide +kernel

/-- DR-057 decides: allowances are kept: a session's rules are saved with it at once and sealed
with an HMAC, so rules that came in a clone or were edited by hand are dropped, and every stored
rule must come back exactly as DR-048 would give it; workspace rules live in the user's config
directory keyed by workspace, are read fresh every time and are never in the workspace (a rules
file inside it is never used, and the file tools refuse the settings folder); a call covered by
session or workspace rules runs unasked, except in scheduled and watched runs; and the dashboard
adds and revokes per scope while the terminal honours and lists workspace rules without adding
them. -/
def spec : Prop := (c1 ∧ c2 ∧ c12) ∧ (c3 ∧ c4 ∧ c10 ∧ c11) ∧ (c6 ∧ c7) ∧ (c8 ∧ c9)

/-- **DR-057**, the headline. -/
@[dr_claim "DR-057"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Approval.Saved.change_saved, @AutoSE.Approval.Saved.seal_guards_rules, @AutoSE.Approval.stored_rules_rechecked⟩, ⟨@AutoSE.Approval.Saved.rules_never_from_workspace, @AutoSE.Approval.Saved.next_question_reads_file, @AutoSE.Approval.Saved.inside_rules_file_unused, @AutoSE.Approval.Saved.settings_folder_not_writable⟩, ⟨@AutoSE.Approval.Bridge.session_plus_workspace, @AutoSE.Approval.Bridge.unattended_ignore_workspace⟩, ⟨@AutoSE.Approval.Bridge.workspace_scope_moves_rule, @AutoSE.Approval.Facts.terminal_reads_workspace_rules⟩⟩

end AutoSE.DR.DR_057

