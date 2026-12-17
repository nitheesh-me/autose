/-
DR-021: Tuning Knobs and Prompts Live in One Repo-Local `.autose/config.yaml`.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.
c5's numbers (craft and forge defaulting to different bounds) were superseded by DR-030, which
made every bound unlimited: `different_defaults_superseded`.

-/
import AutoSEModel.Providers.Config
import AutoSEModel.Approval.Config
import AutoSEModel.Tools.Output
import AutoSEModel.Session.Limits
import AutoSEModel.DR.DR021Py
import AutoSEModel.Providers.Settings

namespace AutoSE.DR.DR_021

/-- "Every prompt gains a name and can be replaced via a `prompts:` mapping, resolved through `logic.prompt_overrides.resolve_prompt()`." (DR-021.c1) -/
def c1 : Prop := type_of% @AutoSE.Providers.Config.every_prompt_has_a_name

/-- "Every field's default is exactly the value that used to be hardcoded, so an absent or partial config changes nothing." (DR-021.c2) -/
def c2 : Prop := type_of% @AutoSE.Providers.Config.absent_or_partial_changes_nothing

/-- "Loading now always additionally layers the current directory's `.autose/config.yaml` on top of whatever the existing search found (if it is a different file), with the repo-local file's values winning on any key both set." (DR-021.c3) -/
def c3 : Prop := type_of% @AutoSE.Providers.Config.workspace_value_wins

/-- "Network-tool bounds (`web_search`/`fetch_url`'s timeouts, byte caps, and SSRF-relevant address checks) are deliberately **not** exposed here" (DR-021.c4) -/
def c4 : Prop := type_of% @AutoSE.Providers.Config.network_bounds_not_tunable

/-- "`craft` and `forge` keep their intentionally different bounds (30 vs 40 tool rounds, 3600s vs 7200s, etc.) as separate config sections" (DR-021.c5) -/
def c5 : Prop := type_of% @AutoSE.Providers.Config.craft_and_forge_separate

/-- "a badly-typed override fails with a `ConfigurationError` naming the section and key" (DR-021.c6) -/
def c6 : Prop := type_of% @AutoSE.Providers.Config.badly_typed_override_refused

/-- "The `session` section gains `max_exchange_chars` (default 100,000), the size each stored prompt and answer in session memory is cut to (DR-004)." (DR-021.c7) -/
def c7 : Prop := type_of% @AutoSE.Providers.Config.session_section_has_exchange_cap

/-- "`tuning.tool_output.max_chars` has a floor of 300 characters (DR-011): a smaller value is raised to it, as a count below 1 is raised to 1." (DR-021.c8) -/
def c8 : Prop := type_of% @AutoSE.Tools.Output.limit_at_least_floor

/-- "Now when the address in use comes only from a workspace's own `.autose/config.yaml` and is not the provider's usual address, no key of the user's is sent to it: only a key that file itself gives, and otherwise none, with a warning." (DR-021.c9) -/
def c9 : Prop := type_of% @AutoSE.Providers.Config.workspace_address_gets_no_user_key

/-- The numbers in DR-021.c5, as written: `craft` and `forge` default to different bounds
(30 vs 40 tool rounds, 3600 s vs 7200 s). DR-030 made every bound unlimited by default, so the
sections stay separate (c5, proved) but their defaults are now the same. -/
def defaultsDiffer : Prop :=
  Session.Limits.tierBoundDefaults.lookup "craft" ≠ Session.Limits.tierBoundDefaults.lookup "forge"

/-- DR-021.c5's different defaults, as written, cannot hold beside DR-030.c5: both tiers default
to `-1` (unlimited) for every bound. -/
theorem different_defaults_superseded : ¬ defaultsDiffer := by
  unfold defaultsDiffer; decide

/-- "Its `approval.auto_approve: true` and `approval.authorized_by` are ignored" (DR-021.c10) -/
def c10 : Prop := type_of% @AutoSE.Approval.Config.workspace_grant_ignored

open AutoSE.Providers.Config in
/-- "An address from the user's own config file or `AUTOSE_BASE_URL` gets the key as before."
(DR-021.c11): with `AUTOSE_BASE_URL` set, or when the address in use is not the one the workspace
file named, the key in use is sent unchanged. -/
@[dr_claim "DR-021.c11"]
theorem user_address_keeps_key (key wsUrl url usual wsKey : String) :
    withholdKey true key wsUrl url usual wsKey = key ∧
    ((wsUrl = "" ∨ wsUrl ≠ url) → withholdKey false key wsUrl url usual wsKey = key) := by
  refine ⟨by simp [withholdKey], fun h => ?_⟩
  unfold withholdKey
  by_cases hk : key = ""
  · simp [hk]
  · rcases h with h | h
    · simp [hk, h]
    · have : (wsUrl != url) = true := by simpa using h
      simp [hk, this]

def c11 : Prop := type_of% @user_address_keeps_key

/-- "Each keeps its default, so a config file that does not name one behaves as before." (DR-021.c12) -/
def c12 : Prop := type_of% @AutoSE.Providers.Settings.unset_setting_is_its_default

/-- "a number below its minimum, a fraction above 1, a number too large to be exact, a value of the wrong type, a key that is no setting, or a string that is not printable ASCII on one line is refused when the user's own file is loaded." (DR-021.c13) -/
def c13 : Prop := type_of% @AutoSE.Providers.Settings.bad_values_refused

/-- "Settings for time, processes, disk, memory, the network or the shell check are read only from the user's own config file; in a workspace's file they are ignored, with a warning" (DR-021.c14) -/
def c14 : Prop := type_of% @AutoSE.Providers.Settings.workspace_cannot_set_the_rest

/-- "Nothing in a workspace's file stops AutoSE from starting: an unknown key or a bad value there is ignored with a warning too." (DR-021.c16) -/
def c16 : Prop := type_of% @AutoSE.Providers.Settings.bad_workspace_entries_warned

/-- "a workspace's own `.autose/config.yaml` may set only the settings that shape what is shown or sent to the model (how many lines `read_file` returns, how much of a stage's output is kept), and each to at most ten times its default." (DR-021.c17) -/
def c17 : Prop := type_of% @AutoSE.Providers.Settings.workspace_values_within_bounds

/-- DR-021 decides: every tuning knob and prompt lives in one repo-local `.autose/config.yaml`
layered over the user's config, each prompt named and replaceable, each default the value that
was hardcoded, a badly typed override an error naming its key, craft and forge in separate
sections, and network-tool bounds deliberately not exposed; a workspace's own config cannot send
a stored key to an address only it names. The limits left in code are settings, each at its
default unless a file names it, each value checked, and a workspace's file may set only those
that shape the output, within ten times their default, and nothing there stops AutoSE. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10 ∧ c11 ∧ c12 ∧ c13 ∧ c14 ∧ c16 ∧ c17

/-- **DR-021**, the headline. -/
@[dr_claim "DR-021"]
theorem holds : spec :=
  ⟨@AutoSE.Providers.Config.every_prompt_has_a_name, @AutoSE.Providers.Config.absent_or_partial_changes_nothing, @AutoSE.Providers.Config.workspace_value_wins, @AutoSE.Providers.Config.network_bounds_not_tunable, @AutoSE.Providers.Config.craft_and_forge_separate, @AutoSE.Providers.Config.badly_typed_override_refused, @AutoSE.Providers.Config.session_section_has_exchange_cap, @AutoSE.Tools.Output.limit_at_least_floor, @AutoSE.Providers.Config.workspace_address_gets_no_user_key, @AutoSE.Approval.Config.workspace_grant_ignored, user_address_keeps_key,
   @AutoSE.Providers.Settings.unset_setting_is_its_default,
   @AutoSE.Providers.Settings.bad_values_refused,
   @AutoSE.Providers.Settings.workspace_cannot_set_the_rest,
   @AutoSE.Providers.Settings.bad_workspace_entries_warned,
   @AutoSE.Providers.Settings.workspace_values_within_bounds⟩

end AutoSE.DR.DR_021

