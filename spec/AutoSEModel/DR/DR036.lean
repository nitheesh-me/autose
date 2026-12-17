/-
DR-036: Providers Are Chosen per Session, Keys Live in an Owner-Only Credentials File, and Ollama Cloud Is a Provider.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-036.toml`, with their reasons:
* DR-036.c1: OS file-permission and fsync behaviour of the host filesystem.
-/
import AutoSEModel.Providers.Connections
import AutoSEModel.Providers.Credentials
import AutoSEModel.Providers.Gui
import AutoSEModel.Providers.Session
import AutoSEModel.DR.DR036Py

namespace AutoSE.DR.DR_036

/-- "A key must be non-empty, at most 4,096 characters, and contain no whitespace or control character" (DR-036.c2) -/
def c2 : Prop := type_of% @AutoSE.Providers.Credentials.validated_key_is_well_formed

/-- "the last four characters behind `••••` (nothing at all for a key shorter than 12)" (DR-036.c3) -/
def c3 : Prop := type_of% @AutoSE.Providers.Credentials.mask_shows_at_most_the_tail

/-- "The dashboard's payloads are built only from that, so no response, state snapshot or event carries a key." (DR-036.c4) -/
def c4 : Prop := type_of% @AutoSE.Providers.Gui.payloads_carry_no_key

/-- "Where a provider's key comes from, in order: `AUTOSE_API_KEY` (for the configured provider, at start-up, as before); the credentials file; the provider's own conventional variable, declared as `Provider.api_key_env` (`OLLAMA_API_KEY` for Ollama Cloud); a legacy `inference.api_key`." (DR-036.c5) -/
def c5 : Prop := type_of% @AutoSE.Providers.Credentials.startup_key_follows_dr_order

/-- "No generic variable such as `OPENAI_API_KEY` is assumed for an arbitrary endpoint, since that would send one service's key to another." (DR-036.c6) -/
def c6 : Prop := type_of% @AutoSE.Providers.Credentials.no_generic_variable

/-- "The budget is the published maximum, marked as known; with none published, 32,768 (`COMFORTABLE_CONTEXT_TOKENS`), marked as an assumption so the session never refuses work over it (DR-022)." (DR-036.c7) -/
def c7 : Prop := type_of% @AutoSE.Providers.Credentials.cloud_budget

/-- "`Provider.requires_api_key` is `True` for `ollama-cloud` only. A switch to it, a default set to it, or a start-up configured for it, with no key, is refused up front with a `ConfigurationError` that names where to add one, rather than failing a turn with a 401." (DR-036.c8) -/
def c8 : Prop := type_of% @AutoSE.Providers.Session.no_key_refused_up_front

/-- "a provider that fails, or raises, is a row with an error, and a provider that needs a key and has none is not contacted at all." (DR-036.c9) -/
def c9 : Prop := type_of% @AutoSE.Providers.Connections.failing_is_a_row_keyless_not_contacted

/-- "a window the user picked carries over only to a runtime that honours requested windows, DR-035" (DR-036.c10) -/
def c10 : Prop := type_of% @AutoSE.Providers.Session.picked_window_needs_honouring_runtime

/-- "A refusal changes nothing." (DR-036.c11) -/
def c11 : Prop := type_of% @AutoSE.Providers.Session.refusal_changes_nothing

/-- "Other open sessions are untouched. The dashboard refuses a switch while that session is running, as it refuses a model change today." (DR-036.c12) -/
def c12 : Prop := type_of% @AutoSE.Providers.Gui.switch_is_per_session_and_idle_only

/-- "It never writes a key; one the user put there by hand is left as it was." (DR-036.c13) -/
def c13 : Prop := type_of% @AutoSE.Providers.Credentials.default_never_touches_key

/-- "The keys are edited in place (`update_yaml_scalars`, DR-059), so comments in that file are kept; a file the line editor cannot vouch for is rewritten whole, and then its comments are lost." (DR-036.c14) -/
def c14 : Prop := type_of% @AutoSE.Providers.Credentials.comments_kept_unless_rewritten

/-- "Configuration naming a provider without a base URL now gets that provider's conventional address" (DR-036.c15) -/
def c15 : Prop := type_of% @AutoSE.Providers.Credentials.env_provider_gets_its_address

/-- "Bad input is a 400, deleting a key that is not stored a 404." (DR-036.c16) -/
def c16 : Prop := type_of% @AutoSE.Providers.Gui.bad_input_400_missing_key_404

/-- "It writes only the user file, never a repository's committed `.autose/config.yaml`." (DR-036.c17) -/
def c17 : Prop := type_of% @AutoSE.Providers.Credentials.default_goes_to_user_file

/-- "a reload applies the variable only while the configuration still names that provider at that address" (DR-036.c901) -/
def c901 : Prop := type_of% @AutoSE.Providers.Credentials.reload_applies_variable_only_to_its_target

/-- "Now `AUTOSE_PROVIDER` naming a provider, with no address from the file or `AUTOSE_BASE_URL`, gets that provider's conventional address too." (DR-036.c18) -/
def c18 : Prop := type_of% @AutoSE.Providers.Credentials.env_provider_named_alone_gets_its_address

/-- "An address a workspace file chose is decided by the address, not by whether a key was there at start-up, and gets only that file's own key, or none, from every path that attaches one: the provider list's probe, a switch of provider or model, the connect form, the default's key, and a key saved or changed later." (DR-036.c19) -/
def c19 : Prop := type_of% @AutoSE.Providers.Credentials.keyless_address_gets_only_its_own_key

/-- "A key written into the file by hand (`inference.api_key`) is treated the same way: it was for
the provider configured when it was read, and a reload onto another provider or address does not
use it" (DR-036.c20) -/
def c20 : Prop := type_of% @AutoSE.Providers.Credentials.reload_applies_variable_only_to_its_target

/-- DR-036 decides: provider keys live in a user credentials file, validated (non-empty, at most
4,096 characters, no whitespace or control characters) and shown only as a mask, so no dashboard
payload carries one; a key is looked up in a fixed order, never from a generic variable, and an
address a workspace file chose gets only that file's key; a provider needing a key (only `ollama-
cloud`) is refused up front without one and never probed, a failing provider is a row with an
error, and a model's budget is its published maximum, else an assumed 32k; a provider or model
switch is per session, refused while it runs, changes nothing when refused, and carries a picked
window only to a runtime that honours it; the default is saved to the user file only, edited in
place and never with a key; a provider named without an address gets its conventional one, from
the file or `AUTOSE_PROVIDER`; and bad input is a 400, a missing key a 404. -/
def spec : Prop := (c2 ∧ c3 ∧ c4) ∧ (c5 ∧ c6 ∧ c901 ∧ c19) ∧ (c8 ∧ c9 ∧ c7) ∧ (c10 ∧ c11 ∧ c12) ∧ (c13 ∧ c14 ∧ c17) ∧ (c15 ∧ c18) ∧ c16 ∧ c20

/-- **DR-036**, the headline. -/
@[dr_claim "DR-036"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Providers.Credentials.validated_key_is_well_formed, @AutoSE.Providers.Credentials.mask_shows_at_most_the_tail, @AutoSE.Providers.Gui.payloads_carry_no_key⟩, ⟨@AutoSE.Providers.Credentials.startup_key_follows_dr_order, @AutoSE.Providers.Credentials.no_generic_variable, @AutoSE.Providers.Credentials.reload_applies_variable_only_to_its_target, @AutoSE.Providers.Credentials.keyless_address_gets_only_its_own_key⟩, ⟨@AutoSE.Providers.Session.no_key_refused_up_front, @AutoSE.Providers.Connections.failing_is_a_row_keyless_not_contacted, @AutoSE.Providers.Credentials.cloud_budget⟩, ⟨@AutoSE.Providers.Session.picked_window_needs_honouring_runtime, @AutoSE.Providers.Session.refusal_changes_nothing, @AutoSE.Providers.Gui.switch_is_per_session_and_idle_only⟩, ⟨@AutoSE.Providers.Credentials.default_never_touches_key, @AutoSE.Providers.Credentials.comments_kept_unless_rewritten, @AutoSE.Providers.Credentials.default_goes_to_user_file⟩, ⟨@AutoSE.Providers.Credentials.env_provider_gets_its_address, @AutoSE.Providers.Credentials.env_provider_named_alone_gets_its_address⟩, @AutoSE.Providers.Gui.bad_input_400_missing_key_404, @AutoSE.Providers.Credentials.reload_applies_variable_only_to_its_target⟩

end AutoSE.DR.DR_036

