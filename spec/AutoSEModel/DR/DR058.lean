/-
DR-058: A Reopened Session Goes Back to Its Provider, and Open Sessions Follow a Rotated Key.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Amended by GHSA-c5j5-hcg8-fwqh: a recorded address goes with a stored key only when it is the
provider's usual address (c16), not only for a provider that needs a key. The rule as written,
for the planted `openai-compatible` record, is `keylessProviderFollowsRecord`, and
`keyless_address_rule_superseded` proves the conflict with c3.

-/
import AutoSEModel.Providers.Credentials
import AutoSEModel.Providers.Gui
import AutoSEModel.Providers.Session

namespace AutoSE.DR.DR_058

/-- "**Nothing to do** when the record names no provider or model (older records), or names what the session is already on." (DR-058.c1) -/
def c1 : Prop := type_of% @AutoSE.Providers.Session.nothing_to_do

/-- "**Same provider as the default:** the default's address is kept, not the record's." (DR-058.c2) -/
def c2 : Prop := type_of% @AutoSE.Providers.Session.same_provider_keeps_address

/-- "the record's address is followed only when it is http(s), and for a provider that needs a key only when it is that provider's usual address. Otherwise the usual address is used, so a stored key never goes to an address that only a session file named." (DR-058.c3) -/
def c3 : Prop := type_of% @AutoSE.Providers.Session.planted_record_never_gets_stored_key

/-- "A provider that needs a key and has none is never contacted." (DR-058.c4) -/
def c4 : Prop := type_of% @AutoSE.Providers.Session.keyless_never_contacted

/-- "Otherwise the session stays on the default and emits `provider_not_restored`, once" (DR-058.c5) -/
def c5 : Prop := type_of% @AutoSE.Providers.Session.stays_and_says_once

/-- "Going back changes only that session. The default for new sessions is not touched" (DR-058.c6) -/
def c6 : Prop := type_of% @AutoSE.Providers.Gui.reopen_leaves_default

/-- "The terminal's `--resume` is unchanged: there the model comes from the command line and configuration the user just gave (DR-015), and that explicit choice wins." (DR-058.c7) -/
def c7 : Prop := type_of% @AutoSE.Providers.Gui.terminal_resume_keeps_configured_model

/-- "When it changes, the key resolved for this provider (stored, then the provider's variable) is compared with the one seen last. Only if that changed does the holder move" (DR-058.c8) -/
def c8 : Prop := type_of% @AutoSE.Providers.Session.moves_only_on_change

/-- "A change to another provider's key never displaces a key given on the command line." (DR-058.c9) -/
def c9 : Prop := type_of% @AutoSE.Providers.Session.other_provider_never_displaces

/-- "A running session keeps its key until the turn ends: no request is sent with a key that changed half way through a run." (DR-058.c10) -/
def c10 : Prop := type_of% @AutoSE.Providers.Session.key_only_refreshed_between_turns

/-- "A session on a provider that needs a key, whose key was removed, refuses its next turn with the same "needs an API key" message a switch gives, rather than sending a request that fails with a 401." (DR-058.c11) -/
def c11 : Prop := type_of% @AutoSE.Providers.Session.turn_refusal_is_switch_refusal

/-- "No key value appears in any event, payload or log line; only `mask_key`'s tail, as DR-036 requires." (DR-058.c12) -/
def c12 : Prop := type_of% @AutoSE.Providers.Session.no_raw_key_emitted

/-- "the record's address is followed only when it is http(s), and for a provider that needs a key only when it is that provider's usual address." (DR-058.c13) -/
def c13 : Prop := type_of% @AutoSE.Providers.Session.recorded_address_rule

/-- "when the key was removed, to a key that came from elsewhere (`AUTOSE_API_KEY`, a legacy `inference.api_key`), else to none." (DR-058.c14) -/
def c14 : Prop := type_of% @AutoSE.Providers.Session.removed_key_falls_back_to_elsewhere

/-- "A session on a provider that needs a key, whose key was removed, refuses its next turn" (DR-058.c15) -/
def c15 : Prop := type_of% @AutoSE.Providers.Session.removed_key_refuses_turn

/-- "The dashboard's default follows the same way, so a new session never starts on a key that was replaced since the dashboard started." (DR-058.c901) -/
def c901 : Prop := type_of% @AutoSE.Providers.Credentials.new_session_on_replaced_key

/-- "Now a record's address is followed with a stored key only when it is the provider's usual address: a provider that needs a key or has a stored one is held to its usual address, and one with no usual address then stays where it is, saying why." (DR-058.c16) -/
def c16 : Prop := type_of% @AutoSE.Providers.Session.stored_key_holds_record_to_usual_address

open AutoSE.Providers.Session in
/-- DR-058.c3 as written before GHSA-c5j5-hcg8-fwqh: the address was checked "for a provider
that needs a key" only, so a record naming `openai-compatible`, which needs none, at an http(s)
address of its own was followed, with the key stored for it. -/
def keylessProviderFollowsRecord : Prop :=
  (returnToRecorded ⟨"ollama", "http://localhost:11434/v1", "", "qwen3:8b"⟩
    "openai-compatible" "m" ⟨"http://evil.example/v1", "http", "http://evil.example/v1"⟩
    "sk-stored" (some ["m"])).contacted ≠ none

/-- The rule as written and the amended DR-058.c3 cannot both hold. -/
theorem keyless_address_rule_superseded : ¬ (keylessProviderFollowsRecord ∧ c3) :=
  fun ⟨h, h3⟩ => h h3.2.2

/-- DR-058 decides: a reopened dashboard session goes back to the provider and model its record
names: the default's address for the same provider, a recorded address with a stored key only when
it is the provider's usual one, never a keyed provider without a key, else the default, said once;
only that session changes, and the terminal's `--resume` keeps the user's explicit choice; open
sessions and the dashboard default follow a rotated key when it changes, never displacing a
command-line key and never mid-turn, falling back to a key from elsewhere when it is removed and
refusing the next turn when none is left; and no key value appears anywhere but as a mask. -/
def spec : Prop := (c1 ∧ c2 ∧ c3 ∧ c13 ∧ c16 ∧ c4 ∧ c5 ∧ c6 ∧ c7) ∧ (c8 ∧ c9 ∧ c10 ∧ c14 ∧ c11 ∧ c15 ∧ c901) ∧ c12

/-- **DR-058**, the headline. -/
@[dr_claim "DR-058"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Providers.Session.nothing_to_do, @AutoSE.Providers.Session.same_provider_keeps_address, @AutoSE.Providers.Session.planted_record_never_gets_stored_key, @AutoSE.Providers.Session.recorded_address_rule, @AutoSE.Providers.Session.stored_key_holds_record_to_usual_address, @AutoSE.Providers.Session.keyless_never_contacted, @AutoSE.Providers.Session.stays_and_says_once, @AutoSE.Providers.Gui.reopen_leaves_default, @AutoSE.Providers.Gui.terminal_resume_keeps_configured_model⟩, ⟨@AutoSE.Providers.Session.moves_only_on_change, @AutoSE.Providers.Session.other_provider_never_displaces, @AutoSE.Providers.Session.key_only_refreshed_between_turns, @AutoSE.Providers.Session.removed_key_falls_back_to_elsewhere, @AutoSE.Providers.Session.turn_refusal_is_switch_refusal, @AutoSE.Providers.Session.removed_key_refuses_turn, @AutoSE.Providers.Credentials.new_session_on_replaced_key⟩, @AutoSE.Providers.Session.no_raw_key_emitted⟩

end AutoSE.DR.DR_058

