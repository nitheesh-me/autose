/-
DR-015: Local Inference Is the Default Target; Hosted APIs Are Optional.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-015.toml`, with their reasons:
* DR-015.c2: Network probing of real local runtimes; needs live endpoints.
* DR-015.c5: Superseded by DR-035, stated as written (`nativeNeverRuns`) and refuted by its
  successor (`native_run_superseded`).
-/
import AutoSEModel.Providers.Config
import AutoSEModel.DR.DR006

namespace AutoSE.DR.DR_015

/-- "With no configuration at all, AutoSE targets a local runtime on its conventional port. No API key is required or requested; an empty key is the normal case, not a degraded one." (DR-015.c1) -/
def c1 : Prop := type_of% @AutoSE.Providers.Config.nothing_configured_is_local_and_keyless

/-- "selecting a model that cannot tool-call is reported before a stage is started, not discovered when a stage silently produces nothing." (DR-015.c3) -/
def c3 : Prop := type_of% @AutoSE.Providers.Config.no_tools_reported_before_work

/-- "When not set explicitly, reserved output is derived as a fraction of the model's actual context limit, within fixed floor and ceiling bounds." (DR-015.c4) -/
def c4 : Prop := type_of% @AutoSE.Providers.Config.reserved_output_within_bounds

/-- "Every discovered value remains overridable by explicit configuration, so a misreporting runtime is a configuration fix, not a wall." (DR-015.c6) -/
def c6 : Prop := type_of% @AutoSE.Providers.Config.configured_endpoint_kept

/-- "Discovery failures are never fatal: an unreachable probe is reported and skipped, and explicit configuration bypasses probing entirely." (DR-015.c7) -/
def c7 : Prop := type_of% @AutoSE.Providers.Config.explicit_address_not_probed

/-- "an unreachable probe is reported and skipped" (DR-015.c8) -/
def c8 : Prop := type_of% @AutoSE.Providers.Config.unreachable_probe_reported_and_skipped

/-- "Now configuration that names a provider or an address of its own is not probed: that endpoint is asked what it serves and its first model is used, or, if it lists none, the session starts with no model and a warning naming the endpoint." (DR-015.c9) -/
def c9 : Prop := type_of% @AutoSE.Providers.Config.named_endpoint_asked_not_probed

/-- "A native endpoint may be used to *enumerate* models and read their properties; it is never
used to run one." (DR-015.c5, as written; superseded by DR-035): no provider runs its models
through Ollama's native chat model. -/
def nativeNeverRuns : Prop := ∀ pm ∈ DR_006.providerModels, pm.2 ≠ "OllamaChatModel"

/-- DR-015.c5 as written and DR-035's native Ollama chat (`DR_006.ollamaNative`) cannot both
hold. -/
theorem native_run_superseded : ¬ (nativeNeverRuns ∧ DR_006.ollamaNative) := by
  rintro ⟨h, -, -⟩
  have hm : ("ollama", "OllamaChatModel") ∈ DR_006.providerModels := by decide
  exact h _ hm rfl

/-- "A runtime found by probing never gets a key configured for another provider." (DR-015.c10) -/
def c10 : Prop := type_of% @AutoSE.Providers.Config.explicit_address_not_probed

/-- DR-015 decides: with nothing configured AutoSE finds the local runtime itself and needs no
key; what it discovers (models, tool use, the window, the output reserve) is reported before
work starts and stays overridable; a probe that fails is reported and skipped, and an endpoint
the configuration names is asked, not probed. -/
def spec : Prop := c1 ∧ c3 ∧ c4 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10

/-- **DR-015**, the headline. -/
@[dr_claim "DR-015"]
theorem holds : spec :=
  ⟨@AutoSE.Providers.Config.nothing_configured_is_local_and_keyless, @AutoSE.Providers.Config.no_tools_reported_before_work, @AutoSE.Providers.Config.reserved_output_within_bounds, @AutoSE.Providers.Config.configured_endpoint_kept, @AutoSE.Providers.Config.explicit_address_not_probed, @AutoSE.Providers.Config.unreachable_probe_reported_and_skipped, @AutoSE.Providers.Config.named_endpoint_asked_not_probed, @AutoSE.Providers.Config.explicit_address_not_probed⟩

end AutoSE.DR.DR_015

