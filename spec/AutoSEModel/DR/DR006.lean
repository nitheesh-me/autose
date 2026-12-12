/-
DR-006: Target Any OpenAI-Compatible Endpoint; Never Provide a Model.

The rules are facts about `src/`: which third-party SDKs it imports, which chat model each
registered provider uses, and where provider-specific modules are imported. The tables below are
read from the source by `tests/model/test_differential_pipeline.py::test_dr006_facts` (through
`autose-model`'s `dr006_facts`).

Amended by DR-035: `ollama` and `ollama-cloud` speak Ollama's native `/api/chat`. The original
rule, every provider on the OpenAI-compatible shape (`allOpenAICompatible`), is stated beside the
amendment (`ollamaNative`), and `amended_by_DR_035` proves they cannot both hold.

Not about code (out of scope in `spec/claims/DR-006.toml`): "never provide, bundle, or proxy a
model", a product commitment; the consequences and alternatives.
-/
import AutoSEModel.Trace

namespace AutoSE.DR.DR_006

/-- Imports under `src/` of a vendor's SDK (`openai`, `anthropic`, `google`, `ollama`,
`mistralai`, `cohere`, `litellm`, `tiktoken`, `transformers`). -/
def vendorImports : List String := []

/-- Each registered provider and the chat model class it is built with (`registry.py`). -/
def providerModels : List (String × String) :=
  [ ("ollama", "OllamaChatModel"), ("ollama-cloud", "OllamaChatModel"),
    ("lm-studio", "OpenAICompatibleChatModel"), ("vllm", "OpenAICompatibleChatModel"),
    ("llama-cpp", "OpenAICompatibleChatModel"), ("openai-compatible", "OpenAICompatibleChatModel"),
    ("campus", "OpenAICompatibleChatModel") ]

/-- The provider that takes any endpoint: its name, its conventional address (none) and whether
it needs a key (no). -/
def anyEndpointProvider : String × String × Bool := ("openai-compatible", "", false)

/-- "it targets **any OpenAI-compatible chat-completions endpoint** — self-hosted runtimes (e.g.
Ollama, vLLM, LM Studio) and hosted providers (e.g. OpenAI-compatible commercial APIs) alike —
configured via a base URL, optional API key, and model name.": a provider with no address of
its own and no required key speaks the OpenAI-compatible shape, so any such endpoint is reached
by its base URL, with a key only if it needs one. -/
def anyEndpoint : Prop :=
  anyEndpointProvider.2.1 = "" ∧ anyEndpointProvider.2.2 = false ∧
  providerModels.lookup anyEndpointProvider.1 = some "OpenAICompatibleChatModel"

/-- Modules outside `logic.inference` that import a provider-specific integration module
(`ollama_chat`, `openai_compatible`, `logic.inference.ollama*`). -/
def quirkLeaks : List String := []

/-- "All provider-facing code (classifier calls, agent calls, knowledge retrieval calls) is
written against the OpenAI-compatible chat-completions request/response shape only, with no
vendor-specific SDK or feature dependency assumed to be available." (as written) -/
def allOpenAICompatible : Prop :=
  vendorImports = [] ∧ ∀ pm ∈ providerModels, pm.2 = "OpenAICompatibleChatModel"

/-- The DR-035 amendment: "on `ollama` (the default provider) and `ollama-cloud`, inference goes
through Ollama's native `/api/chat` (`OllamaChatModel`) rather than the OpenAI-compatible API." -/
def ollamaNative : Prop :=
  providerModels.lookup "ollama" = some "OllamaChatModel" ∧
  providerModels.lookup "ollama-cloud" = some "OllamaChatModel"

/-- The rule as amended: "Every other provider still uses the OpenAI-compatible chat-completions
shape", and no vendor SDK is imported. -/
def openAIShapeElsewhere : Prop :=
  vendorImports = [] ∧
  ∀ pm ∈ providerModels, pm.1 ∉ ["ollama", "ollama-cloud"] → pm.2 = "OpenAICompatibleChatModel"

/-- "Any provider-specific quirks (e.g. differing tool-call formats) are handled at the
integration boundary, not allowed to leak into `src/logic/`'s core agent/workflow code." -/
def quirksAtBoundary : Prop := quirkLeaks = []

/-- DR-006 decides that AutoSE talks to model endpoints through one chat-model seam, the
OpenAI-compatible shape (Ollama's native API for Ollama, after DR-035), with no vendor SDK and
provider quirks kept inside `logic.inference`. -/
def spec : Prop := anyEndpoint ∧ ollamaNative ∧ openAIShapeElsewhere ∧ quirksAtBoundary

/-- The rule as written and its amendment cannot both hold. -/
theorem amended_by_DR_035 : ¬ (allOpenAICompatible ∧ ollamaNative) := by
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd (h _ (List.mem_cons_self ..)) (by decide)

/-- **DR-006.c4** (the DR-035 amendment): every provider but Ollama's uses the OpenAI-compatible shape, and no vendor SDK is imported. -/
@[dr_claim "DR-006.c4"]
theorem openai_shape_elsewhere : openAIShapeElsewhere := ⟨rfl, by decide⟩

/-- **DR-006.c5.** Any OpenAI-compatible endpoint, by base URL, key optional. -/
@[dr_claim "DR-006.c5"]
theorem any_endpoint : anyEndpoint := ⟨rfl, rfl, rfl⟩

/-- **DR-006.c3.** No module outside `logic.inference` imports a provider-specific one. -/
@[dr_claim "DR-006.c3"]
theorem quirks_at_boundary : quirksAtBoundary := rfl

/-- **DR-006**, the headline, as amended by DR-035. -/
@[dr_claim "DR-006"]
theorem holds : spec := ⟨any_endpoint, ⟨rfl, rfl⟩, openai_shape_elsewhere, quirks_at_boundary⟩

end AutoSE.DR.DR_006
