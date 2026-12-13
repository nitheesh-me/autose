/-
Local-first defaults (DR-015) and the repo-local `.autose/config.yaml` (DR-021):
`src/logic/config.py`, `src/logic/inference/settings.py`, `src/logic/inference/registry.py`,
`src/logic/inference/discovery.py`, `src/logic/common/context.py`'s `reserved_output_for`,
`src/logic/session.py`'s `setup_from_config` and `_capability_warnings`, `src/logic/tuning.py`,
`src/logic/prompt_overrides.py` and `src/logic/workflows/staged.py`'s `_bounds_from_tuning`.

Effects are oracle inputs: the environment, the credentials file (`stored`), what discovery
finds, what a probe's catalog answers. A YAML value is a `PyVal` (scalars) or a `Y` tree.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude
import AutoSEModel.Providers.Network
import AutoSEModel.AgentLoop.Memory

namespace AutoSE.Providers.Config
open AutoSE.Providers.Network (isInfix lower)

/-! ## DR-015.c1: nothing configured -/

/-- The provider registry as `registry.py` registers it (name, `default_base_url`,
`requires_api_key`, `is_local`). Recomputed from `available_providers()` by a test. -/
def registry : List (String × String × Bool × Bool) :=
  [("ollama", "http://localhost:11434/v1", false, true),
   ("ollama-cloud", "https://ollama.com", true, false),
   ("lm-studio", "http://localhost:1234/v1", false, true),
   ("vllm", "http://localhost:8000/v1", false, true),
   ("llama-cpp", "http://localhost:8080/v1", false, true),
   ("openai-compatible", "", false, false),
   ("campus", "", false, false)]

/-- `DEFAULT_PROVIDER`, `DEFAULT_BASE_URL`. -/
def defaultProvider : String := "ollama"
def defaultBaseUrl : String := "http://localhost:11434/v1"

/-- `str.strip()`, as a character list (kernel-evaluable, unlike `String.trim`): Python's
whitespace (`Py.Str.isSpaceChar`). -/
def trimL (l : List Char) : List Char :=
  ((l.dropWhile Py.Str.isSpaceChar).reverse.dropWhile Py.Str.isSpaceChar).reverse

/-- Python's `str.strip()`. -/
def stripStr (s : String) : String := String.ofList (trimL s.toList)

/-- `available_providers().get(provider.strip().lower())`. -/
def registered (p : String) : Option (String × String × Bool × Bool) :=
  registry.find? (·.1.toList == trimL (lower p))

@[py_mirror "logic.config._conventional_base_url"]
def conventionalBaseUrl (p : String) : String :=
  match registered p with
  | some (_, url, _, _) => url
  | none => ""

def requiresKey (p : String) : Bool :=
  match registered p with
  | some (_, _, k, _) => k
  | none => false

/-- The inference settings `load_config` produces.
py_model_only model apiKey: the configured model and key, not attributes of a discovered runtime -/
structure Inf where
  provider : String
  baseUrl : String
  model : String
  apiKey : String
  deriving DecidableEq, Repr, Inhabited

/-- The `inference:` section; `""` stands for absent or empty (the code reads `get(k) or …`).
py_model_only model apiKey: keys of the config document, not attributes of a discovered runtime -/
structure Section where
  provider : String := ""
  baseUrl : String := ""
  model : String := ""
  apiKey : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- `AUTOSE_*` variables; `""` is unset. `AUTOSE_API_KEY` is read after `.strip()`: unset (`none`)
and empty or blank (`some ""`) both supply no key, since #47.
py_model_only model apiKey: environment variables, not attributes of a discovered runtime -/
structure Env where
  baseUrl : String := ""
  model : String := ""
  apiKey : Option String := none
  provider : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- `_from_document`'s inference part, then `_apply_environment`, then `_with_stored_key`.
(`InferenceSettings.__post_init__` strips the values; inputs here are already stripped.) -/
@[py_mirror "logic.config.load_config" "logic.config._apply_environment"
  "logic.config._with_stored_key"]
def loadInference (doc : Section) (env : Env) (stored : String → String) : Inf :=
  let provider := if doc.provider = "" then defaultProvider else doc.provider
  let base :=
    if doc.baseUrl ≠ "" then doc.baseUrl
    else if conventionalBaseUrl provider ≠ "" then conventionalBaseUrl provider
    else defaultBaseUrl
  let s : Inf := ⟨provider, base, doc.model, doc.apiKey⟩
  let s := if env.baseUrl ≠ "" then { s with baseUrl := env.baseUrl } else s
  let s := if env.model ≠ "" then { s with model := env.model } else s
  let override := env.apiKey.getD ""
  let s := if override ≠ "" then { s with apiKey := override } else s
  let s := if env.provider ≠ "" then
      { s with provider := env.provider,
               baseUrl := if env.baseUrl = "" ∧ doc.baseUrl = "" ∧ conventionalBaseUrl env.provider ≠ ""
                 then conventionalBaseUrl env.provider else s.baseUrl }
    else s
  if override ≠ "" then s
  else if stored s.provider = "" then s
  else { s with apiKey := stored s.provider }

/-- `InferenceSettings`, the fields decisions read.
py_state logic.inference.settings.InferenceSettings: base_url=baseUrl, model=model, api_key=apiKey, provider=provider, context_limit=contextLimit, temperature=-(sent with each request; no rule decides on it), timeout=-(a wall-clock wait on the socket, outside the model), discovery_timeout=-(a wall-clock wait while probing, outside the model), stream=-(modelled in Providers/StreamSetting), request_extras=-(merged into each request body, where Providers/Stream reads them) -/
structure InferenceSettings where
  baseUrl : String := defaultBaseUrl
  model : String := ""
  apiKey : String := ""
  provider : String := defaultProvider
  contextLimit : Option Nat := none
  deriving DecidableEq, Repr

/-- `InferenceSettings.__post_init__`: an address is required; the address loses its spaces and
trailing `/`, the model its spaces, and an empty provider becomes the default. -/
@[py_mirror "logic.inference.settings.InferenceSettings.__post_init__"]
def InferenceSettings.init (s : InferenceSettings) : Except String InferenceSettings :=
  if stripStr s.baseUrl = "" then .error "inference.base_url is required"
  else
    let provider := stripStr s.provider
    .ok { s with
      baseUrl := String.ofList ((stripStr s.baseUrl).toList.reverse.dropWhile (· == '/')).reverse,
      model := stripStr s.model,
      provider := if provider = "" then defaultProvider else provider }

/-- `InferenceSettings.require_model`. -/
@[py_mirror "logic.inference.settings.InferenceSettings.require_model"]
def InferenceSettings.requireModel (s : InferenceSettings) : Except String InferenceSettings :=
  if s.model = "" then
    .error ("no model selected for " ++ s.baseUrl ++ ". Choose one from the " ++
      "runtime's available models, or set inference.model.")
  else .ok s

/-- `InferenceSettings.with_model`: `replace`, so `__post_init__` runs again. -/
@[py_mirror "logic.inference.settings.InferenceSettings.with_model"]
def InferenceSettings.withModel (s : InferenceSettings) (m : String) :
    Except String InferenceSettings := ({ s with model := m } : InferenceSettings).init

/-- `InferenceSettings.with_context_limit`. -/
@[py_mirror "logic.inference.settings.InferenceSettings.with_context_limit"]
def InferenceSettings.withContextLimit (s : InferenceSettings) (c : Option Nat) :
    Except String InferenceSettings := ({ s with contextLimit := c } : InferenceSettings).init

@[py_mirror "logic.inference.settings.InferenceSettings.is_ready"]
def isReady (s : Inf) : Bool := s.model ≠ ""

/-- With no file, no environment and nothing stored, AutoSE targets Ollama on its conventional
port with no key; readiness never depends on a key, and the default provider needs none. -/
@[dr_claim "DR-015.c1"]
theorem nothing_configured_is_local_and_keyless :
    loadInference {} {} (fun _ => "") = ⟨"ollama", "http://localhost:11434/v1", "", ""⟩ ∧
    (∀ s k, isReady { s with apiKey := k } = isReady s) ∧
    requiresKey defaultProvider = false ∧
    conventionalBaseUrl defaultProvider = defaultBaseUrl := by
  refine ⟨by decide +kernel, fun s k => rfl, by decide +kernel, by decide +kernel⟩

/-! ## DR-015.c3: a model that cannot call tools is reported up front -/

def toolWarning : String := "reports no tool-calling support"

/-- `_capability_warnings`: `info` is `None` or a `ModelInfo` whose `supports_tools` is
`True`/`False`/`None`; the context-size warnings that follow are an oracle (`rest`). -/
@[py_mirror "logic.session._capability_warnings"]
def capabilityWarnings (info : Option (Option Bool)) (rest : List String) : List String :=
  match info with
  | none => []
  | some t => (if t == some false then [toolWarning] else []) ++ rest

@[py_mirror "logic.inference.catalog.ModelInfo.is_tool_capable"]
def isToolCapable (supportsTools : Option Bool) : Bool := supportsTools == some true

/-- Every `SessionSetup` in `session.py` that carries a `model_info`, by the function building
it, and whether its `warnings` are `_capability_warnings(…)`. Recomputed from the source. -/
def setupSites : List (String × Bool) :=
  [("with_model", true), ("setup_from_config", true), ("setup_from_config", true),
   ("_setup_on_named_endpoint", true),
   ("setup_for_provider", true)]

@[dr_claim "DR-015.c3"]
theorem no_tools_reported_before_work :
    (∀ rest, toolWarning ∈ capabilityWarnings (some (some false)) rest) ∧
    (∀ t, isToolCapable t = true ↔ t = some true) ∧
    (∀ p ∈ setupSites, p.2 = true) := by
  refine ⟨fun rest => by simp [capabilityWarnings], fun t => ?_, by decide⟩
  cases t with
  | none => simp [isToolCapable]
  | some b => cases b <;> simp [isToolCapable]

/-! ## DR-015.c4: reserved output scales with the window -/

/-- `reserved_output_for`, with the fraction as `num / 1024` (exact in binary, so
`int(limit * fraction)` is the floor below). -/
@[py_mirror "logic.common.context.reserved_output_for"]
def reservedOutputFor (limit : Option Int) (num : Int) (lo hi : Int) : Int :=
  match limit with
  | none => hi
  | some l => if l ≤ 0 then hi else max lo (min (l * num / 1024) hi)

@[dr_claim "DR-015.c4"]
theorem reserved_output_within_bounds (l num lo hi : Int) (hl : 0 < l) (hb : lo ≤ hi) :
    lo ≤ reservedOutputFor (some l) num lo hi ∧ reservedOutputFor (some l) num lo hi ≤ hi ∧
    (lo ≤ l * num / 1024 → l * num / 1024 ≤ hi →
      reservedOutputFor (some l) num lo hi = l * num / 1024) := by
  have : ¬ l ≤ 0 := by omega
  simp only [reservedOutputFor, this, if_false]
  refine ⟨by omega, by omega, fun h1 h2 => by omega⟩

/-! ## DR-015.c6, c7: explicit configuration and discovery -/

inductive Found
  | nothing
  | usable (provider baseUrl model : String)
  deriving DecidableEq, Repr, Inhabited

structure Setup where
  inf : Inf
  probed : Bool   -- `discover_local_runtimes` ran
  deriving DecidableEq, Repr, Inhabited

/-- Before GHSA-c5j5-hcg8-fwqh: `setup_from_config` probed local runtimes whenever no model was
configured, and built the session from the first usable one with the configured key. Kept
untagged as the record of the finding. -/
def setupFromConfigBefore (c : Inf) (missingKey discover : Bool) (found : Found) : Setup :=
  if missingKey then ⟨{ c with model := "" }, false⟩
  else if isReady c then ⟨c, false⟩
  else if !discover then ⟨c, false⟩
  else match found with
    | .nothing => ⟨c, true⟩
    | .usable p b m => ⟨⟨p, b, m, c.apiKey⟩, true⟩

/-- `_names_an_endpoint`: configuration left neither provider nor address at the default. -/
@[py_mirror "logic.session._names_an_endpoint"]
def namesEndpoint (c : Inf) : Bool := c.provider != defaultProvider || c.baseUrl != defaultBaseUrl

/-- `setup_from_config`, leaving out the context window (DR-035) and the enumeration of a fully
configured endpoint. `missingKey` is `_missing_key_warning(configured) != ""`; `listed` is the
first model the configured endpoint lists (`_setup_on_named_endpoint`), if it answers. -/
@[py_mirror "logic.session.setup_from_config" "logic.session._setup_on_named_endpoint"]
def setupFromConfig (c : Inf) (missingKey discover : Bool) (found : Found)
    (listed : Option String := none) : Setup :=
  if missingKey then ⟨{ c with model := "" }, false⟩
  else if isReady c then ⟨c, false⟩
  else if !discover then ⟨c, false⟩
  else if namesEndpoint c then ⟨{ c with model := listed.getD "" }, false⟩
  else match found with
    | .nothing => ⟨c, true⟩
    | .usable p b m => ⟨⟨p, b, m, if p = c.provider then c.apiKey else ""⟩, true⟩

/-- A configured remote vLLM endpoint with the model left to choose ("Leave empty to choose
from the models the runtime reports", the example config says). -/
def remoteVllm : Inf := ⟨"vllm", "http://gpu-box:8000/v1", "", ""⟩
def localOllama : Found := .usable "ollama" "http://localhost:11434/v1" "qwen3:8b"

/-- Before the fix (refuted DR-015.c6 and c7): the discovered runtime replaced the configured
provider and address, and an explicitly configured address did not bypass probing. -/
theorem discovery_overrides_configured_address_before :
    (setupFromConfigBefore remoteVllm false true localOllama).inf =
      ⟨"ollama", "http://localhost:11434/v1", "qwen3:8b", ""⟩ ∧
    remoteVllm.baseUrl ≠ conventionalBaseUrl remoteVllm.provider ∧
    (setupFromConfigBefore remoteVllm false true localOllama).probed = true := by decide +kernel

/-- **DR-015.c6**: whatever discovery would find, a configured provider or address is what the
session uses, with its own key; only the model may come from the endpoint's own listing. -/
@[dr_claim "DR-015.c6"]
theorem configured_endpoint_kept (c : Inf) (mk d : Bool) (found : Found) (listed : Option String)
    (h : namesEndpoint c = true) :
    (setupFromConfig c mk d found listed).inf.provider = c.provider ∧
    (setupFromConfig c mk d found listed).inf.baseUrl = c.baseUrl ∧
    (setupFromConfig c mk d found listed).inf.apiKey = c.apiKey := by
  unfold setupFromConfig
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl⟩
  simp [h]

/-- **DR-015.c7**: explicit configuration (a model, or a provider or address of its own) bypasses
probing entirely; and a runtime found by probing never gets a key configured for another
provider. -/
@[dr_claim "DR-015.c7" "DR-015.c10"]
theorem explicit_address_not_probed :
    (∀ c mk d found listed, (isReady c = true ∨ namesEndpoint c = true) →
      (setupFromConfig c mk d found listed).probed = false) ∧
    (∀ c p b m, p ≠ c.provider →
      (setupFromConfig c false true (.usable p b m)).inf.apiKey = "" ∨
        namesEndpoint c = true ∨ isReady c = true) := by
  refine ⟨fun c mk d found listed h => ?_, fun c p b m hp => ?_⟩
  · unfold setupFromConfig
    split
    · rfl
    split
    · rfl
    split
    · rfl
    rename_i h2 _
    rcases h with h | h
    · exact absurd h h2
    · simp [h]
  · unfold setupFromConfig
    by_cases hr : isReady c = true
    · exact Or.inr (Or.inr hr)
    by_cases hn : namesEndpoint c = true
    · exact Or.inr (Or.inl hn)
    left
    simp [hr, hn, hp]

/-- **DR-015.c9**: a configured provider or address with no model is not probed; the session
takes the first model that endpoint lists, or none. -/
@[dr_claim "DR-015.c9"]
theorem named_endpoint_asked_not_probed (c : Inf) (found : Found) (listed : Option String)
    (hn : namesEndpoint c = true) (hr : isReady c = false) :
    setupFromConfig c false true found listed = ⟨{ c with model := listed.getD "" }, false⟩ := by
  simp [setupFromConfig, hn, hr]

/-- `_withhold_key_from_workspace_address`, on the values it compares: whether `AUTOSE_BASE_URL`
is set, the key in use, the workspace file's address, the address in use, the provider's usual
address, and the workspace file's own key (`rstrip("/")` abstracted away). -/
@[py_mirror "logic.config._withhold_key_from_workspace_address" "logic.config._workspace_inference"]
def withholdKey (envUrl : Bool) (key wsUrl url usual wsKey : String) : String :=
  if envUrl || key == "" then key
  else if wsUrl == "" || wsUrl != url then key
  else if usual != "" && usual == url then key
  else if wsKey != "" && wsKey == key then key
  else wsKey

/-- **DR-021.c9**: when the address in use is only the workspace file's and not the usual one,
the key sent is the workspace file's own, or none. -/
@[dr_claim "DR-021.c9"]
theorem workspace_address_gets_no_user_key (key wsUrl url usual wsKey : String)
    (hw : wsUrl ≠ "") (hu : wsUrl = url) (hn : usual ≠ url) :
    withholdKey false key wsUrl url usual wsKey = "" ∨
      withholdKey false key wsUrl url usual wsKey = wsKey := by
  subst hu
  unfold withholdKey
  by_cases hk : key = ""
  · left; simp [hk]
  · right
    have hn' : (usual == wsUrl) = false := by simpa using hn
    by_cases hs : (wsKey != "" && wsKey == key) = true
    · simp only [Bool.or_false, beq_iff_eq, hk, ↓reduceIte, Bool.false_or, hw, bne_self_eq_false,
        hn', Bool.and_false, Bool.false_eq_true, hs]
      simp at hs; exact hs.2.symm
    · simp_all

/-- What a probe's catalog does: list some models, raise an `AutoSEError`, or raise anything
else. -/
inductive ProbeOutcome
  | models (n : Nat)
  | autoseError
  | otherError
  deriving DecidableEq, Repr, Inhabited

/-- What `discover` keeps of a probe.
py_model_only hasError: whether the probe's `error` is set; `DetectedRuntime` keeps the text -/
structure Detected where
  provider : String
  reachable : Bool
  models : Nat
  hasError : Bool
  deriving DecidableEq, Repr, Inhabited

@[py_mirror "logic.inference.discovery.probe_runtime"]
def probeRuntime (name url : String) (out : ProbeOutcome) : Detected :=
  if url = "" then ⟨name, false, 0, true⟩
  else match out with
    | .models n => ⟨name, true, n, false⟩
    | _ => ⟨name, false, 0, true⟩

/-- `DetectedRuntime`, with each model as its name and published context length.
py_state logic.inference.discovery.DetectedRuntime: provider=provider, base_url=baseUrl, reachable=reachable, models=models, error=error, description=description -/
structure DetectedRuntime where
  provider : String
  baseUrl : String
  reachable : Bool
  models : List (String × Option Nat) := []
  error : String := ""
  description : String := ""
  deriving DecidableEq, Repr

/-- `DetectedRuntime.has_models`. -/
@[py_mirror "logic.inference.discovery.DetectedRuntime.has_models"]
def DetectedRuntime.hasModels (r : DetectedRuntime) : Bool := !r.models.isEmpty

/-- `DetectedRuntime.usable`: reachable and serving a model. -/
@[py_mirror "logic.inference.discovery.DetectedRuntime.usable"]
def DetectedRuntime.usable (r : DetectedRuntime) : Bool := r.reachable && r.hasModels

/-- `DetectedRuntime.model(name)`: the first model of that name, with its context length. -/
@[py_mirror "logic.inference.discovery.DetectedRuntime.model"]
def DetectedRuntime.model (r : DetectedRuntime) (name : String) : Option (String × Option Nat) :=
  r.models.find? (·.1 == name)

/-- `DetectedRuntime.settings(model)`: settings for this runtime, the model defaulting to the first
one served and its context length riding along (DR-010), through `InferenceSettings.__post_init__`
(no address is refused). -/
@[py_mirror "logic.inference.discovery.DetectedRuntime.settings"]
def DetectedRuntime.settings (r : DetectedRuntime) (model : String := "") :
    Except String InferenceSettings :=
  let chosen := if model != "" then model else (r.models.head?.map (·.1)).getD ""
  let limit : Option Nat := match r.model chosen with
    | some m => m.2
    | none => none
  InferenceSettings.init
    { baseUrl := r.baseUrl, model := chosen, provider := r.provider, contextLimit := limit }

/-- `DetectedRuntime.summary`. -/
@[py_mirror "logic.inference.discovery.DetectedRuntime.summary"]
def DetectedRuntime.summary (r : DetectedRuntime) : String :=
  let at_ := r.provider ++ " at " ++ r.baseUrl ++ ": "
  if !r.reachable then at_ ++ "not reachable"
  else if r.models.isEmpty then at_ ++ "running, but no models available"
  else at_ ++ toString r.models.length ++ " model(s) — " ++
    ", ".intercalate ((r.models.take 3).map (·.1)) ++ (if r.models.length > 3 then " …" else "")

/-- `discover_local_runtimes` up to its ordering (a sort, so a permutation): every local
provider is probed at its conventional address; unreachable ones are dropped unless asked for. -/
@[py_mirror "logic.inference.discovery.discover_local_runtimes"]
def discover (probes : List (String × String × ProbeOutcome)) (includeUnreachable : Bool) :
    List Detected :=
  (probes.map fun (n, u, o) => probeRuntime n u o).filter
    fun d => includeUnreachable || d.reachable

/-- A failed probe is a row with an error, never an exception, and is left out of what
discovery offers. -/
@[dr_claim "DR-015.c8"]
theorem unreachable_probe_reported_and_skipped (probes : List (String × String × ProbeOutcome)) :
    (∀ n u o, (probeRuntime n u o).reachable = false → (probeRuntime n u o).hasError = true) ∧
    (∀ d ∈ discover probes false, d.reachable = true) ∧
    (∀ p ∈ probes, (probeRuntime p.1 p.2.1 p.2.2).reachable = true →
      probeRuntime p.1 p.2.1 p.2.2 ∈ discover probes false) := by
  refine ⟨fun n u o => ?_, fun d hd => ?_, fun p hp hr => ?_⟩
  · unfold probeRuntime; split
    · simp
    · cases o <;> simp
  · simp [discover] at hd; exact hd.2
  · simp only [discover, List.mem_filter, List.mem_map]
    exact ⟨⟨p, hp, rfl⟩, by simp [hr]⟩

/-! ## DR-021.c1: named prompts -/

/-- `KNOWN_PROMPT_NAMES`. -/
def knownPromptNames : List String :=
  ["classifier_system", "classifier_user", "spark_system", "design", "plan", "execute",
   "validate", "session_summary"]

@[py_mirror "logic.prompt_overrides.resolve_prompt"]
def resolvePrompt (name default : String) (overrides : List (String × String)) : String :=
  match overrides.lookup name with
  | some o => if (trimL o.toList).isEmpty then default else o
  | none => default

/-- Every prompt text `src/logic` sends to a model (a module-level `*_PROMPT`), and the name a
`prompts:` entry replaces it by, if any. `SHARED_PROMPT` is left out: it is the opening of the
four stage prompts, replaced with them. Recomputed from the source by a test. -/
def promptSites : List (String × Option String) :=
  [("logic.classifier._SYSTEM_PROMPT", some "classifier_system"),
   ("logic.classifier._USER_PROMPT", some "classifier_user"),
   ("logic.session._SUMMARY_PROMPT", some "session_summary"),
   ("logic.workflows.prompts.DESIGN_PROMPT", some "design"),
   ("logic.workflows.prompts.EXECUTE_PROMPT", some "execute"),
   ("logic.workflows.prompts.PLAN_PROMPT", some "plan"),
   ("logic.workflows.prompts.VALIDATE_PROMPT", some "validate"),
   ("logic.workflows.spark._SYSTEM_PROMPT", some "spark_system")]

theorem resolve_prompt_replaces (name default o : String) (rest : List (String × String))
    (h : (trimL o.toList).isEmpty = false) : resolvePrompt name default ((name, o) :: rest) = o := by
  simp [resolvePrompt, List.lookup, h]

/-- Every prompt text `src/logic` sends has a name, and every name is one a `prompts:` entry
can use (`KNOWN_PROMPT_NAMES`): the session summariser's is `session_summary` (#44). -/
@[dr_claim "DR-021.c1"]
theorem every_prompt_has_a_name :
    ∀ p ∈ promptSites, ∃ n, p.2 = some n ∧ n ∈ knownPromptNames := by decide

/-- The fact table before #44. -/
def promptSitesBefore : List (String × Option String) :=
  promptSites.map fun p => if p.1 = "logic.session._SUMMARY_PROMPT" then (p.1, none) else p

/-- Before #44: the session summariser's prompt had no name, so no `prompts:` entry could
replace it. Kept as the record of the finding; no longer tagged. -/
theorem summary_prompt_has_no_name_before :
    ("logic.session._SUMMARY_PROMPT", none) ∈ promptSitesBefore ∧
    ∀ p ∈ promptSitesBefore, ∀ n, p.2 = some n → n ∈ knownPromptNames := by decide

/-! ## DR-021.c2, c6: `tuning:` sections over their defaults -/

/-- A YAML scalar or collection, as `yaml.safe_load` gives it. A float is in tenths. -/
inductive PyVal
  | none_
  | bool (b : Bool)
  | int (i : Int)
  | float (tenths : Int)
  | str (s : String)
  | list
  | dict
  deriving DecidableEq, Repr, Inhabited

/-- The least integer `float()` refuses (`OverflowError`): it rounds to `2 ** 1024`. -/
def floatOverflow : Nat := 2 ^ 1024 - 2 ^ 970

/-- The type of a field's default value. -/
inductive FieldTy
  | int | float | str
  deriving DecidableEq, Repr, Inhabited

/-- The value of a non-empty run of ASCII digits. -/
def digitsVal (l : List Char) : Option Nat :=
  if l.isEmpty || !l.all Char.isDigit then none
  else some (l.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)

def signed (l : List Char) (f : List Char → Option Nat) : Option Int :=
  match l with
  | '-' :: ds => (f ds).map fun n => -(n : Int)
  | ds => (f ds).map fun n => (n : Int)

/-- `int(s)` for the strings the tests draw: optional surrounding space, optional `-`, digits. -/
def parseInt (s : String) : Option Int := signed (trimL s.toList) digitsVal

/-- `float(s)` in tenths for the same strings and one-decimal ones (`"1.5"`). -/
def parseTenths (s : String) : Option Int :=
  signed (trimL s.toList) fun l =>
    match l.span (· != '.') with
    | (a, []) => (digitsVal a).map (· * 10)
    | (a, _ :: [b]) => do
      let w ← digitsVal a
      let f ← digitsVal [b]
      pure (w * 10 + f)
    | _ => none
def pyStr : PyVal → String
  | .none_ => "None" | .bool true => "True" | .bool false => "False"
  | .int i => toString i | .float _ => "<float>" | .str s => s | .list => "[…]" | .dict => "{…}"

/-- `_typed(type(current), value)` (#45): a `bool` is no number, a fraction is no count, and only
text (or YAML's empty value, meaning `""`) is text. A number written as text still converts. -/
def coerce : FieldTy → PyVal → Option PyVal
  | .int, .bool _ => none
  | .int, .int i => some (.int i)
  | .int, .float t => if t % 10 = 0 then some (.int (t / 10)) else none
  | .int, .str s => (parseInt s).map .int
  | .int, _ => none
  | .float, .bool _ => none
  | .float, .int i => if i.natAbs ≥ floatOverflow then none else some (.float (i * 10))
  | .float, .float t => some (.float t)
  | .float, .str s => (parseTenths s).map .float
  | .float, _ => none
  | .str, .str s => some (.str s)
  | .str, .none_ => some (.str "")
  | .str, _ => none

/-- `value if isinstance(value, type(current)) else type(current)(value)`, before #45. -/
def coerceBefore : FieldTy → PyVal → Option PyVal
  | .int, .bool b => some (.bool b)          -- `isinstance(True, int)` holds: kept as is
  | .int, .int i => some (.int i)
  | .int, .float t => some (.int (t.tdiv 10))  -- `int(2.7) == 2`
  | .int, .str s => (parseInt s).map .int
  | .int, _ => none
  | .float, .bool b => some (.float (if b then 10 else 0))
  | .float, .int i => some (.float (i * 10))
  | .float, .float t => some (.float t)
  | .float, .str s => (parseTenths s).map .float
  | .float, _ => none
  | .str, .str s => some (.str s)
  | .str, v => some (.str (pyStr v))         -- `str()` accepts anything

/-- What a section's key holds in the config document. -/
inductive Override
  | absent
  | notMapping
  | mapping (kvs : List (String × PyVal))
  deriving DecidableEq, Repr, Inhabited

inductive MergeErr
  | notMapping
  | unknownKeys
  | badType (key : String)
  deriving DecidableEq, Repr, Inhabited

def coerceAllWith (co : FieldTy → PyVal → Option PyVal) (fields : List (String × FieldTy)) :
    List (String × PyVal) → Except MergeErr (List (String × PyVal))
  | [] => .ok []
  | (k, v) :: rest =>
    match fields.lookup k with
    | none => .error .unknownKeys
    | some ty =>
      match co ty v with
      | none => .error (.badType k)
      | some v' => (coerceAllWith co fields rest).map ((k, v') :: ·)

def mergedWith (co : FieldTy → PyVal → Option PyVal) (fields : List (String × FieldTy)) :
    Override → Except MergeErr (List (String × Option PyVal))
  | .absent => .ok (fields.map fun (f, _) => (f, none))
  | .notMapping => .error .notMapping
  | .mapping kvs =>
    if kvs.any (fun (k, _) => (fields.lookup k).isNone) then .error .unknownKeys
    else (coerceAllWith co fields kvs).map fun c => fields.map fun (f, _) => (f, c.lookup f)

def coerceAll (fields : List (String × FieldTy)) := coerceAllWith coerce fields

/-- `Tuning.from_mapping`'s check on the whole `tuning:` document: absent or a mapping is read
section by section, anything else is refused. -/
def fromMappingDoc : Override → Option MergeErr
  | .notMapping => some .notMapping
  | _ => none

/-- `_merged`: each field is `none` (its default kept) or the coerced override. -/
@[py_mirror "logic.tuning._merged" "logic.tuning.Tuning.from_mapping" "logic.tuning._typed"]
def merged (fields : List (String × FieldTy)) : Override →
    Except MergeErr (List (String × Option PyVal)) := mergedWith coerce fields

/-- `_merged` before #45. -/
def mergedBefore (fields : List (String × FieldTy)) : Override →
    Except MergeErr (List (String × Option PyVal)) := mergedWith coerceBefore fields

theorem coerceAll_keys (co : FieldTy → PyVal → Option PyVal) (fields : List (String × FieldTy)) :
    ∀ (kvs c : List (String × PyVal)), coerceAllWith co fields kvs = .ok c →
      c.map (·.1) = kvs.map (·.1)
  | [], c, h => by simp [coerceAllWith] at h; subst h; rfl
  | (k, v) :: rest, c, h => by
    simp only [coerceAllWith] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hr : coerceAllWith co fields rest with
        | error e => simp [hr, Except.map] at h
        | ok c' =>
          simp [hr, Except.map] at h; subst h
          simp [coerceAll_keys co fields rest c' hr]

def errorOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

theorem lookup_none_of_not_mem {α : Type} (c : List (String × α)) (f : String)
    (h : f ∉ c.map (·.1)) : c.lookup f = none := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : (f == k) = false := by simpa using h.1
    simp only [List.lookup, hk]
    exact ih h.2

/-- An absent section keeps every default; a partial one changes only the keys it names. -/
@[dr_claim "DR-021.c2"]
theorem absent_or_partial_changes_nothing (fields : List (String × FieldTy)) :
    merged fields .absent = .ok (fields.map fun (f, _) => (f, none)) ∧
    ∀ kvs res, merged fields (.mapping kvs) = .ok res →
      ∀ f ∉ kvs.map (·.1), ∀ p ∈ res, p.1 = f → p.2 = none := by
  refine ⟨rfl, fun kvs res h f hf p hp hpf => ?_⟩
  simp only [merged, mergedWith] at h
  split at h
  · cases h
  · cases hc : coerceAllWith coerce fields kvs with
    | error e => simp [hc, Except.map] at h
    | ok c =>
      simp [hc, Except.map] at h; subst h
      have hk := coerceAll_keys coerce fields kvs c hc
      simp at hp
      obtain ⟨a, b, _, rfl⟩ := hp
      simp at hpf; subst hpf
      exact lookup_none_of_not_mem c a (by rw [hk]; exact hf)

/-- A value of the field's own type. -/
def hasTy : FieldTy → PyVal → Bool
  | .int, .int _ => true
  | .float, .float _ => true
  | .str, .str _ => true
  | _, _ => false

theorem coerce_hasTy (ty : FieldTy) (v w : PyVal) (h : coerce ty v = some w) : hasTy ty w := by
  cases ty <;> cases v <;> simp [coerce] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, rfl⟩ := h; rfl)

theorem coerceAll_error_of_bad (fields : List (String × FieldTy)) :
    ∀ (kvs : List (String × PyVal)) (k : String) (ty : FieldTy) (v : PyVal),
      (k, v) ∈ kvs → fields.lookup k = some ty → coerce ty v = none →
      ∃ e, coerceAll fields kvs = .error e
  | [], _, _, _, hm, _, _ => by simp at hm
  | (k', v') :: rest, k, ty, v, hm, hl, hc => by
    rcases List.mem_cons.mp hm with he | hr
    · cases he
      exact ⟨.badType k', by simp [coerceAll, coerceAllWith, hl, hc]⟩
    · obtain ⟨e, he⟩ := coerceAll_error_of_bad fields rest k ty v hr hl hc
      simp only [coerceAll] at he
      simp only [coerceAll, coerceAllWith]
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨e, by simp [he, Except.map]⟩

theorem coerceAll_badType (fields : List (String × FieldTy)) :
    ∀ (kvs : List (String × PyVal)) (k : String),
      coerceAll fields kvs = .error (.badType k) →
      ∃ v ty, (k, v) ∈ kvs ∧ fields.lookup k = some ty ∧ coerce ty v = none
  | [], _, h => by simp [coerceAll, coerceAllWith] at h
  | (k', v') :: rest, k, h => by
    simp only [coerceAll, coerceAllWith] at h
    split at h
    · cases h
    · rename_i ty hl
      split at h
      · rename_i hc; cases h; exact ⟨v', ty, by simp, hl, hc⟩
      · cases hr : coerceAllWith coerce fields rest with
        | ok c => simp [hr, Except.map] at h
        | error e =>
          simp [hr, Except.map] at h; subst h
          obtain ⟨v, ty', hm, hl', hc'⟩ := coerceAll_badType fields rest k (by simpa [coerceAll] using hr)
          exact ⟨v, ty', List.mem_cons_of_mem _ hm, hl', hc'⟩

/-- DR-021.c6: "a badly-typed override fails with a `ConfigurationError` naming the section and
key". What is kept has the field's type; `yes`/`no` is never a number or text, a fraction is never
truncated to a count, only text (or YAML's empty value) is text; one badly typed value fails the
whole section; and the key the error names (with the section, in Python) is one whose value is
badly typed (#45). -/
@[dr_claim "DR-021.c6"]
theorem badly_typed_override_refused :
    (∀ ty v w, coerce ty v = some w → hasTy ty w) ∧
    (∀ ty b, coerce ty (.bool b) = none) ∧
    (∀ ty, ty ≠ .str → coerce ty .none_ = none ∧ coerce ty .list = none ∧ coerce ty .dict = none) ∧
    (∀ t : Int, t % 10 ≠ 0 → coerce .int (.float t) = none) ∧
    (∀ v w, coerce .str v = some w → v = .none_ ∨ ∃ s, v = .str s) ∧
    (∀ fields kvs k ty v, (k, v) ∈ kvs → fields.lookup k = some ty → coerce ty v = none →
      ∃ e, merged fields (.mapping kvs) = .error e) ∧
    (∀ fields kvs k, merged fields (.mapping kvs) = .error (.badType k) →
      ∃ v ty, (k, v) ∈ kvs ∧ fields.lookup k = some ty ∧ coerce ty v = none) := by
  refine ⟨coerce_hasTy, fun ty b => by cases ty <;> rfl,
    fun ty h => by cases ty <;> simp_all [coerce], fun t ht => by simp [coerce, ht],
    fun v w h => ?_, fun fields kvs k ty v hm hl hc => ?_, fun fields kvs k h => ?_⟩
  · cases v <;> simp [coerce] at h ⊢
  · simp only [merged, mergedWith]
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨e, he⟩ := coerceAll_error_of_bad fields kvs k ty v hm hl hc
      simp only [coerceAll] at he
      exact ⟨e, by simp [he, Except.map]⟩
  · simp only [merged, mergedWith] at h
    split at h
    · cases h
    · cases hr : coerceAllWith coerce fields kvs with
      | ok c => simp [hr, Except.map] at h
      | error e =>
        simp [hr, Except.map] at h; subst h
        exact coerceAll_badType fields kvs k (by simpa [coerceAll] using hr)

/-- The same inputs as the finding below, now refused, naming the key. -/
example :
    errorOf (merged [("max_tool_rounds", .int)] (.mapping [("max_tool_rounds", .bool true)]))
      = some (.badType "max_tool_rounds") ∧
    errorOf (merged [("max_tool_rounds", .int)] (.mapping [("max_tool_rounds", .float 27)]))
      = some (.badType "max_tool_rounds") ∧
    errorOf (merged [("reasoning_effort", .str)] (.mapping [("reasoning_effort", .list)]))
      = some (.badType "reasoning_effort") := by decide +kernel

/-- Before #45: a badly typed override was accepted: `true` (YAML's `yes`) as
`craft.max_tool_rounds`, `2.7` truncated to `2`, and a list as `classifier.reasoning_effort` (sent
as `"['low']"`). The error naming section and key came only when `type(default)(value)` itself
raised. Kept as the record of the finding; no longer tagged. -/
theorem badly_typed_override_accepted_before :
    (mergedBefore [("max_tool_rounds", .int)] (.mapping [("max_tool_rounds", .bool true)])).toOption
      = some [("max_tool_rounds", some (.bool true))] ∧
    (mergedBefore [("max_tool_rounds", .int)] (.mapping [("max_tool_rounds", .float 27)])).toOption
      = some [("max_tool_rounds", some (.int 2))] ∧
    (mergedBefore [("reasoning_effort", .str)] (.mapping [("reasoning_effort", .list)])).toBool ∧
    errorOf (mergedBefore [("max_tool_rounds", .int)] (.mapping [("max_tool_rounds", .str "abc")]))
      = some (.badType "max_tool_rounds") := by decide +kernel

/-! ## DR-021.c3: the repo-local file is layered last -/

inductive Y
  | leaf (s : String)
  | map (kvs : List (String × Y))
  deriving Repr, Inhabited

def lookupY : List (String × Y) → String → Option Y
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else lookupY rest k

/-- `merged[key] = value` on a dict: replaces the entry in place, or appends one. -/
def setKey : List (String × Y) → String → Y → List (String × Y)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' = k then (k, v) :: rest else (k', v') :: setKey rest k v

/-- `_deep_merge`. -/
@[py_mirror "logic.config._deep_merge"]
def deepMerge (base : List (String × Y)) : List (String × Y) → List (String × Y)
  | [] => base
  | (k, v) :: rest =>
    let v' := match v, lookupY base k with
      | .map ov, some (.map bv) => .map (deepMerge bv ov)
      | _, _ => v
    deepMerge (setKey base k v') rest
termination_by o => sizeOf o
decreasing_by all_goals simp_wf; all_goals omega

/-- `_overlay_workspace_config`: the workspace file, when it exists and is not the file the
search already loaded, merged over the document. -/
@[py_mirror "logic.config._overlay_workspace_config"]
def overlayWorkspace (doc : List (String × Y)) (exists_ sameFile : Bool)
    (overlay : List (String × Y)) : List (String × Y) :=
  if exists_ && !sameFile then deepMerge doc overlay else doc

theorem lookupY_setKey (kvs : List (String × Y)) (k k' : String) (v : Y) :
    lookupY (setKey kvs k v) k' = if k = k' then some v else lookupY kvs k' := by
  induction kvs with
  | nil => simp [setKey, lookupY]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k
    · subst h; by_cases h' : a = k' <;> simp [setKey, lookupY, h']
    · simp only [setKey, h, if_false, lookupY]
      by_cases h' : a = k'
      · subst h'; simp [Ne.symm h]
      · simp [h', ih]

/-- The value a merge gives a key the overlay names: `_deep_merge`'s recursion when both are
mappings, the overlay's value otherwise. -/
def mergedValue (b : Option Y) (v : Y) : Y :=
  match v, b with
  | .map ov, some (.map bv) => .map (deepMerge bv ov)
  | _, _ => v

theorem deepMerge_cons (b : List (String × Y)) (k : String) (v : Y) (rest : List (String × Y)) :
    deepMerge b ((k, v) :: rest) = deepMerge (setKey b k (mergedValue (lookupY b k) v)) rest := by
  rw [deepMerge.eq_def]; rfl

/-- Keys the overlay does not name keep the base's value. -/
theorem deepMerge_untouched (o : List (String × Y)) :
    ∀ (b : List (String × Y)) (k : String), k ∉ o.map (·.1) →
      lookupY (deepMerge b o) k = lookupY b k := by
  induction o with
  | nil => intro b k _; simp [deepMerge]
  | cons p rest ih =>
    intro b k hk
    obtain ⟨k', v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    rw [deepMerge_cons, ih _ _ hk.2, lookupY_setKey, if_neg (fun e => hk.1 e.symm)]

theorem deepMerge_named (o : List (String × Y)) :
    ∀ (b : List (String × Y)) (k : String) (v : Y), (o.map (·.1)).Nodup →
      lookupY o k = some v →
      lookupY (deepMerge b o) k = some (mergedValue (lookupY b k) v) := by
  induction o with
  | nil => intro b k v _ h; simp [lookupY] at h
  | cons p rest ih =>
    intro b k v hnd hl
    obtain ⟨k', v'⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [lookupY] at hl
    rw [deepMerge_cons]
    by_cases h : k' = k
    · subst h
      simp at hl; subst hl
      rw [deepMerge_untouched _ _ _ hnd.1, lookupY_setKey, if_pos rfl]
    · rw [if_neg h] at hl
      rw [ih _ _ _ hnd.2 hl, lookupY_setKey, if_neg h]

def lookupPath : Y → List String → Option Y
  | y, [] => some y
  | .leaf _, _ :: _ => none
  | .map kvs, k :: ks => (lookupY kvs k).bind (lookupPath · ks)

/-- No duplicate keys in any mapping along *path* (a YAML mapping loaded as a dict has none). -/
def nodupAlong : Y → List String → Prop
  | .map kvs, k :: ks =>
    (kvs.map (·.1)).Nodup ∧ (match lookupY kvs k with | some v => nodupAlong v ks | none => True)
  | _, _ => True

/-- Any value the repo-local file sets, at any depth, is the value loading ends with,
whatever the other file had there; and the file the search already loaded is not applied
twice. -/
@[dr_claim "DR-021.c3"]
theorem workspace_value_wins (path : List String) :
    ∀ (b o : List (String × Y)) (s : String), nodupAlong (.map o) path →
      lookupPath (.map o) path = some (.leaf s) →
      lookupPath (.map (overlayWorkspace b true false o)) path = some (.leaf s) ∧
      overlayWorkspace b true true o = b := by
  induction path with
  | nil => intro b o s _ h; simp [lookupPath] at h
  | cons k ks ih =>
    intro b o s hnd hl
    refine ⟨?_, by simp [overlayWorkspace]⟩
    simp only [overlayWorkspace, Bool.not_false, Bool.and_self, if_true]
    simp only [lookupPath] at hl ⊢
    simp only [nodupAlong] at hnd
    cases hv : lookupY o k with
    | none => simp [hv] at hl
    | some v =>
      simp [hv] at hl hnd
      rw [deepMerge_named o b k v hnd.1 hv]
      cases v with
      | leaf t =>
        cases ks with
        | nil => simpa [lookupPath, mergedValue] using hl
        | cons _ _ => simp [lookupPath] at hl
      | map ov =>
        cases hb : lookupY b k with
        | none => simpa [mergedValue] using hl
        | some bv =>
          cases bv with
          | leaf _ => simpa [mergedValue] using hl
          | map bkv =>
            simp only [mergedValue, Option.bind_some]
            have := (ih bkv ov s hnd.2 hl).1
            simpa [overlayWorkspace] using this

/-! ## DR-021.c4: network-tool bounds are not tunable -/

/-- Every `Tuning` section and its fields with their types, as `tuning.py` declares them.
Recomputed from `dataclasses.fields` by a test, which also checks that
`logic.common.tools.web` never reads `Tuning`. -/
def tuningSections : List (String × List (String × FieldTy)) :=
  let tier := [("max_tool_rounds", FieldTy.int), ("max_validation_iterations", .int),
               ("time_budget_seconds", .float), ("max_format_retries", .int)]
  [("context", [("safety_factor", .float), ("reserved_output_fraction", .float),
                ("reserved_output_min", .int), ("reserved_output_max", .int),
                ("max_history_rounds", .int), ("min_usable_context_tokens", .int)]),
   ("tool_output", [("max_chars", .int), ("max_artifacts", .int)]),
   ("shell", [("command_timeout_seconds", .float)]),
   ("editing", [("max_edits_per_call", .int)]),
   ("classifier", [("max_output_tokens", .int), ("reasoning_effort", .str),
                   ("max_history_messages", .int)]),
   ("session", [("max_history_exchanges", .int), ("max_summary_chars", .int),
                ("max_exchange_chars", .int)]),
   ("spark", tier), ("craft", tier), ("forge", tier)]

/-- DR-021 (amended, #26): "The `session` section gains `max_exchange_chars` (default 100,000),
the size each stored prompt and answer in session memory is cut to (DR-004)." The field is in the
`session` section (an int, as the fact table recomputed from `tuning.py` says); the default the
memory mirror cuts at, `SessionCfg.maxExchange`, is 100,000; and what it caps is DR-004.c13's cut
(`AutoSE.AgentLoop.exchange_cut_with_marker`). -/
@[dr_claim "DR-021.c7"]
theorem session_section_has_exchange_cap :
    ("max_exchange_chars", FieldTy.int) ∈ ((tuningSections.lookup "session").getD []) ∧
    ({} : AutoSE.AgentLoop.SessionCfg).maxExchange = some 100000 := by
  refine ⟨by decide, rfl⟩

def networkWords : List String := ["web", "fetch", "url", "byte", "ssrf", "address", "host",
  "network", "search"]

def mentionsNetwork (s : String) : Bool := networkWords.any fun w => isInfix w.toList (lower s)

@[dr_claim "DR-021.c4"]
theorem network_bounds_not_tunable :
    ∀ sec ∈ tuningSections, mentionsNetwork sec.1 = false ∧
      ∀ f ∈ sec.2, mentionsNetwork f.1 = false := by decide +kernel

/-! ## DR-021.c5: craft and forge have separate sections -/

/-- `TierBounds`.
py_state logic.tuning.TierBounds: max_tool_rounds=rounds, max_validation_iterations=iterations, time_budget_seconds=budget, max_format_retries=retries -/
structure Bounds where
  rounds : Int
  iterations : Int
  budget : Int
  retries : Int
  deriving DecidableEq, Repr, Inhabited

/-- `TIERS`, by name. -/
def tierNames : List String := ["spark", "craft", "forge"]

/-- `TierBounds()`: every bound unlimited (DR-030). -/
def defaultBounds : Bounds := ⟨-1, -1, -1, -1⟩

/-- `Tuning.tiers`: one section per name in `tiers`, in that order: the one `given` for it, or
the default. `from_mapping` builds `given` by merging `tuning.<tier>` over the default, and the
constructor fills in the rest (#35). A name in `given` that is not in `tiers` is refused
(`unknownTiers`).
py_state logic.tuning.Tuning: tiers=tiers, context=-(a section merged by `merged` over its defaults; its keys are modelled where they are read), tool_output=-(a section merged by `merged`; read in Tools/Output), shell=-(a section merged by `merged`; read where commands run), editing=-(a section merged by `merged`; its cap is `refusingCapDefaults`), classifier=-(a section merged by `merged`; its cap is `refusingCapDefaults`), session=-(a section merged by `merged`; read by Session/Store) -/
@[py_mirror "logic.tuning.Tuning.__post_init__"]
def tierTuning (tiers : List String) (given : String → Option Bounds) : List (String × Bounds) :=
  tiers.map fun t => (t, (given t).getD defaultBounds)

/-- `Tuning.__post_init__`'s refusal: the names given that are not tiers, sorted
(`ValueError` when there are any). -/
def unknownTiers (tiers given : List String) : List String :=
  (given.filter (· ∉ tiers)).mergeSort (fun a b => decide (a ≤ b))

/-- `_bounds_from_tuning`: `tuning.bounds(tier)`, which is `tuning.tiers[tier]` (#35). Before
#35 it was `getattr(tuning, tier)` over three named fields. -/
@[py_mirror "logic.workflows.staged._bounds_from_tuning" "logic.tuning.TierBounds"
  "logic.tuning.Tuning.bounds"]
def boundsFromTuning (tier : String) (t : List (String × Bounds)) : Option Bounds :=
  t.lookup tier

theorem lookup_tierTuning (tiers : List String) (given : String → Option Bounds) (u : String) :
    (tierTuning tiers given).lookup u =
      if u ∈ tiers then some ((given u).getD defaultBounds) else none := by
  induction tiers with
  | nil => rfl
  | cons t rest ih =>
    simp only [tierTuning, List.map_cons, List.lookup, List.mem_cons] at ih ⊢
    by_cases h : u = t
    · subst h; simp
    · have hb : (u == t) = false := by simpa using h
      simp [hb, h, ih]

/-- Every name in `tiers` has a section, whatever the list: the one configured for it, or the
default. A tier added to `TIERS` is bounded with no other edit (#35, DR-003.c1). -/
theorem every_tier_has_bounds (tiers : List String) (given : String → Option Bounds) (t : String)
    (h : t ∈ tiers) :
    boundsFromTuning t (tierTuning tiers given) = some ((given t).getD defaultBounds) := by
  simp [boundsFromTuning, lookup_tierTuning, h]

/-- Setting one tier's section changes no other tier's. -/
theorem other_tier_unchanged (tiers : List String) (given : String → Option Bounds) (t u : String)
    (b : Bounds) (h : u ≠ t) :
    boundsFromTuning u (tierTuning tiers (fun x => if x = t then some b else given x)) =
      boundsFromTuning u (tierTuning tiers given) := by
  simp [boundsFromTuning, lookup_tierTuning, h]

/-- `craft` reads the `craft:` section and `forge` the `forge:` one, so bounding one leaves the
other as it was. (Since DR-030 both default to unlimited; the 30/40, 3600/7200 figures the DR
quotes are no longer the defaults, but each is still its own section.) -/
@[dr_claim "DR-021.c5"]
theorem craft_and_forge_separate (given : String → Option Bounds) (b : Bounds) :
    boundsFromTuning "craft" (tierTuning tierNames given) = some ((given "craft").getD defaultBounds) ∧
    boundsFromTuning "forge" (tierTuning tierNames given) = some ((given "forge").getD defaultBounds) ∧
    boundsFromTuning "forge" (tierTuning tierNames (fun x => if x = "craft" then some b else given x)) =
      boundsFromTuning "forge" (tierTuning tierNames given) ∧
    boundsFromTuning "craft" (tierTuning tierNames (fun x => if x = "forge" then some b else given x)) =
      boundsFromTuning "craft" (tierTuning tierNames given) ∧
    ("craft", (tuningSections.lookup "forge").getD []) ∈ tuningSections.map
      (fun s => (s.1, s.2)) :=
  ⟨every_tier_has_bounds _ _ _ (by decide), every_tier_has_bounds _ _ _ (by decide),
    other_tier_unchanged _ _ _ _ _ (by decide), other_tier_unchanged _ _ _ _ _ (by decide),
    by decide +kernel⟩

end AutoSE.Providers.Config
