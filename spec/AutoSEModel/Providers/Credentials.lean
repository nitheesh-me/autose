/-
API keys (DR-036, DR-058): `src/logic/credentials.py`, the provider registry's key-related facts
(`src/logic/inference/registry.py`), where a start-up key comes from (`src/logic/config.py`),
Ollama Cloud's budget (`src/logic/inference/ollama_cloud.py`) and the one write AutoSE makes to
the user's `config.yaml` (`src/logic/user_config.py`).

A key is a list of Unicode code points (`Nat`), because `validate_api_key` decides on `ord(c)`
and Python's `str.strip()` decides on `str.isspace()`, which both work per code point.
-/
import AutoSEModel.Trace

namespace AutoSE.Providers.Credentials

/-! ## `validate_api_key` (DR-036.c2) -/

/-- Python's `str.isspace()` on one code point (the Unicode `White_Space`/bidi set it uses). -/
def pyIsSpace (c : Nat) : Bool :=
  (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 32) || c == 0x85 || c == 0xA0 || c == 0x1680 ||
  (0x2000 ≤ c && c ≤ 0x200A) || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F ||
  c == 0x3000

/-- A control character: Unicode general category `Cc` (C0, DEL and C1). -/
def isControl (c : Nat) : Bool := c < 0x20 || (0x7F ≤ c && c ≤ 0x9F)

/-- `str.strip()` with no argument. -/
def pyStrip (s : List Nat) : List Nat :=
  ((s.dropWhile pyIsSpace).reverse.dropWhile pyIsSpace).reverse

def maxKeyLength : Nat := 4096

/-- `some` the stripped key, or `none` where Python raises `ConfigurationError`: any character
that is a space (`str.isspace()`) or a control character (category `Cc`) refuses it, and so
does any character above U+00FF, which a Latin-1 header cannot carry (#156). -/
@[py_mirror "logic.credentials.validate_api_key"]
def validateApiKey (key : List Nat) : Option (List Nat) :=
  let v := pyStrip key
  if v.isEmpty then none
  else if v.length > maxKeyLength then none
  else if v.any (fun c => pyIsSpace c || isControl c) then none
  else if v.any (fun c => decide (c > 0xFF)) then none
  else some v

/-- What DR-036 says an accepted key is. -/
def wellFormedKey (v : List Nat) : Prop :=
  v ≠ [] ∧ v.length ≤ maxKeyLength ∧ ∀ c ∈ v, pyIsSpace c = false ∧ isControl c = false

/-- Every key `validate_api_key` accepts is one DR-036 allows: non-empty, at most 4,096
characters, and free of every Unicode space and control character (#46). -/
@[dr_claim "DR-036.c2"]
theorem validated_key_is_well_formed (key v : List Nat) (h : validateApiKey key = some v) :
    wellFormedKey v := by
  unfold validateApiKey at h
  simp only at h
  split at h
  · cases h
  · rename_i hne
    split at h
    · cases h
    · rename_i hlen
      split at h
      · cases h
      · rename_i hany
        split at h
        · cases h
        cases h
        refine ⟨fun e => hne (by simp [e]), by omega, fun c hc => ?_⟩
        have hc' : (pyIsSpace c || isControl c) = false := by
          cases hh : (pyIsSpace c || isControl c)
          · rfl
          · exact absurd (List.any_eq_true.mpr ⟨c, hc, hh⟩) hany
        simpa using hc'

/-- The same inputs as the refutation below, now refused. -/
example : validateApiKey [97, 0xA0, 98] = none ∧ validateApiKey [97, 0x85, 98] = none ∧
    validateApiKey [97, 0x3000, 98] = none := by decide +kernel

/-- `validate_api_key` before #46: only ASCII (`ord < 0x21` or DEL) was refused. -/
def validateApiKeyBefore (key : List Nat) : Option (List Nat) :=
  let v := pyStrip key
  if v.isEmpty then none
  else if v.length > maxKeyLength then none
  else if v.any (fun c => c < 0x21 || c == 0x7F) then none
  else some v

/-- Before #46: a no-break space (U+00A0) or a NEL (U+0085, both whitespace and a C1 control)
inside a key was accepted. Kept as the record of the finding; no longer tagged. -/
theorem nonascii_space_key_accepted_before :
    validateApiKeyBefore [97, 0xA0, 98] = some [97, 0xA0, 98] ∧ pyIsSpace 0xA0 = true ∧
    validateApiKeyBefore [97, 0x85, 98] = some [97, 0x85, 98] ∧ isControl 0x85 = true ∧
    ¬ wellFormedKey [97, 0xA0, 98] := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, by decide, ?_⟩
  intro ⟨_, _, h⟩
  have := (h 0xA0 (by simp)).1
  simp [pyIsSpace] at this

/-- What `http.client` can send as the key's part of `Authorization: Bearer <key>`: `putheader`
encodes the value as Latin-1, so every code point must be at most U+00FF. -/
def headerEncodable (v : List Nat) : Bool := v.all (· ≤ 0xFF)

/-- `validate_api_key`'s docstring: "Return *key* stripped, or refuse a value that cannot be a
header." Every key it accepts can be sent: each code point is at most U+00FF, so
`http.client` can encode `Authorization: Bearer <key>` (#156). -/
@[dr_claim "CODE.key-header"]
theorem validated_key_is_header_encodable (key v : List Nat) (h : validateApiKey key = some v) :
    headerEncodable v = true := by
  unfold validateApiKey at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hhigh
          cases h
          unfold headerEncodable
          rw [List.all_eq_true]
          intro c hc
          have : decide (c > 0xFF) = false := by
            cases hh : decide (c > 0xFF)
            · rfl
            · exact absurd (List.any_eq_true.mpr ⟨c, hc, hh⟩) hhigh
          simpa using this

/-- The same inputs as the finding below, now refused. -/
example : validateApiKey [97, 0x200B, 98] = none ∧ validateApiKey [97, 0x442, 98] = none ∧
    validateApiKey [97, 0x2060, 98] = none := by decide +kernel

/-- `validate_api_key` before #156 (after #46): spaces and control characters only. -/
def validateApiKeyBeforeHeader (key : List Nat) : Option (List Nat) :=
  let v := pyStrip key
  if v.isEmpty then none
  else if v.length > maxKeyLength then none
  else if v.any (fun c => pyIsSpace c || isControl c) then none
  else some v

/-- Before #156: a zero-width space (U+200B, category `Cf`) or a Cyrillic letter (U+0442) is
neither whitespace nor a control character, so the key was accepted, and every request with it
raised `UnicodeEncodeError` while the header was encoded. DR-036.c2 does not rule either out: the
key is well formed by the DR's own words. Kept as the record of the finding; no longer tagged. -/
theorem key_that_cannot_be_a_header_accepted_before :
    validateApiKeyBeforeHeader [97, 0x200B, 98] = some [97, 0x200B, 98] ∧
    headerEncodable [97, 0x200B, 98] = false ∧
    validateApiKeyBeforeHeader [97, 0x442, 98] = some [97, 0x442, 98] ∧
    headerEncodable [97, 0x442, 98] = false ∧
    wellFormedKey [97, 0x200B, 98] := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, by decide,
    by simp, by simp [maxKeyLength], ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

/-! ## `mask_key` (DR-036.c3) -/

def bullets : List Char := ['•', '•', '•', '•']

@[py_mirror "logic.credentials.mask_key"]
def maskKey (key : List Char) : List Char :=
  if key.isEmpty then [] else bullets ++ (if key.length ≥ 12 then key.drop (key.length - 4) else [])

/-- The last four characters behind `••••`, and nothing at all for a key shorter than 12. -/
@[dr_claim "DR-036.c3"]
theorem mask_shows_at_most_the_tail (key : List Char) (h : key ≠ []) :
    (key.length < 12 → maskKey key = bullets) ∧
    (12 ≤ key.length → maskKey key = bullets ++ key.drop (key.length - 4) ∧
      (key.drop (key.length - 4)).length = 4) := by
  have hne : key.isEmpty = false := by cases key <;> simp_all
  refine ⟨fun hl => ?_, fun hl => ⟨?_, ?_⟩⟩
  · simp [maskKey, hne]; omega
  · simp [maskKey, hne, hl]
  · simp; omega

/-! ## The registry's key facts (DR-036.c6, c8) -/

structure ProviderRow where
  name : String
  isLocal : Bool
  requiresKey : Bool
  servesWindow : Bool
  keyEnv : String
  defaultUrl : String
  deriving DecidableEq, Repr, Inhabited

/-- The registered providers, as `registry.py` registers them (`campus` with `AUTOSE_CAMPUS_URL`
unset, so it has no address). A test recomputes this table from
`available_providers()`. -/
@[py_mirror "logic.inference.registry.Provider" "logic.inference.registry.available_providers"]
def providers : List ProviderRow := [
  ⟨"ollama", true, false, true, "", "http://localhost:11434/v1"⟩,
  ⟨"ollama-cloud", false, true, false, "OLLAMA_API_KEY", "https://ollama.com"⟩,
  ⟨"lm-studio", true, false, false, "", "http://localhost:1234/v1"⟩,
  ⟨"vllm", true, false, false, "", "http://localhost:8000/v1"⟩,
  ⟨"llama-cpp", true, false, false, "", "http://localhost:8080/v1"⟩,
  ⟨"openai-compatible", false, false, false, "", ""⟩,
  ⟨"campus", false, false, false, "", ""⟩]

def lookup (name : String) : Option ProviderRow := providers.find? (·.name == name)

/-- `CredentialStore.environment`: the provider's own variable, or nothing. `env` is the
process environment. -/
@[py_mirror "logic.credentials.CredentialStore.environment"]
def environment (env : String → String) (name : String) : String :=
  match lookup name with
  | some p => if p.keyEnv == "" then "" else env p.keyEnv
  | none => ""

/-- `CredentialStore.resolve`: stored first, then the provider's variable. -/
@[py_mirror "logic.credentials.CredentialStore.resolve"]
def resolve (stored envKey : String) : String := if stored ≠ "" then stored else envKey

theorem only_cloud_has_variable :
    ∀ p ∈ providers, p.keyEnv ≠ "" → p.name = "ollama-cloud" ∧ p.keyEnv = "OLLAMA_API_KEY" := by
  decide

/-- No variable is read for any provider but Ollama Cloud, whatever the environment holds, so no
`OPENAI_API_KEY` reaches an arbitrary endpoint. -/
@[dr_claim "DR-036.c6"]
theorem no_generic_variable (env : String → String) (name : String)
    (h : environment env name ≠ "") : name = "ollama-cloud" := by
  unfold environment at h
  split at h
  · rename_i p hp
    have hmem := List.mem_of_find?_eq_some hp
    have hname : p.name = name := by simpa using List.find?_some hp
    by_cases hk : p.keyEnv = ""
    · simp [hk] at h
    · exact hname ▸ (only_cloud_has_variable p hmem hk).1
  · exact absurd rfl h

/-- `requires_api_key` is true for `ollama-cloud` only. -/
theorem requires_key_only_cloud :
    ∀ p ∈ providers, p.requiresKey = true ↔ p.name = "ollama-cloud" := by decide

/-! ## Where a start-up key comes from (DR-036.c5) -/

/-- `_with_stored_key ∘ _apply_environment`, for the key. `autose` is `AUTOSE_API_KEY` after
`.strip()` (`none` when unset): it wins when it holds a key; an empty or blank one supplies
none. Otherwise the resolved key, else the config file's legacy `inference.api_key`. -/
@[py_mirror "logic.config._with_stored_key" "logic.config._apply_environment"]
def startupKey (autose : Option String) (fileKey stored envKey : String) : String :=
  match autose with
  | some v => if v ≠ "" then v else fallback
  | none => fallback
where
  fallback := let r := resolve stored envKey; if r ≠ "" then r else fileKey

/-- DR-036's order: the first of these that supplies a key. -/
def drOrder (autose : Option String) (fileKey stored envKey : String) : String :=
  match [autose.getD "", stored, envKey, fileKey].find? (· ≠ "") with
  | some k => k
  | none => ""

/-- The start-up key is the first of DR-036's sources that supplies one, whatever the variable
holds, an empty `AUTOSE_API_KEY=` included (#47). -/
@[dr_claim "DR-036.c5"]
theorem startup_key_follows_dr_order (autose : Option String) (fileKey stored envKey : String) :
    startupKey autose fileKey stored envKey = drOrder autose fileKey stored envKey := by
  cases autose with
  | none =>
    by_cases hs : stored = "" <;> by_cases he : envKey = "" <;> by_cases hf : fileKey = "" <;>
      simp_all [startupKey, startupKey.fallback, drOrder, resolve, List.find?]
  | some v =>
    by_cases hv : v = ""
    · subst hv
      by_cases hs : stored = "" <;> by_cases he : envKey = "" <;> by_cases hf : fileKey = "" <;>
        simp_all [startupKey, startupKey.fallback, drOrder, resolve, List.find?]
    · simp [startupKey, drOrder, List.find?, hv]

/-- The same input as the refutation below: the stored key is used. -/
example : startupKey (some "") "" "S" "" = "S" := by decide

/-- `_with_stored_key ∘ _apply_environment` before #47: `AUTOSE_API_KEY` won whenever the
variable was *set* (`in os.environ`), even to the empty string. -/
def startupKeyBefore (autose : Option String) (fileKey stored envKey : String) : String :=
  match autose with
  | some v => v
  | none => let r := resolve stored envKey; if r ≠ "" then r else fileKey

/-- Before #47: an empty `AUTOSE_API_KEY=` in the shell hid a stored key. Kept as the record of
the finding; no longer tagged. -/
theorem empty_autose_key_hides_stored_before :
    startupKeyBefore (some "") "" "S" "" = "" ∧ drOrder (some "") "" "S" "" = "S" := by decide

/-! ## Configuration naming a provider gets its address (DR-036.c15) -/

def defaultProvider : String := "ollama"
/-- `InferenceSettings`' default `base_url`. -/
def defaultBaseUrl : String := "http://localhost:11434/v1"

def conventional (name : String) : String := (lookup name).elim "" (·.defaultUrl)

/-- Before GHSA-c5j5-hcg8-fwqh: the address was fixed from the *file's* provider before
`AUTOSE_PROVIDER` replaced the provider. Empty strings are absent. Kept untagged. -/
def startupAddressBefore (fileProvider fileUrl envProvider envUrl : String) : String × String :=
  let provider := if fileProvider ≠ "" then fileProvider else defaultProvider
  let url := if fileUrl ≠ "" then fileUrl
    else if conventional provider ≠ "" then conventional provider else defaultBaseUrl
  let url := if envUrl ≠ "" then envUrl else url
  let provider := if envProvider ≠ "" then envProvider else provider
  (provider, url)

/-- `_from_document` then `_apply_environment(…, file_base_url=…)`, for provider and address:
`AUTOSE_PROVIDER` with no address from the file or `AUTOSE_BASE_URL` gets its own usual
address, when it has one. -/
@[py_mirror "logic.config._conventional_base_url" "logic.config.load_config"]
def startupAddress (fileProvider fileUrl envProvider envUrl : String) : String × String :=
  let (provider, url) := startupAddressBefore fileProvider fileUrl envProvider envUrl
  if envProvider ≠ "" ∧ envUrl = "" ∧ fileUrl = "" ∧ conventional envProvider ≠ "" then
    (provider, conventional envProvider)
  else (provider, url)

/-- Before the fix (refuted DR-036.c15): `AUTOSE_PROVIDER=ollama-cloud` alone left the local
Ollama address, and the stored Ollama Cloud key went to `localhost:11434`. -/
theorem env_provider_keeps_local_address_before :
    startupAddressBefore "" "" "ollama-cloud" "" = ("ollama-cloud", "http://localhost:11434/v1") ∧
    conventional "ollama-cloud" = "https://ollama.com" := by decide +kernel

/-- **DR-036.c15** ("Configuration naming a provider without a base URL now gets that provider's
conventional address"), for `AUTOSE_PROVIDER` too: named with no address anywhere, a provider
that has a usual address gets it. -/
@[dr_claim "DR-036.c15"]
theorem env_provider_gets_its_address (fp e : String) (he : e ≠ "") (hc : conventional e ≠ "") :
    startupAddress fp "" e "" = (e, conventional e) := by
  simp [startupAddress, startupAddressBefore, he, hc]

/-- **DR-036.c18**: the same, stated for the amendment. -/
@[dr_claim "DR-036.c18"]
theorem env_provider_named_alone_gets_its_address (fp e : String) (he : e ≠ "")
    (hc : conventional e ≠ "") : (startupAddress fp "" e "").2 = conventional e := by
  rw [env_provider_gets_its_address fp e he hc]

/-- In the file it holds: `provider: X` alone gets X's address. -/
theorem file_provider_gets_address (p : String) (h : conventional p ≠ "") (hp : p ≠ "") :
    startupAddress p "" "" "" = (p, conventional p) := by
  simp [startupAddress, startupAddressBefore, h, hp]

/-! ## Ollama Cloud's budget (DR-036.c7) -/

def comfortableContext : Nat := 32768

/-- `_published_context`: the first `*.context_length` entry with a positive value. Each entry is
(whether its key ends in `.context_length`, its value after `_positive_int`). -/
@[py_mirror "logic.inference.ollama_cloud._published_context"]
def publishedContext : List (Bool × Option Nat) → Option Nat
  | [] => none
  | (true, some n) :: rest => if n > 0 then some n else publishedContext rest
  | _ :: rest => publishedContext rest

/-- `_to_model_info`'s window: (context_length, context_length_measured, max_context_length).
`shown` is `/api/show`'s published maximum, `details` the listing's own `context_length`. -/
@[py_mirror "logic.inference.ollama_cloud._to_model_info"]
def cloudWindow (shown : Option (Option Nat)) (details : Option Nat) : Nat × Bool × Option Nat :=
  let maximum := match shown with
    | some (some m) => if m > 0 then some m else details
    | _ => details
  match maximum with
  | some m => (m, true, some m)
  | none => (comfortableContext, false, none)

/-- The published maximum (from `/api/show`, else the listing), marked as known; with none,
32,768, marked as an assumption. -/
@[dr_claim "DR-036.c7"]
theorem cloud_budget (shown : Option (Option Nat)) (details : Option Nat) :
    (∀ m, m > 0 → shown = some (some m) → cloudWindow shown details = (m, true, some m)) ∧
    ((shown = none ∨ shown = some none) → details = none →
      cloudWindow shown details = (32768, false, none)) := by
  constructor
  · intro m hm h; subst h; simp [cloudWindow, hm]
  · intro h hd; subst hd; rcases h with h | h <;> subst h <;> rfl

/-! ## The default for new sessions (DR-036.c13, c14, c17) -/

/-- A YAML document as its leaves: dotted path ↦ scalar (`none`: absent). -/
abbrev Doc := List String → Option String

def setLeaf (d : Doc) (k : List String) (v : String) : Doc :=
  fun k' => if k' = k then some v else d k'

/-- The updates `save_default_inference` hands `update_yaml_scalars`. -/
def defaultUpdates (provider model url : String) : List (List String × String) :=
  [(["inference", "provider"], provider), (["inference", "base_url"], url),
   (["inference", "model"], model)]

/-- `save_default_inference` → `_with_updates`: the document a write leaves (either the line
edit, kept only when it parses to exactly this, or a `safe_dump` of it). -/
@[py_mirror "logic.user_config.save_default_inference" "logic.user_config._with_updates"]
def saveDefault (d : Doc) (provider model url : String) : Doc :=
  (defaultUpdates provider model url).foldl (fun acc (k, v) => setLeaf acc k v) d

/-- It never writes a key, and one the user put there by hand is left as it was: every path
but the three it sets reads back exactly as before. -/
@[dr_claim "DR-036.c13"]
theorem default_never_touches_key (d : Doc) (provider model url : String) (k : List String)
    (h : k ∉ (defaultUpdates provider model url).map (·.1)) :
    saveDefault d provider model url k = d k ∧
    ["inference", "api_key"] ∉ (defaultUpdates provider model url).map (·.1) := by
  simp [defaultUpdates] at h
  refine ⟨?_, by simp [defaultUpdates]⟩
  simp [saveDefault, defaultUpdates, List.foldl, setLeaf, h.1, h.2.1, h.2.2]

/-- `update_yaml_scalars`' return value: whether the comments were kept. The line editor's
result is used whenever it exists and parses to the expected document. -/
@[py_mirror "logic.user_config.update_yaml_scalars"]
def commentsKept (lineEditSucceeded parsesToExpected : Bool) : Bool :=
  lineEditSucceeded && parsesToExpected

/-- Before #60: DR-036 said the round trip is `safe_load`/`safe_dump` and comments are lost; since
DR-059 a file the line editor can change keeps them. Kept as the record of the finding. -/
theorem comments_are_kept_before : commentsKept true true = true := by decide

/-- DR-036 (amended, #60): the keys are edited in place and comments are kept; a file the line
editor cannot vouch for (its edit fails, or does not parse to the expected document) is
rewritten whole, and then its comments are lost. -/
@[dr_claim "DR-036.c14"]
theorem comments_kept_unless_rewritten :
    commentsKept true true = true ∧ ∀ a b, commentsKept a b = true ↔ (a = true ∧ b = true) := by
  refine ⟨rfl, fun a b => ?_⟩
  cases a <;> cases b <;> simp [commentsKept]

/-- `user_config_dir() / "config.yaml"` as path components: Windows `%APPDATA%/AutoSE` (or
`~/AppData/Roaming/AutoSE`), else `$XDG_CONFIG_HOME/autose` (or `~/.config/autose`). -/
@[py_mirror "logic.user_config.user_config_file" "logic.user_config.user_config_dir"]
def userConfigFile (windows : Bool) (appdata xdg home : List String) : List String :=
  if windows then
    (if appdata ≠ [] then appdata else home ++ ["AppData", "Roaming"]) ++ ["AutoSE", "config.yaml"]
  else
    (if xdg ≠ [] then xdg else home ++ [".config"]) ++ ["autose", "config.yaml"]

/-- The file written is never a repository's `.autose/config.yaml`: its directory is always
`autose` or `AutoSE`, never `.autose`. -/
@[dr_claim "DR-036.c17"]
theorem default_goes_to_user_file (windows : Bool) (appdata xdg home : List String) :
    ∃ pre dir, userConfigFile windows appdata xdg home = pre ++ [dir, "config.yaml"] ∧
      dir ≠ ".autose" := by
  unfold userConfigFile
  split
  · exact ⟨(if appdata ≠ [] then appdata else home ++ ["AppData", "Roaming"]), "AutoSE",
      by simp, by decide⟩
  · exact ⟨(if xdg ≠ [] then xdg else home ++ [".config"]), "autose", by simp, by decide⟩

/-! ## Connect and Reload, and `AUTOSE_API_KEY` (Providers-903, GHSA-m4wq-v2vg-x428) -/

/-- When `load_config` runs: once at start-up, or again on the dashboard's Reload, after Connect,
and after any later reload of a default set in Settings. -/
inductive LoadMoment where
  | startup
  | reload
  deriving DecidableEq, Repr

/-- `load_config(..., environment_key_for=target)`, for the key. `target` is `none` at start-up;
on a reload it is whether the configuration now names the provider and address configured at
start-up (`_same_target`). The variable and a legacy `inference.api_key` are applied only then;
otherwise both are dropped and `_with_stored_key` reads the stored key. -/
@[py_mirror "logic.config.load_config" "logic.config._same_target"]
def loadConfigKey (target : Option Bool) (autose : Option String) (fileKey stored envKey : String) :
    String :=
  match target with
  | none => startupKey autose fileKey stored envKey
  | some same =>
    startupKey (if same then autose else none) (if same then fileKey else "") stored envKey

/-- `SessionBridge.connect`: the typed key is saved for `openai-compatible`, `config.yaml` is
rewritten to `provider: openai-compatible` at the server's address (its `api_key` popped), and
`reload()` calls `load_config` with the start-up target. `same` is whether that server is the
provider and address the variable was given for at start-up. -/
@[py_mirror "gui.bridge.SessionBridge.connect" "gui.bridge.SessionBridge.reload"]
def keyAfterConnect (autose : Option String) (typed : String) (same : Bool) : String :=
  loadConfigKey (some same) autose "" typed ""

/-- Before the fix: `load_config` applied the variable to whatever provider the file named, at
every load. -/
def keyAfterConnectBefore (autose : Option String) (typed : String) : String :=
  startupKey autose "" typed ""

/-- DR-036's order, with `AUTOSE_API_KEY` taken "for the configured provider, at start-up" only:
on a later load, only while that provider (at that address) is still the one configured; a key
written into the file by hand likewise. -/
def drKeyAt : LoadMoment → Bool → Option String → String → String → String → String
  | .startup, _, autose, fileKey, stored, envKey => drOrder autose fileKey stored envKey
  | .reload, same, autose, fileKey, stored, envKey =>
    drOrder (if same then autose else none) (if same then fileKey else "") stored envKey

/-- The target `load_config` is given at each moment. -/
def targetAt : LoadMoment → Bool → Option Bool
  | .startup, _ => none
  | .reload, same => some same

/-- DR-036.c5 at every load (GHSA-m4wq-v2vg-x428): the key `load_config` gives the configured
provider is DR-036's order, with `AUTOSE_API_KEY` applied at start-up, and on a reload (the
dashboard's Reload, Connect) only while the configuration names the provider and address it was
for at start-up. After Connect to another server, its stored, typed key comes first. -/
@[dr_claim "DR-036.c5"]
theorem reload_keeps_env_key_to_its_target (m : LoadMoment) (same : Bool) (autose : Option String)
    (fileKey stored envKey : String) :
    loadConfigKey (targetAt m same) autose fileKey stored envKey =
      drKeyAt m same autose fileKey stored envKey ∧
    (∀ typed, typed ≠ "" → keyAfterConnect autose typed false = typed) := by
  refine ⟨?_, ?_⟩
  · cases m <;> cases same <;>
      simp [loadConfigKey, targetAt, drKeyAt, startup_key_follows_dr_order]
  · intro typed h
    simp [keyAfterConnect, loadConfigKey, startupKey, startupKey.fallback, resolve, h]

/-- DR-036.c901 (the GHSA-m4wq-v2vg-x428 amendment): on a reload the variable is applied only
while the configuration names the provider and address it was for at start-up; for any other,
the key is what the credentials file and the rest of the order give, as if it were unset. -/
@[dr_claim "DR-036.c901" "DR-036.c20"]
theorem reload_applies_variable_only_to_its_target (autose : Option String)
    (fileKey stored envKey : String) :
    loadConfigKey (some false) autose fileKey stored envKey =
      loadConfigKey none none "" stored envKey ∧
    loadConfigKey (some true) autose fileKey stored envKey =
      loadConfigKey none autose fileKey stored envKey := by
  simp [loadConfigKey]

/-- Before the fix: with `AUTOSE_API_KEY=sk-env` in the shell (for Ollama Cloud, say),
connecting to a server with its key `sk-typed` left the default holding `sk-env`, which every
request to that server then carried. Kept untagged as the record of the finding. -/
theorem connect_sends_env_key_before :
    keyAfterConnectBefore (some "sk-env") "sk-typed" = "sk-env" ∧
    drKeyAt .reload false (some "sk-env") "" "sk-typed" "" = "sk-typed" := by decide

/-- Now: the same Connect leaves the typed key. -/
example : keyAfterConnect (some "sk-env") "sk-typed" false = "sk-typed" := by decide

/-- The dashboard's default after the reload follows a `ProviderKey` built on the reloaded key
(`_pick_up_keys`); `check()` moves it only when the file changes again. -/
@[py_mirror "gui.bridge.SessionBridge._pick_up_keys" "logic.credentials.ProviderKey.check"]
def defaultAfterConnect (autose : Option String) (typed : String) (same fileChangedAgain : Bool)
    : String :=
  if fileChangedAgain then typed else keyAfterConnect autose typed same

def defaultAfterConnectBefore (autose : Option String) (typed : String) (fileChangedAgain : Bool)
    : String :=
  if fileChangedAgain then typed else keyAfterConnectBefore autose typed

/-- DR-058.c901 (GHSA-m4wq-v2vg-x428): when Connect names a server other than the one configured
at start-up, the stored key it saved replaced what was there, and the dashboard's default, which
new sessions start on, holds it, whatever the shell's `AUTOSE_API_KEY` is. (Connect to the
start-up server itself keeps DR-036's start-up order, the variable first; not covered here.) -/
@[dr_claim "DR-058.c901"]
theorem new_session_on_replaced_key (autose : Option String) (typed : String) (changed : Bool)
    (h : typed ≠ "") : defaultAfterConnect autose typed false changed = typed := by
  cases changed
  · simp [defaultAfterConnect, keyAfterConnect, loadConfigKey, startupKey, startupKey.fallback,
      resolve, h]
  · simp [defaultAfterConnect]

/-- Before the fix: the stored key was replaced after start-up (nothing, then `sk-typed`), yet a
new session started on `sk-env`. Untagged. -/
theorem new_session_not_on_replaced_key_before :
    let storedAtStart := ""
    let storedNow := "sk-typed"
    storedAtStart ≠ storedNow ∧
    defaultAfterConnectBefore (some "sk-env") storedNow false = "sk-env" ∧
    defaultAfterConnectBefore (some "sk-env") storedNow false ≠ storedNow := by decide

/-- Without `AUTOSE_API_KEY` the reload is right either way: the typed key is the default's. -/
theorem connect_without_env_key (typed : String) (same : Bool) (h : typed ≠ "") :
    keyAfterConnect none typed same = typed := by
  cases same <;> simp [keyAfterConnect, loadConfigKey, startupKey, startupKey.fallback, resolve, h]

/-- `allowed_key` on addresses already normalised: the only key that may go to *url*, when a
workspace file (or a session record) chose it; `none` when any may. `allowedKeyAt` is the mirror,
with the normalisation. -/
def allowedKey (keyless : List (String × String)) (url : String) : Option String :=
  (keyless.find? (·.1 == url)).map (·.2)

def lowerAsciiC (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- `(url or "").strip().rstrip("/").lower()`, on ASCII addresses (`str.lower` and `str.strip`
are Unicode-wide; the differential test draws ASCII). -/
def keylessKey (url : String) : String :=
  String.ofList ((url.trimAscii.toString.toList.reverse.dropWhile (· == '/')).reverse.map lowerAsciiC)

/-- `allowed_key(url, keyless)`: `none` for no mapping or an empty one, else the key the mapping
gives the normalised address. -/
@[py_mirror "logic.connections.allowed_key"]
def allowedKeyAt (keyless : Option (List (String × String))) (url : String) : Option String :=
  match keyless with
  | none | some [] => none
  | some kvs => allowedKey kvs (keylessKey url)

theorem allowedKeyAt_some (kvs : List (String × String)) (url : String) (h : kvs ≠ []) :
    allowedKeyAt (some kvs) url = allowedKey kvs (keylessKey url) := by
  cases kvs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- The key `provider_settings` and `_connection` attach: the address's own, else the stored
one. -/
@[py_mirror "logic.connections.provider_settings" "logic.connections._connection"]
def keyFor (keyless : List (String × String)) (url : String) (stored : String) : String :=
  (allowedKey keyless url).getD stored

/-- `_adopt_key`: a saved key replaces the default's, except at an address that keeps its own. -/
@[py_mirror "gui.bridge.SessionBridge._adopt_key"]
def adoptKey (keyless : List (String × String)) (url old new : String) : String :=
  if (allowedKey keyless url).isSome then old else new

/-- `set_default`, and `connect` with no key typed: an address a workspace file chose is not
saved as the user's own. -/
@[py_mirror "gui.bridge.SessionBridge.set_default"]
def defaultSavable (keyless : List (String × String)) (url : String) : Bool :=
  (allowedKey keyless url).isNone

/-- **DR-036.c19**: at an address a workspace file chose, no stored key is attached, whatever
is stored, a key saved later does not replace the one in use, and the address is not saved as
the user's own default. -/
@[dr_claim "DR-036.c19"]
theorem keyless_address_gets_only_its_own_key (keyless : List (String × String))
    (url own : String) (h : allowedKey keyless url = some own) :
    (∀ stored, keyFor keyless url stored = own) ∧
      (∀ old new, adoptKey keyless url old new = old) ∧
      defaultSavable keyless url = false := by
  refine ⟨fun stored => ?_, fun old new => ?_, ?_⟩
  · simp [keyFor, h]
  · simp [adoptKey, h]
  · simp [defaultSavable, h]

end AutoSE.Providers.Credentials
