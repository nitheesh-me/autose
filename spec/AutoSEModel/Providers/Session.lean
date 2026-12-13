/-
Switching providers per session and following a rotated key (DR-036, DR-058):
`logic.connections.provider_settings`, `Session.use_provider`, `Session._explicit_window`,
`Session.return_to_recorded_model` with `_recorded_address`, `ProviderKey.check`, and the key gate
at the start of `Session.stream`.

Text is abstracted to what the code decides on. A recorded URL carries its `urlsplit` scheme and
its `rstrip("/")` form as inputs. The model listing and the credentials file are oracles.
-/
import AutoSEModel.Trace
import AutoSEModel.Providers.Credentials

namespace AutoSE.Providers.Session
open AutoSE.Providers.Credentials

/-! ## `provider_settings` (DR-036.c8, c11) -/

structure Settings where
  provider : String
  url : String
  key : String
  model : String
  deriving DecidableEq, Repr, Inhabited

def cloudRow : ProviderRow :=
  ⟨"ollama-cloud", false, true, false, "OLLAMA_API_KEY", "https://ollama.com"⟩

/-- The one refusal for a missing key (`missing_key_message`), since #48. -/
@[py_mirror "logic.connections.missing_key_message"]
def needsKey (p : ProviderRow) : String :=
  p.name ++ " needs an API key. Add one in the dashboard's settings" ++
    (if p.keyEnv ≠ "" then " or set " ++ p.keyEnv else "") ++ "."

/-- The refusal a switch or a new default gives (`provider_settings`). -/
def switchNeedsKey (p : ProviderRow) : String := needsKey p

/-- The refusal a start-up or a turn gives (`_missing_key_warning`): the same text. -/
@[py_mirror "logic.session._missing_key_warning"]
def turnNeedsKey (p : ProviderRow) : String := needsKey p

/-- `_missing_key_warning` before #48: its own text, with a comma before "or set". -/
def turnNeedsKeyBefore (p : ProviderRow) : String :=
  p.name ++ " needs an API key. Add one in the dashboard's settings" ++
    (if p.keyEnv ≠ "" then ", or set " ++ p.keyEnv else "") ++ "."

/-- `rstrip("/")`, as `InferenceSettings.__post_init__` applies to every address. -/
def rstripSlash (s : String) : String := String.ofList ((s.toList.reverse.dropWhile (· == '/')).reverse)

/-- The address: the given one, else the session's own on the same provider, else the usual. -/
def urlOf (p : ProviderRow) (base : Settings) (given : String) : String :=
  if given ≠ "" then given
  else if p.name = base.provider ∧ base.url ≠ "" then base.url else p.defaultUrl

/-- Split `scheme://rest` (none without `://`). -/
def splitScheme : List Char → Option (List Char × List Char)
  | ':' :: '/' :: '/' :: rest => some ([], rest)
  | c :: rest => (splitScheme rest).map fun (a, b) => (c :: a, b)
  | [] => none

def lowerAscii (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- `same_address`: neither empty; scheme and host compared without case, the path as written
with trailing `/` dropped. Abstraction: addresses have the form `scheme://host/path` with no
query or fragment (`urlsplit`'s `query` is compared in Python, the fragment ignored); an address
without `://` is not modelled (the `none` branch is a placeholder, and the differential test
samples `scheme://` addresses and the empty one). A host with one bracket and not the other is
one `urlsplit` cannot read, the same as no other. -/
@[py_mirror "logic.inference.settings.same_address"]
def sameAddress (a b : String) : Bool :=
  let norm (s : String) : List Char × List Char × List Char :=
    match splitScheme s.toList with
    | some (scheme, rest) =>
      (scheme.map lowerAscii, (rest.takeWhile (· != '/')).map lowerAscii,
        ((rest.dropWhile (· != '/')).reverse.dropWhile (· == '/')).reverse)
    | none => ([], [], (s.toList.reverse.dropWhile (· == '/')).reverse)
  -- `urlsplit` refuses a host with one bracket and not the other (`ValueError`): no match.
  let readable (s : String) : Bool :=
    let host := match splitScheme s.toList with
      | some (_, rest) => rest.takeWhile (· != '/')
      | none => []
    host.contains '[' == host.contains ']'
  a != "" && b != "" && readable a && readable b && norm a == norm b

/-- The key: stored or environment, else the session's own on the same provider at the same
address (GHSA-m4wq-v2vg-x428: at another address it could be a key from outside the store
reaching a server it was not given for). -/
def keyOf (p : ProviderRow) (base : Settings) (url resolved : String)
    (keyless : Option (List (String × String)) := none) : String :=
  match Credentials.allowedKeyAt keyless url with
  | some own => own
  | none =>
    if resolved ≠ "" then resolved
    else if p.name = base.provider ∧ sameAddress url base.url = true then base.key else ""

/-- `provider_settings(base, provider, model, base_url=given, credentials=…)`. `resolved` is
`CredentialStore.resolve(provider)`. -/
@[py_mirror "logic.connections.provider_settings"]
def providerSettings (base : Settings) (provider model : String) (given : String)
    (resolved : String) (keyless : Option (List (String × String)) := none) :
    Except String Settings :=
  match lookup provider with
  | none => .error ("unknown inference provider '" ++ provider ++ "'")
  | some p =>
    if urlOf p base given = "" then
      .error (p.name ++ " has no conventional address; give a base_url to use it")
    else if p.requiresKey = true ∧ keyOf p base (urlOf p base given) resolved keyless = "" then
      .error (switchNeedsKey p)
    else .ok ⟨p.name, rstripSlash (urlOf p base given),
      keyOf p base (urlOf p base given) resolved keyless, model⟩

/-- `setup_from_config`'s gate: a configured provider that needs a key and has none gives a setup
with no model (never ready) and this warning, before anything is contacted. -/
@[py_mirror "logic.session.setup_from_config"]
def startupGate (configured : Settings) : Option String :=
  match lookup configured.provider with
  | some p => if p.requiresKey && configured.key == "" then some (turnNeedsKey p) else none
  | none => none

/-- A switch (`use_provider`), a new default (`setup_for_provider`, which calls
`provider_settings` first) and a start-up configured for Ollama Cloud with no key are all refused
up front, with a message naming where to add one. -/
@[dr_claim "DR-036.c8"]
theorem no_key_refused_up_front (base : Settings) (model given : String)
    (hb : base.provider ≠ "ollama-cloud" ∨ base.key = "") :
    providerSettings base "ollama-cloud" model given "" =
      .error "ollama-cloud needs an API key. Add one in the dashboard's settings or set OLLAMA_API_KEY." ∧
    startupGate ⟨"ollama-cloud", base.url, "", base.model⟩ =
      some "ollama-cloud needs an API key. Add one in the dashboard's settings or set OLLAMA_API_KEY." ∧
    (∀ p ∈ providers, p.requiresKey = true ↔ p.name = "ollama-cloud") := by
  have hl : lookup "ollama-cloud" = some cloudRow := by decide +kernel
  refine ⟨?_, by simp [startupGate, hl, turnNeedsKey, needsKey, cloudRow], requires_key_only_cloud⟩
  have hurl : urlOf cloudRow base given ≠ "" := by
    unfold urlOf; split
    · assumption
    · split
      · simp_all
      · simp [cloudRow]
  have hkey : keyOf cloudRow base (urlOf cloudRow base given) "" = "" := by
    unfold keyOf
    simp only [Credentials.allowedKeyAt]
    rcases hb with hb | hb
    · have : ¬ cloudRow.name = base.provider := fun h => hb (by rw [← h]; rfl)
      simp [this]
    · simp [hb]
  simp only [providerSettings, hl, hurl, hkey, ite_false]
  have hr : cloudRow.requiresKey = true := rfl
  simp only [hr, and_self, ite_true]
  rfl

/-- `Session.use_provider`: every refusal (`provider_settings`, `require_model`) comes before the
first assignment to the session. `listed` is the provider's listing (a failure is `[]`).
The result is the session's new settings, or the refusal. -/
@[py_mirror "logic.session.Session.use_provider"]
def useProvider (current : Settings) (provider model given resolved : String) :
    Except String Settings := do
  let s ← providerSettings current provider model given resolved
  if s.model = "" then throw "no model selected"
  return s

/-- What the session holds afterwards: a refusal leaves it as it was. -/
def afterSwitch (current : Settings) (r : Except String Settings) : Settings :=
  match r with
  | .ok s => s
  | .error _ => current

@[dr_claim "DR-036.c11"]
theorem refusal_changes_nothing (current : Settings) (provider model given resolved : String)
    (e : String) (h : useProvider current provider model given resolved = .error e) :
    afterSwitch current (useProvider current provider model given resolved) = current := by
  rw [h]; rfl

/-! ## `_explicit_window` (DR-036.c10) -/

/-- `chosen` is a window picked in this session (`_chosen_window`), `serves` whether the target
provider serves requested windows, `configured` the configured window and its provider. -/
@[py_mirror "logic.session.Session._explicit_window"]
def explicitWindow (chosen : Option Nat) (serves : Bool) (configured : Option Nat)
    (target configuredProvider : String) : Option Nat :=
  match chosen with
  | some w => if w > 0 && serves then some w else fallback
  | none => fallback
where
  fallback := match configured with
    | some c => if c > 0 && target == configuredProvider then some c else none
    | none => none

/-- A picked window carries over only to a runtime that honours requested windows; otherwise
only a window configured for that very provider applies. -/
@[dr_claim "DR-036.c10"]
theorem picked_window_needs_honouring_runtime (chosen : Option Nat) (serves : Bool)
    (configured : Option Nat) (target cp : String) (w : Nat)
    (h : explicitWindow chosen serves configured target cp = some w) :
    (serves = true ∧ chosen = some w) ∨ (target = cp ∧ configured = some w) := by
  unfold explicitWindow explicitWindow.fallback at h
  cases chosen <;> cases configured <;> simp_all <;> split at h <;> simp_all

/-! ## `return_to_recorded_model` (DR-058.c1–c5, c13) -/

/-- A recorded address: its text, its `urlsplit` scheme, and its `rstrip("/")` form. -/
structure RecUrl where
  text : String
  scheme : String
  stripped : String
  deriving DecidableEq, Repr, Inhabited


/-- Before GHSA-c5j5-hcg8-fwqh: `_recorded_address` checked the address only for a provider that
needs a key. Kept untagged as the record of the finding. -/
def recordedAddressBefore (provider : String) (u : RecUrl) : Option String :=
  if u.text = "" || !(u.scheme == "http" || u.scheme == "https") then none
  else match lookup provider with
    | none => none
    | some p => if p.requiresKey && u.stripped != rstripSlash p.defaultUrl then none else some u.text

/-- `_recorded_address(provider, recorded, keyed=…)`: `some` the record's address when it may be
followed. `keyed` is whether the provider has a stored key (`credentials.usable(provider)`). -/
@[py_mirror "logic.session._recorded_address"]
def recordedAddress (provider : String) (u : RecUrl) (keyed : Bool := false) : Option String :=
  if u.text = "" || !(u.scheme == "http" || u.scheme == "https") then none
  else match lookup provider with
    | none => none
    | some p =>
      if (p.requiresKey || keyed) && u.stripped != rstripSlash p.defaultUrl then none
      else some u.text

/-- Followed only when http(s), and for a provider that needs a key, or has a stored one, only at
its usual address. -/
@[dr_claim "DR-058.c13"]
theorem recorded_address_rule (provider : String) (u : RecUrl) (keyed : Bool) (v : String)
    (h : recordedAddress provider u keyed = some v) :
    v = u.text ∧ (u.scheme = "http" ∨ u.scheme = "https") ∧
    ∀ p, lookup provider = some p → (p.requiresKey = true ∨ keyed = true) →
      u.stripped = rstripSlash p.defaultUrl := by
  unfold recordedAddress at h
  split at h
  · cases h
  · rename_i hs
    simp at hs
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i hk
        simp at h hk
        refine ⟨h.symm, by by_cases hh : u.scheme = "http" <;> simp_all, fun q hq hr => ?_⟩
        rw [hp] at hq; cases hq
        exact hk (by rcases hr with hr | hr <;> simp [hr])

inductive Event where
  | modelSelected
  | providerNotRestored
  deriving DecidableEq, Repr

inductive Outcome where
  | nothing
  | stay (reason : String)
  | restored (s : Settings)
  deriving DecidableEq, Repr

structure Reopen where
  outcome : Outcome
  /-- The address and key the one listing was sent to, if any. -/
  contacted : Option (String × String)
  events : List Event
  /-- The session's settings afterwards. -/
  after : Settings
  deriving DecidableEq, Repr

/-- What follows the address and key being settled: one listing, then switch or stay. -/
def finish (current : Settings) (provider model : String) (r : Except String Settings)
    (listing : Option (List String)) (same : Bool := false) : Reopen :=
  match r with
  | .error e => ⟨.stay e, none, [.providerNotRestored], current⟩
  | .ok s =>
    match listing with
    | none => ⟨.stay ("nothing answered at " ++ s.url), some (s.url, s.key),
        [.providerNotRestored], current⟩
    | some names =>
      -- On the same provider `select_model(model)` keeps the session's own address and key.
      if model ∈ names then ⟨.restored s, some (s.url, s.key), [.modelSelected],
        if same then { current with model } else s⟩
      else ⟨.stay (provider ++ " does not offer " ++ model ++ " now"), some (s.url, s.key),
        [.providerNotRestored], current⟩

/-- `_unusable_reason`: why a recorded provider cannot be used now. -/
@[py_mirror "logic.session._unusable_reason"]
def unusableReason (provider resolved error : String) : String :=
  match lookup provider with
  | none => provider ++ " is not available here"
  | some p => if p.requiresKey = true ∧ resolved = "" then "no API key is saved for " ++ provider
    else error

def withReason (provider resolved : String) : Except String Settings → Except String Settings
  | .error e => .error (unusableReason provider resolved e)
  | .ok s => .ok s

theorem withReason_ok {provider resolved : String} {r : Except String Settings} {s : Settings}
    (h : withReason provider resolved r = .ok s) : r = .ok s := by
  cases r <;> simp [withReason] at h ⊢; exact h

/-- The `base_url` handed to `provider_settings`: none on the same provider, else the record's
when it may be followed. -/
def givenFor (current : Settings) (provider : String) (u : RecUrl) (resolved : String := "") :
    String :=
  if provider == current.provider then "" else (recordedAddress provider u (resolved != "")).getD ""

/-- `Session.return_to_recorded_model`. `resolved` is the record's provider's key from the
credentials store; `listing` the one listing's answer (`none`: it raised). The same-provider
branch goes through `select_model`, which keeps the current address and key. -/
@[py_mirror "logic.session.Session.return_to_recorded_model" "logic.session.Session._stay"]
def returnToRecorded (current : Settings) (provider model : String) (u : RecUrl)
    (resolved : String) (listing : Option (List String)) : Reopen :=
  if provider = "" ∨ model = "" then ⟨.nothing, none, [], current⟩
  else if provider = current.provider ∧ model = current.model then ⟨.nothing, none, [], current⟩
  else finish current provider model (withReason provider resolved
    (providerSettings current provider model (givenFor current provider u resolved) resolved)) listing
    (provider = current.provider)

theorem finish_contacted {current : Settings} {provider model : String}
    {r : Except String Settings} {listing : Option (List String)} {same : Bool} {url key : String}
    (h : (finish current provider model r listing same).contacted = some (url, key)) :
    ∃ s, r = .ok s ∧ s.url = url ∧ s.key = key := by
  unfold finish at h
  cases r with
  | error e => cases h
  | ok s =>
    refine ⟨s, rfl, ?_⟩
    cases listing with
    | none => simp at h; exact ⟨h.1, h.2⟩
    | some names => simp only at h; split at h <;> (simp at h; exact ⟨h.1, h.2⟩)

theorem providerSettings_ok {base : Settings} {provider model given resolved : String}
    {s : Settings} (h : providerSettings base provider model given resolved = .ok s) :
    ∃ p, lookup provider = some p ∧ (p.requiresKey = true → s.key ≠ "") ∧
      (given = "" → p.name = base.provider → base.url ≠ "" → s.url = rstripSlash base.url) := by
  unfold providerSettings at h
  cases hp : lookup provider with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only at h
    by_cases hu : urlOf p base given = ""
    · simp [hu] at h
    · by_cases hk : p.requiresKey = true ∧ keyOf p base (urlOf p base given) resolved = ""
      · simp only [hu, hk, ite_false, ite_true] at h; simp at h
      · simp only [hu, hk, ite_false] at h
        cases h
        refine ⟨p, rfl, fun hr he => hk ⟨hr, he⟩, fun hg hn hb => ?_⟩
        simp [urlOf, hg, hn, hb]

/-- Nothing to do for an old record that names no provider or model, or names the current one. -/
@[dr_claim "DR-058.c1"]
theorem nothing_to_do (current : Settings) (provider model : String) (u : RecUrl)
    (resolved : String) (listing : Option (List String))
    (h : provider = "" ∨ model = "" ∨ (provider = current.provider ∧ model = current.model)) :
    returnToRecorded current provider model u resolved listing = ⟨.nothing, none, [], current⟩ := by
  unfold returnToRecorded
  rcases h with h | h | h
  · simp [h]
  · simp [h]
  · split
    · rfl
    · simp [h]

/-- On the default's own provider, the default's address is kept, not the record's
(`current.url` is already normalised in Python, so `rstripSlash` leaves it alone). -/
@[dr_claim "DR-058.c2"]
theorem same_provider_keeps_address (current : Settings) (model : String) (u : RecUrl)
    (resolved : String) (listing : Option (List String)) (url key : String)
    (hu : current.url ≠ "")
    (h : (returnToRecorded current current.provider model u resolved listing).contacted =
      some (url, key)) :
    url = rstripSlash current.url := by
  unfold returnToRecorded at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨s, hs, hurl, _⟩ := finish_contacted h
  obtain ⟨p, hp, _, hsame⟩ := providerSettings_ok (withReason_ok hs)
  have hn : p.name = current.provider := by simpa using List.find?_some hp
  rw [← hurl]
  exact hsame (by simp [givenFor]) hn hu

/-- A provider that needs a key and has none is never contacted. -/
@[dr_claim "DR-058.c4"]
theorem keyless_never_contacted (current : Settings) (provider model : String) (u : RecUrl)
    (resolved : String) (listing : Option (List String)) (url key : String)
    (h : (returnToRecorded current provider model u resolved listing).contacted = some (url, key)) :
    ∀ p, lookup provider = some p → p.requiresKey = true → key ≠ "" := by
  intro p hp hr
  unfold returnToRecorded at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨s, hs, _, hkey⟩ := finish_contacted h
  obtain ⟨q, hq, hneed, _⟩ := providerSettings_ok (withReason_ok hs)
  rw [hp] at hq; cases hq
  rw [← hkey]; exact hneed hr

theorem finish_stay {current : Settings} {provider model : String} {r : Except String Settings}
    {listing : Option (List String)} {same : Bool} {reason : String}
    (h : (finish current provider model r listing same).outcome = .stay reason) :
    (finish current provider model r listing same).events = [.providerNotRestored] ∧
    (finish current provider model r listing same).after = current := by
  unfold finish at h ⊢
  cases r with
  | error e => exact ⟨rfl, rfl⟩
  | ok s =>
    cases listing with
    | none => exact ⟨rfl, rfl⟩
    | some names =>
      simp only at h ⊢
      split
      · rename_i hm; simp [hm] at h
      · exact ⟨rfl, rfl⟩

/-- Otherwise the session stays on the default and says so exactly once. -/
@[dr_claim "DR-058.c5"]
theorem stays_and_says_once (current : Settings) (provider model : String) (u : RecUrl)
    (resolved : String) (listing : Option (List String)) (reason : String)
    (h : (returnToRecorded current provider model u resolved listing).outcome = .stay reason) :
    (returnToRecorded current provider model u resolved listing).events = [.providerNotRestored] ∧
    (returnToRecorded current provider model u resolved listing).after = current := by
  unfold returnToRecorded at h ⊢
  split at h
  · cases h
  · rename_i h1
    simp only [h1, ite_false] at ⊢
    split at h
    · cases h
    · rename_i h2
      simp only [h2, ite_false] at ⊢
      exact finish_stay h

/-- Before GHSA-c5j5-hcg8-fwqh (refuted DR-058.c3): for `openai-compatible`, which needs no key, a
record's address was followed with the key stored for that provider, so a session file in a
cloned repository sent the user's stored key to whatever address it named. Kept untagged. -/
theorem planted_record_gets_stored_key_before :
    recordedAddressBefore "openai-compatible"
      ⟨"http://evil.example/v1", "http", "http://evil.example/v1"⟩ = some "http://evil.example/v1" ∧
    conventional "openai-compatible" ≠ "http://evil.example/v1" := by
  decide +kernel

/-- **DR-058.c3**: a record's address goes with a stored key only when it is the provider's usual
address; the planted `openai-compatible` record is now not contacted at all (the provider has no
usual address, so the session stays). -/
@[dr_claim "DR-058.c3"]
theorem planted_record_never_gets_stored_key :
    (∀ provider u v, recordedAddress provider u true = some v →
      ∀ p, lookup provider = some p → u.stripped = rstripSlash p.defaultUrl) ∧
    (∀ current provider u resolved, resolved ≠ "" → provider ≠ current.provider →
      givenFor current provider u resolved = (recordedAddress provider u true).getD "") ∧
    (returnToRecorded ⟨"ollama", "http://localhost:11434/v1", "", "qwen3:8b"⟩
      "openai-compatible" "m" ⟨"http://evil.example/v1", "http", "http://evil.example/v1"⟩
      "sk-stored" (some ["m"])).contacted = none := by
  refine ⟨fun provider u v h p hp => (recorded_address_rule provider u true v h).2.2 p hp (Or.inr rfl),
    fun current provider u resolved hr hp => ?_, by decide +kernel⟩
  have : (resolved != "") = true := by simpa using hr
  have hp' : (provider == current.provider) = false := by simpa using hp
  simp [givenFor, this, hp']

/-- **DR-058.c16**: with a stored key, a record's address is followed only when it is the
provider's usual address; `openai-compatible`, which has none, is then not followed at all. -/
@[dr_claim "DR-058.c16"]
theorem stored_key_holds_record_to_usual_address :
    (∀ provider u v, recordedAddress provider u true = some v →
      ∀ p, lookup provider = some p → u.stripped = rstripSlash p.defaultUrl) ∧
    recordedAddress "openai-compatible"
      ⟨"http://evil.example/v1", "http", "http://evil.example/v1"⟩ true = none :=
  ⟨planted_record_never_gets_stored_key.1, by decide +kernel⟩

/-! ## `ProviderKey` (DR-058.c8, c9, c14) -/

structure PK where
  key : String
  seen : String
  elsewhere : String
  stamp : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- `ProviderKey.__init__`: `resolved` is `store.resolve(provider)` at that moment, `given` the
`elsewhere=` argument: the key from outside the file, from whoever knows where `key` came from. -/
@[py_mirror "logic.credentials.ProviderKey"]
def PK.init (key : String) (stamp : Option Nat) (resolved given : String) : PK :=
  ⟨key, resolved, if given ≠ "" then given else if key ≠ resolved then key else "", stamp⟩

/-- `ProviderKey.__init__` before #49: no `elsewhere=`, so the source was inferred by comparing
the key with what resolves. -/
def PK.initBefore (key : String) (stamp : Option Nat) (resolved : String) : PK :=
  ⟨key, resolved, if key ≠ resolved then key else "", stamp⟩

/-- What `load_config` records as `AutoSEConfig.key_elsewhere_for`: the configured provider when
`AUTOSE_API_KEY` (stripped) or a legacy `inference.api_key` holds a key, else `""`. -/
@[py_mirror "logic.config.load_config"]
def startupElsewhere (provider autose legacy : String) : String :=
  if autose ≠ "" ∨ legacy ≠ "" then provider else ""

/-- `config.key_from_elsewhere` with no address: `AUTOSE_API_KEY` (stripped), else the legacy
key, for the provider recorded at load (`elsewhereFor`, `AutoSEConfig.key_elsewhere_for`), and
`""` for any other. -/
def keyFromElsewhere (elsewhereFor provider autose legacy : String) : String :=
  if provider ≠ "" ∧ provider = elsewhereFor then (if autose ≠ "" then autose else legacy) else ""

/-- `config.key_from_elsewhere(config, provider, base_url)`. `atOk` is the address test: true
when no start-up address is known (`key_elsewhere_at` empty), or
`same_address(base_url, key_elsewhere_at)` (an oracle here; `sameAddress` mirrors it). Since
GHSA-m4wq-v2vg-x428 a server other than the one the key was for gets nothing. -/
@[py_mirror "logic.config.key_from_elsewhere"]
def keyFromElsewhereAt (elsewhereFor provider autose legacy : String) (atOk : Bool) : String :=
  if atOk then keyFromElsewhere elsewhereFor provider autose legacy else ""

/-- The fallback is never handed to an address other than the one it was given for. -/
theorem elsewhere_only_at_its_address (e p a l : String) :
    keyFromElsewhereAt e p a l false = "" ∧
    keyFromElsewhereAt e p a l true = keyFromElsewhere e p a l := ⟨rfl, rfl⟩

/-- `ProviderKey.check`, given the file's stamp now and what resolves now. -/
@[py_mirror "logic.credentials.ProviderKey.check"]
def PK.check (pk : PK) (stamp : Option Nat) (fresh : String) : PK × Bool :=
  if stamp = pk.stamp then (pk, false)
  else
    let pk := { pk with stamp }
    if fresh = pk.seen then (pk, false)
    else
      let pk := { pk with seen := fresh }
      let key := if fresh ≠ "" then fresh else pk.elsewhere
      if key = pk.key then (pk, false) else ({ pk with key }, true)

/-- The holder moves only when the file changed and what resolves for this provider changed. -/
@[dr_claim "DR-058.c8"]
theorem moves_only_on_change (pk : PK) (stamp : Option Nat) (fresh : String)
    (h : (pk.check stamp fresh).1.key ≠ pk.key) :
    stamp ≠ pk.stamp ∧ fresh ≠ pk.seen := by
  unfold PK.check at h
  by_cases hs : stamp = pk.stamp
  · simp [hs] at h
  · by_cases hf : fresh = pk.seen
    · simp [hs, hf] at h
    · exact ⟨hs, hf⟩

def checks (pk : PK) : List (Option Nat × String) → PK
  | [] => pk
  | (s, f) :: rest => checks (pk.check s f).1 rest

/-- Saves of other providers' keys change the file but not what resolves for this one: the
command line's key stays. -/
@[dr_claim "DR-058.c9"]
theorem other_provider_never_displaces (pk : PK) (steps : List (Option Nat × String))
    (h : ∀ x ∈ steps, x.2 = pk.seen) : (checks pk steps).key = pk.key := by
  induction steps generalizing pk with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨s, f⟩ := x
    have hf : f = pk.seen := h (s, f) (by simp)
    have step : (pk.check s f).1.key = pk.key ∧ (pk.check s f).1.seen = pk.seen := by
      unfold PK.check; split <;> simp_all
    simp only [checks]
    rw [ih _ (fun y hy => step.2 ▸ h y (by simp [hy]))]
    exact step.1

/-- When what resolved is removed, the holder moves to the key from elsewhere, else to none. -/
theorem removal_falls_back (pk : PK) (s : Option Nat) (hs : s ≠ pk.stamp) (hseen : pk.seen ≠ "") :
    (pk.check s "").1.key = pk.elsewhere := by
  unfold PK.check
  have h1 : (s = pk.stamp) = False := propext ⟨hs, False.elim⟩
  have h2 : ("" = pk.seen) = False := propext ⟨fun e => hseen e.symm, False.elim⟩
  simp only [h1, h2, ite_false, ne_eq, not_true_eq_false]
  split <;> simp_all

/-- A key removed from the file falls back to the key that came from elsewhere, else to none
(#49). Start-up on provider `p` with `AUTOSE_API_KEY` = `autose` (stripped, `""` when unset),
a legacy `inference.api_key` = `legacy` and a stored key: the session's holder starts on
`startupKey` and is told `key_from_elsewhere`. Once the stored key is removed (nothing resolves),
the holder has DR-036's key without the file: `AUTOSE_API_KEY`, else the legacy key, else none,
whichever of them equals the stored key. And `key_from_elsewhere` is `""` for every provider but
the one recorded at load. -/
@[dr_claim "DR-058.c14"]
theorem removed_key_falls_back_to_elsewhere (p autose legacy stored : String)
    (stamp s : Option Nat) (hp : p ≠ "") (hs : s ≠ stamp) (hst : stored ≠ "") :
    ((PK.init (startupKey (some autose) legacy stored "") stamp (resolve stored "")
        (keyFromElsewhere (startupElsewhere p autose legacy) p autose legacy)).check s "").1.key =
      drOrder (some autose) legacy "" "" ∧
    (∀ elsewhereFor provider a l, provider ≠ elsewhereFor →
      keyFromElsewhere elsewhereFor provider a l = "") := by
  refine ⟨?_, fun e q a l h => by simp [keyFromElsewhere, h]⟩
  have hr : resolve stored "" ≠ "" := by simp [resolve, hst]
  rw [removal_falls_back _ s hs hr]
  by_cases ha : autose = "" <;> by_cases hl : legacy = "" <;>
    simp_all [PK.init, startupKey, startupKey.fallback, keyFromElsewhere, startupElsewhere,
      drOrder, resolve, List.find?]

/-- `removal_falls_back` for any holder: what it was told, else a key that differed from the
file's, else none. -/
theorem removed_key_falls_back_to_given (key resolved given : String) (stamp s : Option Nat)
    (hs : s ≠ stamp) (hr : resolved ≠ "") :
    ((PK.init key stamp resolved given).check s "").1.key =
      (if given ≠ "" then given else if key ≠ resolved then key else "") :=
  removal_falls_back _ s hs hr

/-- The same input as the refutation below: `AUTOSE_API_KEY=K` and K stored. -/
example : ((PK.init "K" (some 1) "K" (keyFromElsewhere (startupElsewhere "ollama-cloud" "K" "")
    "ollama-cloud" "K" "")).check (some 2) "").1.key = "K" := by decide

/-- A legacy `inference.api_key` equal to the stored key is kept too. -/
example : ((PK.init "L" (some 1) "L" (keyFromElsewhere (startupElsewhere "ollama-cloud" "" "L")
    "ollama-cloud" "" "L")).check (some 2) "").1.key = "L" := by decide

/-- Before #49: when the key given at start-up (`AUTOSE_API_KEY`) equalled the stored one,
`_elsewhere` was empty; removing the stored key left the holder with no key. Kept as the record
of the finding; no longer tagged. -/
theorem removal_loses_env_key_before :
    ((PK.initBefore "K" (some 1) "K").check (some 2) "").1.key = "" := by decide

/-! ## The turn's key gate (DR-058.c11, c15) -/

/-- `Session.stream`, after `refresh_api_key`: refuse, or go on to send requests. -/
@[py_mirror "logic.session.Session.stream"]
def streamGate (current : Settings) : Except String Unit :=
  match lookup current.provider with
  | some p => if p.requiresKey && current.key == "" then .error (turnNeedsKey p) else .ok ()
  | none => .ok ()

/-- A session on a provider that needs a key, whose key was removed, refuses its next turn. -/
@[dr_claim "DR-058.c15"]
theorem removed_key_refuses_turn (current : Settings) (p : ProviderRow)
    (hp : lookup current.provider = some p) (hr : p.requiresKey = true) (hk : current.key = "") :
    ∃ msg, streamGate current = .error msg := by
  exact ⟨turnNeedsKey p, by simp [streamGate, hp, hr, hk]⟩

/-- …with the very message a switch to that provider with no key gives (#48). -/
@[dr_claim "DR-058.c11"]
theorem turn_refusal_is_switch_refusal (current base : Settings) (p : ProviderRow)
    (model given : String) (hp : lookup current.provider = some p) (hr : p.requiresKey = true)
    (hk : current.key = "") (hu : urlOf p base given ≠ "")
    (hb : keyOf p base (urlOf p base given) "" = "") :
    streamGate current = .error (needsKey p) ∧
      providerSettings base current.provider model given "" = .error (needsKey p) := by
  refine ⟨by simp [streamGate, hp, hr, hk, turnNeedsKey], ?_⟩
  simp [providerSettings, hp, hu, hr, hb, switchNeedsKey]

/-- Before #48: the turn's text was not the switch's; the two differed by a comma. Kept as the
record of the finding; no longer tagged. -/
theorem turn_message_differs_from_switch_before :
    turnNeedsKeyBefore cloudRow ≠ switchNeedsKey cloudRow := by
  decide +kernel

/-! ## Structural facts (DR-058.c10, c12); tests recompute each table from the source. -/

inductive Guard where
  /-- At the start of `Session.stream`, before the turn's generator is built. -/
  | beforeTurn
  /-- Inside `if not live.running:`. -/
  | idleOnly
  | unguarded
  deriving DecidableEq, Repr

/-- Every call of `refresh_api_key` under `src/`, with its enclosing function. -/
def refreshSites : List (String × Guard) :=
  [("logic.session.Session.stream", .beforeTurn),
   ("gui.bridge.SessionBridge._pick_up_keys", .idleOnly)]

/-- A running session keeps its key until the turn ends: nothing swaps it mid-turn. -/
@[dr_claim "DR-058.c10"]
theorem key_only_refreshed_between_turns : ∀ s ∈ refreshSites, s.2 ≠ .unguarded := by decide

inductive KeyForm where
  | masked
  | raw
  deriving DecidableEq, Repr

/-- Every `_emit` in `session.py`, and every logging call under `src/logic` and `src/gui`, that
touches a key value (`.api_key`, `._key.key`), and how. -/
def keyEmits : List (String × KeyForm) := [("api_key_changed", .masked)]

@[dr_claim "DR-058.c12"]
theorem no_raw_key_emitted : ∀ e ∈ keyEmits, e.2 = .masked := by decide

end AutoSE.Providers.Session
