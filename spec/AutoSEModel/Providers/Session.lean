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

/-- The refusal a switch or a new default gives (`provider_settings`). -/
def switchNeedsKey (p : ProviderRow) : String :=
  p.name ++ " needs an API key. Add one in the dashboard's settings" ++
    (if p.keyEnv ≠ "" then " or set " ++ p.keyEnv else "") ++ "."

/-- The refusal a start-up or a turn gives (`_missing_key_warning`). -/
@[py_mirror "logic.session._missing_key_warning"]
def turnNeedsKey (p : ProviderRow) : String :=
  p.name ++ " needs an API key. Add one in the dashboard's settings" ++
    (if p.keyEnv ≠ "" then ", or set " ++ p.keyEnv else "") ++ "."

/-- `rstrip("/")`, as `InferenceSettings.__post_init__` applies to every address. -/
def rstripSlash (s : String) : String := String.ofList ((s.toList.reverse.dropWhile (· == '/')).reverse)

/-- The address: the given one, else the session's own on the same provider, else the usual. -/
def urlOf (p : ProviderRow) (base : Settings) (given : String) : String :=
  if given ≠ "" then given
  else if p.name = base.provider ∧ base.url ≠ "" then base.url else p.defaultUrl

/-- The key: stored or environment, else the session's own on the same provider. -/
def keyOf (p : ProviderRow) (base : Settings) (resolved : String) : String :=
  if resolved ≠ "" then resolved else if p.name = base.provider then base.key else ""

/-- `provider_settings(base, provider, model, base_url=given, credentials=…)`. `resolved` is
`CredentialStore.resolve(provider)`. -/
@[py_mirror "logic.connections.provider_settings"]
def providerSettings (base : Settings) (provider model : String) (given : String)
    (resolved : String) : Except String Settings :=
  match lookup provider with
  | none => .error ("unknown inference provider '" ++ provider ++ "'")
  | some p =>
    if urlOf p base given = "" then
      .error (p.name ++ " has no conventional address; give a base_url to use it")
    else if p.requiresKey = true ∧ keyOf p base resolved = "" then .error (switchNeedsKey p)
    else .ok ⟨p.name, rstripSlash (urlOf p base given), keyOf p base resolved, model⟩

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
      some "ollama-cloud needs an API key. Add one in the dashboard's settings, or set OLLAMA_API_KEY." ∧
    (∀ p ∈ providers, p.requiresKey = true ↔ p.name = "ollama-cloud") := by
  have hl : lookup "ollama-cloud" = some cloudRow := by decide +kernel
  refine ⟨?_, by simp [startupGate, hl, turnNeedsKey, cloudRow], requires_key_only_cloud⟩
  have hurl : urlOf cloudRow base given ≠ "" := by
    unfold urlOf; split
    · assumption
    · split
      · simp_all
      · simp [cloudRow]
  have hkey : keyOf cloudRow base "" = "" := by
    unfold keyOf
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


/-- `_recorded_address`: `some` the record's address when it may be followed. -/
@[py_mirror "logic.session._recorded_address"]
def recordedAddress (provider : String) (u : RecUrl) : Option String :=
  if u.text = "" || !(u.scheme == "http" || u.scheme == "https") then none
  else match lookup provider with
    | none => none
    | some p => if p.requiresKey && u.stripped != rstripSlash p.defaultUrl then none else some u.text

/-- Followed only when http(s), and for a provider that needs a key only at its usual address. -/
@[dr_claim "DR-058.c13"]
theorem recorded_address_rule (provider : String) (u : RecUrl) (v : String)
    (h : recordedAddress provider u = some v) :
    v = u.text ∧ (u.scheme = "http" ∨ u.scheme = "https") ∧
    ∀ p, lookup provider = some p → p.requiresKey = true → u.stripped = rstripSlash p.defaultUrl := by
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
        exact hk hr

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
def givenFor (current : Settings) (provider : String) (u : RecUrl) : String :=
  if provider == current.provider then "" else (recordedAddress provider u).getD ""

/-- `Session.return_to_recorded_model`. `resolved` is the record's provider's key from the
credentials store; `listing` the one listing's answer (`none`: it raised). The same-provider
branch goes through `select_model`, which keeps the current address and key. -/
@[py_mirror "logic.session.Session.return_to_recorded_model" "logic.session.Session._stay"]
def returnToRecorded (current : Settings) (provider model : String) (u : RecUrl)
    (resolved : String) (listing : Option (List String)) : Reopen :=
  if provider = "" ∨ model = "" then ⟨.nothing, none, [], current⟩
  else if provider = current.provider ∧ model = current.model then ⟨.nothing, none, [], current⟩
  else finish current provider model (withReason provider resolved
    (providerSettings current provider model (givenFor current provider u) resolved)) listing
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
    · by_cases hk : p.requiresKey = true ∧ keyOf p base resolved = ""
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

/-- For a provider that needs no key, `openai-compatible`, a record's address is followed with
the key stored for that provider: a session file in a cloned repository sends the user's stored
key to whatever address it names. -/
@[dr_refutes "DR-058.c3" "GHSA-c5j5-hcg8-fwqh"]
theorem planted_record_gets_stored_key :
    (returnToRecorded ⟨"ollama", "http://localhost:11434/v1", "", "qwen3:8b"⟩
      "openai-compatible" "m" ⟨"http://evil.example/v1", "http", "http://evil.example/v1"⟩
      "sk-stored" (some ["m"])).contacted = some ("http://evil.example/v1", "sk-stored") ∧
    conventional "openai-compatible" ≠ "http://evil.example/v1" := by
  decide +kernel

/-! ## `ProviderKey` (DR-058.c8, c9, c14) -/

structure PK where
  key : String
  seen : String
  elsewhere : String
  stamp : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- `ProviderKey.__init__`: `resolved` is `store.resolve(provider)` at that moment. -/
@[py_mirror "logic.credentials.ProviderKey"]
def PK.init (key : String) (stamp : Option Nat) (resolved : String) : PK :=
  ⟨key, resolved, if key ≠ resolved then key else "", stamp⟩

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

/-- When the key given at start-up (`AUTOSE_API_KEY`) equals the stored one, `_elsewhere` is
empty; removing the stored key then leaves the holder with no key, not the one from elsewhere. -/
@[dr_refutes "DR-058.c14" 49]
theorem removal_loses_env_key :
    ((PK.init "K" (some 1) "K").check (some 2) "").1.key = "" := by decide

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

/-- …but not with the message a switch gives: the two differ by a comma. -/
@[dr_refutes "DR-058.c11" 48]
theorem turn_message_differs_from_switch :
    streamGate ⟨"ollama-cloud", "https://ollama.com", "", "m"⟩ = .error (turnNeedsKey cloudRow) ∧
      turnNeedsKey cloudRow ≠ switchNeedsKey cloudRow := by
  refine ⟨rfl, by decide +kernel⟩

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
