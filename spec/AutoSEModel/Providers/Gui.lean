/-
The dashboard's provider surface (DR-036, DR-058): `gui.payloads.connection_payload`,
`gui.bridge.SessionBridge.select_model`, `gui.server.DashboardHandler._providers` with the bridge
methods it calls, and which code reopens a recorded provider. Tables marked as fact tables are
recomputed from the source by `tests/model/test_differential_providers.py`.
-/
import AutoSEModel.Trace
import AutoSEModel.Providers.Credentials

namespace AutoSE.Providers.Gui
open AutoSE.Providers.Credentials

/-! ## Payloads carry a `KeyView` only (DR-036.c4) -/

inductive Origin where
  | hasKey
  | masked
  | source
  | raw
  | notKey
  deriving DecidableEq, Repr

/-- Fact table: every field of `connection_payload` and of the bridge's `_default_payload` (the
two payloads `providers()` and `/api/state` build about providers), with where its value comes
from. -/
@[py_mirror "gui.payloads.connection_payload" "gui.bridge.SessionBridge.providers"]
def payloadFields : List (String × Origin) := [
  ("provider", .notKey), ("description", .notKey), ("is_local", .notKey),
  ("requires_api_key", .notKey), ("has_key", .hasKey), ("masked_key", .masked),
  ("key_source", .source), ("saved_key", .masked), ("saved_is_shown", .notKey), ("base_url", .notKey), ("reachable", .notKey), ("usable", .notKey),
  ("error", .notKey), ("serves_requested_window", .notKey), ("models", .notKey),
  -- `_default_payload`
  ("default.provider", .notKey), ("default.base_url", .notKey), ("default.model", .notKey)]

/-- Fact table: the fields of `KeyView`, the only key-bearing value a `Connection` holds. -/
@[py_mirror "logic.credentials.KeyView"]
def keyViewFields : List String := ["has_key", "masked", "source", "saved", "saved_is_shown"]

/-- No payload field carries a key, and the masked one shows at most the last four characters. -/
@[dr_claim "DR-036.c4"]
theorem payloads_carry_no_key :
    (∀ f ∈ payloadFields, f.2 ≠ .raw) ∧ "api_key" ∉ keyViewFields ∧
    ∀ key : List Char, key ≠ [] → ∃ tail, maskKey key = bullets ++ tail ∧ tail.length ≤ 4 ∧
      tail = key.drop (key.length - tail.length) := by
  refine ⟨by decide, by decide, fun key h => ?_⟩
  by_cases hl : key.length < 12
  · refine ⟨[], (mask_shows_at_most_the_tail key h).1 hl ▸ by simp, by simp, by simp⟩
  · have := ((mask_shows_at_most_the_tail key h).2 (by omega))
    refine ⟨key.drop (key.length - 4), this.1, by rw [this.2]; exact Nat.le_refl 4, by rw [this.2]⟩

/-! ## A switch is per session, and refused while it runs (DR-036.c12) -/

structure Live where
  id : String
  running : Bool
  model : String
  deriving DecidableEq, Repr

/-- `SessionBridge.select_model`: `_target`, then `_require_idle` (409), then that session only.
`404` stands for `_target`'s refusal of an unknown id. -/
@[py_mirror "gui.bridge.SessionBridge.select_model" "gui.bridge.SessionBridge._require_idle"]
def selectModel (desk : List Live) (target name : String) : Except Nat (List Live) :=
  match desk.find? (·.id == target) with
  | none => .error 404
  | some l => if l.running then .error 409
    else .ok (desk.map fun x => if x.id == target then { x with model := name } else x)

/-- The desk is `SessionBridge._open`, a dict keyed by id, so the session found is the target. -/
@[dr_claim "DR-036.c12"]
theorem switch_is_per_session_and_idle_only (desk : List Live) (target name : String) :
    (∀ l, desk.find? (·.id == target) = some l → l.running = true →
      selectModel desk target name = .error 409) ∧
    (∀ d, selectModel desk target name = .ok d → ∀ x ∈ desk, x.id ≠ target → x ∈ d) := by
  constructor
  · intro l hf hr
    simp [selectModel, hf, hr]
  · intro d h x hx hne
    unfold selectModel at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact List.mem_map.mpr ⟨x, hx, by simp [hne]⟩

/-! ## `POST /api/providers` statuses (DR-036.c16) -/

inductive Action where
  | saveKey
  | deleteKey
  | setDefault
  | other
  deriving DecidableEq, Repr

/-- What the handler and the bridge decide on, each as already checked. `keyValid` is
`validate_api_key` accepting (the server's own non-empty string check implies it fails too);
`setupOk` is `setup_for_provider` not raising `ConfigurationError`; `ioOk` the write succeeding. -/
structure Request where
  action : Action
  providerGiven : Bool
  registered : Bool
  keyValid : Bool
  stored : Bool
  modelGiven : Bool
  urlValid : Bool
  setupOk : Bool
  ioOk : Bool
  deriving DecidableEq, Repr

/-- `DashboardHandler._providers` with `SessionBridge.save_key`/`delete_key`/`set_default`:
every `BridgeError` is 400 unless it names another status. -/
@[py_mirror "gui.server.DashboardHandler._providers" "gui.bridge.SessionBridge.save_key"
  "gui.bridge.SessionBridge.delete_key" "gui.bridge.SessionBridge.set_default"]
def providersStatus (r : Request) : Nat :=
  match r.action with
  | .other => 400
  | a =>
    if !r.providerGiven then 400
    else match a with
      | .saveKey => if !r.keyValid || !r.registered then 400 else if !r.ioOk then 500 else 200
      | .deleteKey => if !r.registered then 400 else if !r.stored then 404
        else if !r.ioOk then 500 else 200
      | _ => if !r.modelGiven || !r.urlValid || !r.registered || !r.setupOk then 400
        else if !r.ioOk then 500 else 200

def badInput (r : Request) : Bool :=
  r.action == .other || !r.providerGiven || !r.registered ||
  (r.action == .saveKey && !r.keyValid) ||
  (r.action == .setDefault && (!r.modelGiven || !r.urlValid || !r.setupOk))

@[dr_claim "DR-036.c16"]
theorem bad_input_400_missing_key_404 (r : Request) :
    (badInput r = true → providersStatus r = 400) ∧
    (r.action = .deleteKey → r.providerGiven = true → r.registered = true → r.stored = false →
      providersStatus r = 404) := by
  obtain ⟨a, pg, rg, kv, st, mg, uv, so, io⟩ := r
  cases a <;> cases pg <;> cases rg <;> cases kv <;> cases st <;> cases mg <;> cases uv <;>
    cases so <;> cases io <;> decide

/-! ## Reopening a recorded provider (DR-058.c6, c7); fact tables recomputed from the source -/

/-- Attributes of `self` (the bridge) that `SessionBridge._return_to_record` assigns. -/
def returnToRecordAssigns : List String := []

/-- Going back changes only that session: the default (`_setup`, `_config`) is not touched. -/
@[dr_claim "DR-058.c6"]
theorem reopen_leaves_default : "_setup" ∉ returnToRecordAssigns ∧
    "_config" ∉ returnToRecordAssigns := by decide

/-- Every caller of `Session.return_to_recorded_model` under `src/`. -/
def recordedModelCallers : List String := ["gui.bridge.SessionBridge._return_to_record"]

/-- Attributes of `self` that `Session.restore` (the terminal's `--resume`) assigns. -/
def restoreAssigns : List String :=
  ["_id", "_created_at", "_name", "_queued", "_on_disk", "_allowances", "_dropped_allowances",
   "_turns", "_usage", "_tier"]

/-- The terminal's `--resume` never goes back to the recorded provider: only the dashboard calls
`return_to_recorded_model`, and `restore` leaves the settings, model and key alone. -/
@[dr_claim "DR-058.c7"]
theorem terminal_resume_keeps_configured_model :
    (∀ c ∈ recordedModelCallers, ¬ c.startsWith "tui.") ∧
    (∀ a ∈ ["_inference", "_model", "_key", "_classifier", "_model_info"], a ∉ restoreAssigns) := by
  decide +kernel

end AutoSE.Providers.Gui
