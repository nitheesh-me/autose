/-
JSON entry points for `autose-model` (`spec/Main.lean`) over the credentials, session,
connections and dashboard mirrors, used by `tests/model/test_differential_providers.py`.
-/
import Lean
import AutoSEModel.Providers.Credentials
import AutoSEModel.Providers.Session
import AutoSEModel.Providers.Gui
import AutoSEModel.Providers.Connections

namespace AutoSE.Providers.SessionJson
open Lean AutoSE

def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def getStrs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList


def providersSettingsJson (s : AutoSE.Providers.Session.Settings) : Json :=
  Json.mkObj [("provider", toJson s.provider), ("url", toJson s.url), ("key", toJson s.key),
    ("model", toJson s.model)]

def providersSettingsOf (j : Json) : Except String AutoSE.Providers.Session.Settings := do
  return ⟨← getStr j "provider", ← getStr j "url", ← getStr j "key", ← getStr j "model"⟩

def providersOptNat (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => do pure (some (← fromJson? v))

def providersOptStr (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => do pure (some (← fromJson? v))

def providersOrigin : AutoSE.Providers.Gui.Origin → String
  | .hasKey => "has_key" | .masked => "masked" | .source => "source" | .raw => "raw"
  | .notKey => "not_key"

def providersGuard : AutoSE.Providers.Session.Guard → String
  | .beforeTurn => "before_turn" | .idleOnly => "idle_only" | .unguarded => "unguarded"

def providersKeyForm : AutoSE.Providers.Session.KeyForm → String
  | .masked => "masked" | .raw => "raw"

def providersAction : String → AutoSE.Providers.Gui.Action
  | "save_key" => .saveKey | "delete_key" => .deleteKey | "set_default" => .setDefault
  | _ => .other

/-- A `keyless` mapping: absent or `null` is `None`, else a list of `[address, key]` pairs. -/
def keylessOf (j : Json) : Except String (Option (List (String × String))) := do
  match j.getObjVal? "keyless" with
  | .error _ | .ok Json.null => return none
  | .ok v => return some (← (← v.getArr?).toList.mapM fun kv => do
      return ((← kv.getArrVal? 0 >>= (·.getStr?)), (← kv.getArrVal? 1 >>= (·.getStr?))))

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with


  | "providers_validate_api_key" =>
    return match AutoSE.Providers.Credentials.validateApiKey
        ((← j.getObjValAs? (Array Nat) "codes").toList) with
      | some v => toJson v
      | none => Json.null
  | "providers_mask_key" =>
    return toJson (String.ofList (AutoSE.Providers.Credentials.maskKey (← getStr j "key").toList))
  | "providers_table" =>
    return toJson (AutoSE.Providers.Credentials.providers.map fun p =>
      Json.mkObj [("name", toJson p.name), ("is_local", toJson p.isLocal),
        ("requires_api_key", toJson p.requiresKey),
        ("serves_requested_window", toJson p.servesWindow), ("api_key_env", toJson p.keyEnv),
        ("default_base_url", toJson p.defaultUrl)])
  | "providers_startup_key" =>
    return toJson (AutoSE.Providers.Credentials.startupKey (← providersOptStr j "autose")
      (← getStr j "file") (← getStr j "stored") (← getStr j "env"))
  | "providers_startup_address" =>
    let (p, u) := AutoSE.Providers.Credentials.startupAddress (← getStr j "file_provider")
      (← getStr j "file_url") (← getStr j "env_provider") (← getStr j "env_url")
    return toJson [p, u]
  | "providers_cloud_window" =>
    let shown ← match j.getObjVal? "shown" with
      | .ok Json.null | .error _ => pure none
      | .ok v => do pure (some (← providersOptNat (Json.mkObj [("x", ← v.getArrVal? 0)]) "x"))
    let (c, m, mx) := AutoSE.Providers.Credentials.cloudWindow shown (← providersOptNat j "details")
    return Json.mkObj [("context_length", toJson c), ("measured", toJson m), ("max", toJson mx)]
  | "providers_published_context" =>
    let entries ← j.getObjValAs? (Array Json) "entries"
    let es ← entries.toList.mapM fun e => do
      return ((← (← e.getArrVal? 0).getBool?), ← providersOptNat (Json.mkObj [("x", ← e.getArrVal? 1)]) "x")
    return toJson (AutoSE.Providers.Credentials.publishedContext es)
  | "providers_user_config_file" =>
    return toJson (AutoSE.Providers.Credentials.userConfigFile (← j.getObjValAs? Bool "windows")
      (← getStrs j "appdata") (← getStrs j "xdg") (← getStrs j "home"))
  | "providers_settings" =>
    let base ← providersSettingsOf (← j.getObjVal? "base")
    return match AutoSE.Providers.Session.providerSettings base (← getStr j "provider")
        (← getStr j "model") (← getStr j "given") (← getStr j "resolved") (← keylessOf j) with
      | .ok s => Json.mkObj [("ok", providersSettingsJson s)]
      | .error e => Json.mkObj [("error", toJson e)]
  | "providers_explicit_window" =>
    return toJson (AutoSE.Providers.Session.explicitWindow (← providersOptNat j "chosen")
      (← j.getObjValAs? Bool "serves") (← providersOptNat j "configured") (← getStr j "target")
      (← getStr j "configured_provider"))
  | "providers_recorded_address" =>
    return toJson (AutoSE.Providers.Session.recordedAddress (← getStr j "provider")
      ⟨← getStr j "text", ← getStr j "scheme", ← getStr j "stripped"⟩
      ((j.getObjValAs? Bool "keyed").toOption.getD false))
  | "providers_return_to_recorded" =>
    let cur ← providersSettingsOf (← j.getObjVal? "current")
    let listing ← match j.getObjVal? "listing" with
      | .ok Json.null | .error _ => pure none
      | .ok v => do pure (some ((← fromJson? v : Array String).toList))
    let r := AutoSE.Providers.Session.returnToRecorded cur (← getStr j "provider")
      (← getStr j "model") ⟨← getStr j "text", ← getStr j "scheme", ← getStr j "stripped"⟩
      (← getStr j "resolved") listing
    let outcome := match r.outcome with
      | .nothing => Json.null
      | .stay reason => Json.mkObj [("stay", toJson reason)]
      | .restored s => Json.mkObj [("restored", providersSettingsJson s)]
    let contacted := match r.contacted with
      | some (u, k) => toJson [u, k]
      | none => Json.null
    let events := r.events.map fun
      | .modelSelected => "model_selected" | .providerNotRestored => "provider_not_restored"
    return Json.mkObj [("outcome", outcome), ("contacted", contacted), ("events", toJson events),
      ("after", providersSettingsJson r.after)]
  | "providers_key_check" =>
    let steps ← j.getObjValAs? (Array Json) "steps"
    let pk0 := AutoSE.Providers.Session.PK.init (← getStr j "key") (← providersOptNat j "stamp")
      (← getStr j "resolved") (← getStr j "elsewhere")
    let mut pk := pk0
    let mut out : Array Json := #[]
    for st in steps do
      let stamp ← providersOptNat st "stamp"
      let (pk', changed) := pk.check stamp (← getStr st "fresh")
      pk := pk'
      out := out.push (Json.mkObj [("changed", toJson changed), ("key", toJson pk'.key)])
    return toJson out
  | "providers_connection" =>
    let probe ← match (← getStr j "probe") with
      | "raised" => pure (AutoSE.Providers.Connections.Probe.raised (← getStr j "message"))
      | _ => pure (AutoSE.Providers.Connections.Probe.answered (← j.getObjValAs? Bool "reachable")
          (← getStrs j "models") (← getStr j "error"))
    let (row, contacted) := AutoSE.Providers.Connections.connection (← getStr j "url")
      (← j.getObjValAs? Bool "requires") (← getStr j "key") probe
    return Json.mkObj [("reachable", toJson row.reachable), ("models", toJson row.models),
      ("error", toJson row.error), ("contacted", toJson contacted), ("usable", toJson row.usable)]
  | "providers_allowed_key" =>
    return toJson (AutoSE.Providers.Credentials.allowedKeyAt (← keylessOf j) (← getStr j "url"))
  | "providers_key_from_elsewhere" =>
    let atOk := match j.getObjValAs? Bool "at_ok" with | .ok b => b | .error _ => true
    return toJson (AutoSE.Providers.Session.keyFromElsewhereAt (← getStr j "elsewhere_for")
      (← getStr j "provider") (← getStr j "autose") (← getStr j "legacy") atOk)
  | "providers_startup_elsewhere" =>
    return toJson (AutoSE.Providers.Session.startupElsewhere (← getStr j "provider")
      (← getStr j "autose") (← getStr j "legacy"))
  | "providers_turn_gate" =>
    return match AutoSE.Providers.Session.streamGate (← providersSettingsOf (← j.getObjVal? "settings")) with
      | .ok () => Json.null
      | .error e => toJson e
  | "providers_status" =>
    let b (k : String) : Except String Bool := j.getObjValAs? Bool k
    return toJson (AutoSE.Providers.Gui.providersStatus
      ⟨providersAction (← getStr j "action"), ← b "provider_given", ← b "registered",
       ← b "key_valid", ← b "stored", ← b "model_given", ← b "url_valid", ← b "setup_ok",
       ← b "io_ok"⟩)
  | "providers_tables" =>
    return Json.mkObj [
      ("refresh_sites", toJson (AutoSE.Providers.Session.refreshSites.map fun (n, g) =>
        [n, providersGuard g])),
      ("key_emits", toJson (AutoSE.Providers.Session.keyEmits.map fun (n, f) =>
        [n, providersKeyForm f])),
      ("payload_fields", toJson (AutoSE.Providers.Gui.payloadFields.map fun (n, o) =>
        [n, providersOrigin o])),
      ("key_view_fields", toJson AutoSE.Providers.Gui.keyViewFields),
      ("return_to_record_assigns", toJson AutoSE.Providers.Gui.returnToRecordAssigns),
      ("recorded_model_callers", toJson AutoSE.Providers.Gui.recordedModelCallers),
      ("restore_assigns", toJson AutoSE.Providers.Gui.restoreAssigns)]
  | other => throw s!"unknown fn {other}"

end AutoSE.Providers.SessionJson
