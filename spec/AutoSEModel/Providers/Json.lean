/-
JSON entry points for `autose-model` (`spec/Main.lean`), used by
`tests/model/test_differential_providers.py`: each `providers_*` function decodes its
arguments, runs a mirror from `Providers.Network` or `Providers.Config`, and encodes the result.
-/
import Lean
import AutoSEModel.Providers.Network
import AutoSEModel.Providers.Config
import AutoSEModel.Providers.StreamSetting

namespace AutoSE.Providers.Json
open Lean
open Network Config

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def strs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList
def bool (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k
def optStr (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => v.getStr? |>.map some

def excType : String → Except String ExcType
  | "refused" => pure .refused | "reset" => pure .reset | "aborted" => pure .aborted
  | "broken_pipe" => pure .brokenPipe | "ssl_eof" => pure .sslEOF | "ssl_cert" => pure .sslCert
  | "ssl_other" => pure .sslOther | "gaierror" => pure .gaierror | "timeout" => pure .timeout
  | "plain" => pure .plain | s => throw s!"unknown exception type {s}"

def errno : String → Except String Errno
  | "EADDRNOTAVAIL" => pure .eaddrnotavail | "ENETDOWN" => pure .enetdown
  | "ENETRESET" => pure .enetreset | "EHOSTDOWN" => pure .ehostdown | "EIO" => pure .eio
  | "ENETUNREACH" => pure .enetunreach | "EHOSTUNREACH" => pure .ehostunreach
  | "" => pure .other | s => throw s!"unknown errno {s}"

def osErr (j : Json) : Except String OsErr := do
  return { ty := ← excType (← str j "ty"), errno := ← errno (← str j "errno"),
           msg := ← str j "msg", sslReason := ← optStr j "ssl_reason" }

def failure (j : Json) : Except String Failure := do
  match ← str j "kind" with
  | "http" => return .http (← j.getObjValAs? Nat "code") (← strs j "hints")
  | "os" => return .os (← osErr (← j.getObjVal? "e")) (← bool j "wrapped")
  | "protocol" => return .protocol (← bool j "dropped") (← str j "msg")
  | "bad_json" => return .badJson
  | k => throw s!"unknown failure {k}"

def attempt (j : Json) : Except String Attempt := do
  match ← str j "phase" with
  | "ok" => return .ok
  | "open" => return .failOpen (← failure (← j.getObjVal? "failure"))
  | "read" => return .failRead (← failure (← j.getObjVal? "failure"))
  | p => throw s!"unknown phase {p}"

/-- The oracle: attempt `i` from the list, then answers (`ok`) once it runs out. -/
def oracle (j : Json) (k : String) : Except String (Nat → Attempt) := do
  let xs ← (← j.getObjValAs? (Array Json) k).toList.mapM attempt
  return fun i => xs.getD i .ok

def errJson : Option Err → Json
  | none => Json.null
  | some .overflow => "overflow" | some .perMinute => "per_minute" | some .inference => "inference"
  | some .unreachable => "unreachable" | some .crash => "crash"

def infJson (s : Inf) : Json :=
  Json.mkObj [("provider", toJson s.provider), ("base_url", toJson s.baseUrl),
    ("model", toJson s.model), ("api_key", toJson s.apiKey)]

def inf (j : Json) : Except String Inf := do
  return ⟨← str j "provider", ← str j "base_url", ← str j "model", ← str j "api_key"⟩

def pyVal (j : Json) : Except String PyVal := do
  match ← str j "t" with
  | "none" => return .none_
  | "bool" => return .bool (← bool j "v")
  | "int" => return .int (← j.getObjValAs? Int "v")
  | "float" => return .float (← j.getObjValAs? Int "tenths")
  | "str" => return .str (← str j "v")
  | "list" => return .list
  | "dict" => return .dict
  | t => throw s!"unknown value type {t}"

def pyValJson : PyVal → Json
  | .none_ => Json.mkObj [("t", "none")]
  | .bool b => Json.mkObj [("t", "bool"), ("v", toJson b)]
  | .int i => Json.mkObj [("t", "int"), ("v", toJson i)]
  | .float t => Json.mkObj [("t", "float"), ("tenths", toJson t)]
  | .str s => Json.mkObj [("t", "str"), ("v", toJson s)]
  | .list => Json.mkObj [("t", "list")]
  | .dict => Json.mkObj [("t", "dict")]

def fieldTy : String → Except String FieldTy
  | "int" => pure .int | "float" => pure .float | "str" => pure .str
  | s => throw s!"unknown field type {s}"

def fieldTyName : FieldTy → String
  | .int => "int" | .float => "float" | .str => "str"

partial def yOf (j : Json) : Except String Y :=
  match j with
  | .str s => pure (.leaf s)
  | .obj kvs => do
    let entries ← kvs.toArray.toList.mapM fun ⟨k, v⟩ => do return (k, ← yOf v)
    return .map entries
  | _ => throw "a YAML value is a string or a mapping here"

partial def yJson : Y → Json
  | .leaf s => toJson s
  | .map kvs => Json.mkObj (kvs.map fun (k, v) => (k, yJson v))

def yMap (j : Json) : Except String (List (String × Y)) := do
  match ← yOf j with
  | .map kvs => return kvs
  | .leaf _ => throw "expected a mapping"

def bounds (j : Json) : Except String Bounds := do
  return ⟨← j.getObjValAs? Int "max_tool_rounds", ← j.getObjValAs? Int "max_validation_iterations",
    ← j.getObjValAs? Int "time_budget_seconds", ← j.getObjValAs? Int "max_format_retries"⟩

def boundsJson (b : Bounds) : Json :=
  Json.mkObj [("max_tool_rounds", toJson b.rounds), ("max_validation_iterations", toJson b.iterations),
    ("time_budget_seconds", toJson b.budget), ("max_format_retries", toJson b.retries)]

def probeOutcome (j : Json) : Except String ProbeOutcome := do
  match ← str j "kind" with
  | "models" => return .models (← j.getObjValAs? Nat "n")
  | "autose_error" => return .autoseError
  | "other_error" => return .otherError
  | k => throw s!"unknown probe outcome {k}"

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "providers_classify_os" =>
    let e ← osErr (← j.getObjVal? "e")
    let w ← bool j "wrapped"
    let r ← bool j "reached"
    return Json.mkObj [("connection", toJson (isConnectionFailure e w)),
      ("name_lookup", toJson (isNameLookup e w)), ("network_change", toJson (isNetworkChange e w)),
      ("transient", toJson (isTransient r e w))]
  | "providers_post" =>
    let run := post (← oracle j "attempts") (← bool j "reached")
    return Json.mkObj [("result", errJson run.result), ("sleeps", toJson run.sleeps),
      ("attempts", toJson run.attempts)]
  | "providers_stream" =>
    let first ← attempt (← j.getObjVal? "first")
    return errJson (stream (← bool j "reached") first (← oracle j "attempts"))
  | "providers_stream_request" =>
    return match StreamSetting.request (← str j "provider") (← bool j "setting") with
      | .streaming => "streaming"
      | .plain => "plain"
  | "providers_classifier_calls" => return toJson classifierCalls
  | "providers_headless" =>
    let e : RunEnd ← match ← str j "end" with
      | "ok" => pure (.finished true) | "incomplete" => pure (.finished false)
      | "autose_error" => pure .autoseError | "interrupted" => pure .interrupted
      | "foreign" => pure .foreign | s => throw s!"unknown end {s}"
    let r := headless e
    return Json.mkObj [("last", toJson r.lastLine), ("closed", toJson r.closed),
      ("exit", toJson r.exit)]
  | "providers_registry" =>
    return toJson (registry.map fun (n, u, k, l) =>
      Json.mkObj [("name", toJson n), ("default_base_url", toJson u), ("requires_api_key", toJson k),
        ("is_local", toJson l)])
  | "providers_load_inference" =>
    let d ← j.getObjVal? "doc"
    let doc : Section := ⟨← str d "provider", ← str d "base_url", ← str d "model", ← str d "api_key"⟩
    let e ← j.getObjVal? "env"
    let env : Env := ⟨← str e "base_url", ← str e "model", ← optStr e "api_key", ← str e "provider"⟩
    let stored ← (← j.getObjValAs? (Array (Array String)) "stored").toList.mapM fun p =>
      if p.size = 2 then pure (p[0]!, p[1]!) else throw "a stored key is a pair"
    return infJson (loadInference doc env fun p => (stored.lookup p).getD "")
  | "providers_capability" =>
    let info : Option (Option Bool) ← match j.getObjVal? "info" with
      | .ok Json.null | .error _ => pure none
      | .ok v => match v.getObjVal? "supports_tools" with
        | .ok Json.null | .error _ => pure (some none)
        | .ok b => do pure (some (some (← b.getBool?)))
    let ws := capabilityWarnings info []
    return Json.mkObj [("tool_warning", toJson (ws.contains toolWarning)),
      ("is_tool_capable", toJson (match info with | some t => isToolCapable t | none => false))]
  | "providers_setup_sites" => return toJson setupSites
  | "providers_reserved_output" =>
    let limit ← match j.getObjVal? "limit" with
      | .ok Json.null | .error _ => pure none
      | .ok v => do pure (some (← v.getInt?))
    return toJson (reservedOutputFor limit (← j.getObjValAs? Int "num") (← j.getObjValAs? Int "lo")
      (← j.getObjValAs? Int "hi"))
  | "providers_setup" =>
    let c ← inf (← j.getObjVal? "configured")
    let found ← match j.getObjVal? "found" with
      | .ok Json.null | .error _ => pure Found.nothing
      | .ok f => do pure (Found.usable (← str f "provider") (← str f "base_url") (← str f "model"))
    let listed := match j.getObjVal? "listed" with
      | .ok (Lean.Json.str m) => some m
      | _ => none
    let s := setupFromConfig c (← bool j "missing_key") (← bool j "discover") found listed
    return Json.mkObj [("inference", infJson s.inf), ("probed", toJson s.probed)]
  | "providers_discover" =>
    let probes ← (← j.getObjValAs? (Array Json) "probes").toList.mapM fun p => do
      return (← str p "provider", ← str p "base_url", ← probeOutcome (← p.getObjVal? "outcome"))
    return toJson ((discover probes (← bool j "include_unreachable")).map fun d =>
      Json.mkObj [("provider", toJson d.provider), ("reachable", toJson d.reachable),
        ("models", toJson d.models), ("error", toJson d.hasError)])
  | "providers_resolve_prompt" =>
    let ovs ← (← j.getObjValAs? (Array (Array String)) "overrides").toList.mapM fun p =>
      if p.size = 2 then pure (p[0]!, p[1]!) else throw "an override is a pair"
    return toJson (resolvePrompt (← str j "name") (← str j "default") ovs)
  | "providers_prompt_sites" => return toJson promptSites
  | "providers_merged" =>
    let fields ← (← j.getObjValAs? (Array (Array String)) "fields").toList.mapM fun p =>
      if p.size = 2 then do pure (p[0]!, ← fieldTy p[1]!) else throw "a field is a pair"
    let ov : Override ← match ← str j "override" with
      | "absent" => pure .absent
      | "not_mapping" => pure .notMapping
      | "mapping" => do
        let kvs ← (← j.getObjValAs? (Array Json) "kvs").toList.mapM fun p => do
          return (← str p "k", ← pyVal (← p.getObjVal? "v"))
        pure (.mapping kvs)
      | o => throw s!"unknown override {o}"
    return match merged fields ov with
      | .error .notMapping => Json.mkObj [("error", "not_mapping")]
      | .error .unknownKeys => Json.mkObj [("error", "unknown_keys")]
      | .error (.badType k) => Json.mkObj [("error", "bad_type"), ("key", toJson k)]
      | .ok res => Json.mkObj [("ok", Json.mkObj (res.map fun (f, v) =>
          (f, match v with | some x => pyValJson x | none => Json.null)))]
  | "providers_tuning_sections" =>
    return toJson (tuningSections.map fun (p : String × List (String × FieldTy)) =>
      (p.1, p.2.map fun (q : String × FieldTy) => (q.1, fieldTyName q.2)))
  | "providers_deep_merge" =>
    return yJson (.map (deepMerge (← yMap (← j.getObjVal? "base")) (← yMap (← j.getObjVal? "overlay"))))
  | "providers_overlay" =>
    return yJson (.map (overlayWorkspace (← yMap (← j.getObjVal? "doc")) (← bool j "exists")
      (← bool j "same_file") (← yMap (← j.getObjVal? "overlay"))))
  | "providers_bounds" =>
    let t ← j.getObjVal? "tuning"
    let given ← tierNames.filterMapM fun name =>
      match t.getObjVal? name with
      | .ok v => do return some (name, ← bounds v)
      | .error _ => return none
    return match boundsFromTuning (← str j "tier") (tierTuning tierNames (fun x => List.lookup x given)) with
      | some b => boundsJson b
      | none => Json.null
  | other => throw s!"unknown fn {other}"

end AutoSE.Providers.Json
