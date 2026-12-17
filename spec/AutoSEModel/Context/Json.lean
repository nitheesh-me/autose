/-
JSON in and out for the `context_*` cases of `autose-model` (`spec/Main.lean`), used by
`tests/model/test_differential_context.py`.
-/
import Lean.Data.Json
import AutoSEModel.Context.Budget
import AutoSEModel.Context.Advice
import AutoSEModel.Context.Window
import AutoSEModel.Context.Facts

namespace AutoSE.Context.Json
open Lean AutoSE.Context.Advice AutoSE.Context.Window

def optNat (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => do pure (some (← v.getNat?))

def optInt (j : Json) (k : String) : Except String (Option Int) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => do pure (some (← v.getInt?))

def nat (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def bool (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k

def pairOpt (v : Json) : Except String (Option (Nat × Nat)) :=
  match v with
  | Json.null => pure none
  | _ => do
    let a ← v.getArrVal? 0
    let b ← v.getArrVal? 1
    pure (some (← a.getNat?, ← b.getNat?))

def info (j : Json) : Except String MInfo := do
  let gpu ← match j.getObjVal? "gpu" with
    | .ok v => pairOpt v
    | .error _ => pure none
  let tools ← match j.getObjVal? "tools" with
    | .ok Json.null | .error _ => pure none
    | .ok v => do pure (some (← v.getBool?))
  return { served := ← optNat j "served", measured := (← bool j "measured"),
           maximum := ← optNat j "maximum", gpu, tools }

def optInfo (j : Json) (k : String) : Except String (Option MInfo) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => do pure (some (← info v))

def infoJson (i : MInfo) : Json :=
  Json.mkObj [("served", toJson i.served), ("measured", toJson i.measured),
    ("maximum", toJson i.maximum),
    ("gpu", match i.gpu with | some (a, b) => toJson [a, b] | none => Json.null),
    ("tools", toJson i.tools)]

def levelName : Advice.Level → String
  | .ok => "ok" | .info => "info" | .warning => "warning" | .blocking => "blocking"

def noteName : Note → String
  | .belowMinimum => "below_minimum" | .belowDefault => "below_default" | .minimum => "minimum" | .tight => "tight" | .room => "room"
  | .largerSpill => "larger_spill" | .largerMayPush => "larger_may_push"
  | .largerMemory => "larger_memory"

def warnName : Warn → String
  | .noTools => "no_tools" | .window _ => "window" | .tooSmall _ => "too_small"

def refusalName : Refusal → String
  | .fixedWindow => "fixed_window" | .belowMinimum => "below_minimum"
  | .aboveMaximum => "above_maximum" | .busy => "busy" | .otherProvider => "other_provider"
  | .link => "link" | .outside => "outside"

def sessJson (s : Sess) : Json :=
  Json.mkObj [("limit", toJson s.limit),
    ("info", match s.info with | some i => infoJson i | none => Json.null),
    ("chosen", toJson s.chosen), ("matched", toJson s.matched),
    ("changes", toJson (s.changes.map fun (p, t) => Json.mkObj [("previous", toJson p),
      ("tokens", toJson t)])),
    ("rebuilds", toJson s.rebuilds)]

def sess (j : Json) : Except String Sess := do
  return { provider := ← str j "provider", limit := ← optNat j "limit", info := ← optInfo j "info",
           chosen := ← optNat j "chosen", configured := ← optNat j "configured",
           configuredProvider := ← str j "configured_provider" }

def pairsJson (xs : List (String × String)) : Json :=
  toJson (xs.map fun (a, b) => [a, b])

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "context_reserved_output" =>
    return toJson (Budget.reservedOutputFor (← optNat j "limit") (← nat j "fnum") (← nat j "fden")
      (← nat j "lo") (← nat j "hi"))
  | "context_message_budget" =>
    return toJson (Budget.messageBudget (← nat j "limit") (← nat j "reserved") (← nat j "sfnum")
      (← nat j "sfden") (← nat j "tools"))
  | "context_max_output" =>
    return toJson (Budget.maxOutputTokens (← optNat j "limit") (← nat j "reserved"))
  | "context_estimate" => return toJson (Budget.estimateLen (← nat j "length"))
  | "context_looks_truncated" =>
    return toJson (Budget.looksTruncated (← optNat j "estimated") (← j.getObjValAs? Int "prompt"))
  | "context_loaded_entry" =>
    return match loadedEntry (← optInt j "length") (← optInt j "size") (← optInt j "vram") with
      | some (l, g) => Json.mkObj [("length", toJson l),
          ("gpu", match g with | some (a, b) => toJson [a, b] | none => Json.null)]
      | none => Json.null
  | "context_to_model_info" =>
    let observed ← match j.getObjVal? "observed" with
      | .ok Json.null | .error _ => pure none
      | .ok v => do
        let len ← (← v.getArrVal? 0).getNat?
        pure (some (len, ← pairOpt (← v.getArrVal? 1)))
    return infoJson (toModelInfo (← optInt j "maximum") observed)
  | "context_advise" =>
    let a := advise (← info (← j.getObjVal? "info")) (← str j "provider") (← nat j "min_usable")
      comfortableTokens (← bool j "adjustable")
    return Json.mkObj [("level", toJson (levelName a.level)), ("recommended", toJson a.recommended),
      ("remedy", toJson a.remedy.render), ("adjustable", toJson a.adjustable),
      ("needs_attention", toJson a.needsAttention)]
  | "context_window_choices" =>
    let cs := windowChoices (← info (← j.getObjVal? "info")) (← nat j "min_usable")
      comfortableTokens (← optNat j "lowest")
    return toJson (cs.map fun c => Json.mkObj [("tokens", toJson c.tokens),
      ("note", toJson (noteName c.note)), ("current", toJson c.current),
      ("recommended", toJson c.recommended)])
  | "context_fit" =>
    let ms ← (← j.getObjValAs? (Array Json) "messages").toList.mapM fun m => do
      let role ← match (← str m "role") with
        | "system" => pure Role.system | "user" => pure Role.user
        | "assistant" => pure Role.assistant | "tool" => pure Role.tool
        | r => throw s!"unknown role {r}"
      pure ({ role, size := ← nat m "size", label := ← str m "label" } : Msg)
    return match fit ms (← optNat j "request_index") (← nat j "budget") (← nat j "target") with
      | some out => toJson (out.map (·.label))
      | none => Json.null
  | "context_capability_warnings" =>
    let ws := capabilityWarnings (← optInfo j "info") (← str j "provider") (← bool j "serves")
      (← nat j "floor")
    return toJson (ws.map warnName)
  | "context_doctor" =>
    let rts ← (← j.getObjValAs? (Array Json) "runtimes").toList.mapM fun r => do
      let ms ← (← r.getObjValAs? (Array Json) "models").toList.mapM info
      pure ((← str r "provider"), (← bool r "serves"), ms)
    return toJson ((doctorAdvisories rts (← nat j "floor")).map (·.length))
  | "context_serves" => return toJson (serves (← str j "provider"))
  | "context_adopt" =>
    let (l, i) := adopt (← bool j "serves") (← optNat j "limit") (← optInfo j "info")
      (← optNat j "explicit")
    return Json.mkObj [("limit", toJson l),
      ("info", match i with | some i => infoJson i | none => Json.null)]
  | "context_request" =>
    return Json.mkObj [("num_ctx", toJson (requestNumCtx (← optNat j "limit"))),
      ("think", toJson (requestThink (match j.getObjVal? "effort" with
        | .ok (Lean.Json.str e) => some e | _ => none)))]
  | "context_set_window" =>
    return match setContextWindow (← sess j) (← optNat j "floor") (← nat j "tokens") with
      | .ok s => Json.mkObj [("ok", sessJson s)]
      | .error r => Json.mkObj [("refused", toJson (refusalName r))]
  | "context_match_loaded" =>
    let loaded ← match j.getObjVal? "loaded" with
      | .ok Json.null | .error _ => pure none
      | .ok v => do pure (some ((← (← v.getArrVal? 0).getNat?), ← pairOpt (← v.getArrVal? 1)))
    let (s, changed) := matchLoaded (← sess j) (← optNat j "floor") loaded
    return Json.mkObj [("changed", toJson changed), ("session", sessJson s)]
  | "context_save_workspace" =>
    return match saveWorkspace (← nat j "tokens") (← bool j "dir_link") (← bool j "file_link")
        (← bool j "outside") with
      | .ok () => Json.mkObj [("ok", Lean.Json.bool true)]
      | .error r => Json.mkObj [("refused", toJson (refusalName r))]
  | "context_facts" =>
    return Json.mkObj [
      ("advice_imports", toJson (Facts.adviceImports.map fun (m, ns) => Json.mkObj
        [("module", toJson m), ("names", toJson ns)])),
      ("advise_calls", pairsJson Facts.adviseCalls),
      ("floor_sources", pairsJson Facts.floorSources),
      ("window_choices_calls", toJson (Facts.windowChoicesCalls.map fun (a, b, c) => #[a, b, c])),
      ("provider_name_comparisons", pairsJson Facts.providerNameComparisons),
      ("serves_readers", toJson Facts.servesReaders),
      ("window_sites", toJson Facts.windowSites),
      ("registry", toJson (registry.map fun (n, b) => Json.mkObj
        [("name", toJson n), ("serves", toJson b)]))]
  | other => throw s!"unknown fn {other}"

end AutoSE.Context.Json
