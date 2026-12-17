/-
JSON adapters for the `cheap_*` cases of `autose-model`, used by
`tests/model/test_differential_cheap_loop.py`. Not part of the model.
-/
import Lean.Data.Json
import AutoSEModel.Context
import AutoSEModel.AgentLoop.Memory
import AutoSEModel.AgentLoop.Clip
import AutoSEModel.AgentLoop.Malformed
import AutoSEModel.Pipeline.Wait
import AutoSEModel.Session.Store

namespace AutoSE.Context.CheapJson
open Lean

def optNat (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .ok .null | .error _ => .ok none
  | .ok v => v.getNat? |>.map some

def optInt (j : Json) (k : String) : Option Int := (j.getObjValAs? Int k).toOption

def msgs (j : Json) : Except String (List Msg) :=
  return (← (← j.getObjValAs? (Array Json) "messages").toList.mapM fun m => do
    let role ← match (← m.getObjValAs? String "role") with
      | "system" => pure Role.system | "user" => pure Role.user
      | "assistant" => pure Role.assistant | "tool" => pure Role.tool
      | r => throw s!"unknown role {r}"
    pure ({ role, size := ← m.getObjValAs? Nat "size", label := ← m.getObjValAs? String "label" } : Msg))

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "cheap_fit_noticed" =>
    let cg ← j.getObjValAs? Nat "cost_general"
    let cr ← j.getObjValAs? Nat "cost_rounds"
    let cost : Notice → Nat := fun | .general => cg | .rounds => cr
    return match fitNoticed (← msgs j) (← optNat j "request_index") (← j.getObjValAs? Nat "budget")
        (← j.getObjValAs? Nat "target") cost with
      | some (out, n) => Json.mkObj [("labels", toJson (out.map (·.label))),
          ("notice", match n with
            | some .general => toJson "general" | some .rounds => toJson "rounds"
            | none => Json.null)]
      | none => Json.null
  | "cheap_record_turns" =>
    let cfg : AgentLoop.SessionCfg :=
      { maxVerbatim := Session.Store.effective (optInt j "max_verbatim") 4,
        maxExchange := Session.Store.effectiveCap (optInt j "max_exchange") 100000,
        compress := false }
    let turns ← (← j.getObjValAs? (Array Json) "turns").toList.mapM fun t => do
      return (⟨← t.getObjValAs? String "prompt", ← t.getObjValAs? String "answer",
        ← t.getObjValAs? Bool "succeeded", [], []⟩ : AgentLoop.Turn)
    let (shown, s) := turns.foldl (fun (acc : List AgentLoop.Turn × AgentLoop.Session) t =>
      AgentLoop.recordTurn cfg [] t acc.1 acc.2) ([], {})
    return Json.mkObj [("shown", toJson (shown.map (·.answer))),
      ("exchanges", toJson (s.exchanges.map fun (p, a) => [p, a]))]
  | "cheap_wait" =>
    let checks ← (← j.getObjValAs? (Array Json) "checks").toList.mapM fun c => do
      return ((← (← c.getArrVal? 0).getBool?), (← (← c.getArrVal? 1).getInt?))
    let r := Pipeline.Wait.wait (← j.getObjValAs? Int "slice") (← j.getObjValAs? Int "start")
      (← j.getObjValAs? Int "seconds") checks
    return Json.mkObj [("sleeps", toJson r.1), ("end", toJson (match r.2 with
      | .stopped => "stopped" | .elapsed => "elapsed" | .unknown => "unknown"))]
  | "cheap_cells" =>
    return toJson (AgentLoop.Clip.richCells (← j.getObjValAs? String "text").toList)
  | "cheap_clip" =>
    return toJson (String.ofList (AgentLoop.Clip.clip AgentLoop.Clip.richCells
      (← j.getObjValAs? String "text").toList (← j.getObjValAs? Nat "width")))
  | "cheap_reason_row" =>
    return toJson (String.ofList (AgentLoop.Clip.reasonRow AgentLoop.Clip.richCells
      (← j.getObjValAs? Nat "console_width")
      (AgentLoop.Clip.pickWhy (← j.getObjValAs? String "reason").toList
        (← j.getObjValAs? String "message").toList)))
  | "cheap_malformed" =>
    let message ← j.getObjValAs? String "message"
    let exc := match j.getObjValAs? String "reason" with
      | .ok r => AgentLoop.Malformed.MalformedError.make message r
      | .error _ => AgentLoop.Malformed.MalformedError.make message
    let p := AgentLoop.Malformed.emitted (← j.getObjValAs? String "stage")
      (← j.getObjValAs? Nat "round") (← j.getObjValAs? Nat "attempt") exc
    return Json.mkObj [("message", toJson p.message), ("stage", toJson p.stage),
      ("round", toJson p.round), ("attempt", toJson p.attempt), ("reason", toJson p.reason)]
  | _ => throw s!"unknown function {fn}"

end AutoSE.Context.CheapJson
