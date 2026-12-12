/-
JSON adapters for the `agentloop_*` cases of `autose-model` (`spec/Main.lean`), used by
`tests/model/test_differential_agentloop.py`.
-/
import Lean.Data.Json
import AutoSEModel.AgentLoop.Loop
import AutoSEModel.AgentLoop.Stream
import AutoSEModel.AgentLoop.Memory
import AutoSEModel.AgentLoop.Prompts
import AutoSEModel.Session.Store

namespace AutoSE.AgentLoop.Json
open Lean

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def strD (j : Json) (k : String) (d : String := "") : String := (j.getObjValAs? String k).toOption.getD d
def boolD (j : Json) (k : String) (d : Bool) : Bool := (j.getObjValAs? Bool k).toOption.getD d
def arr (j : Json) (k : String) : Except String (List Json) :=
  (j.getObjValAs? (Array Json) k).map Array.toList
def optNat (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
def optStr (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def pairs (j : Json) (k : String) : Except String (List (String × String)) := do
  (← arr j k).mapM fun p => do
    let a ← p.getArrVal? 0 >>= (·.getStr?)
    let b ← p.getArrVal? 1 >>= (·.getStr?)
    return (a, b)

def stopName : Stop → String
  | .answered => "answered" | .emptyAnswer => "empty_answer"
  | .outputBudgetExhausted => "output_budget_exhausted" | .stalled => "stalled"
  | .roundCap => "round_cap"

def completion (r : Json) : Except String Completion := do
  let calls ← ((arr r "calls").toOption.getD []).mapM fun c =>
    return ({ name := strD c "name" "read_file", wrote := boolD c "wrote" false } : Call)
  return { content := strD r "content", calls, finish := strD r "finish",
           reasoning := strD r "reasoning", progress := boolD r "progress" true }

def reply (r : Json) : Except String Reply := do
  match ← str r "kind" with
  | "ok" => return .ok (← completion r)
  | "malformed" => return .malformed
  | "failed" => return .failed
  | k => throw s!"unknown reply {k}"

def iterate (j : Json) : Except String Json := do
  let cfg : Cfg := { maxNudges := optNat j "max_nudges",
                     requiresChanges := boolD j "requires_changes" false,
                     maxRounds := optNat j "max_rounds" }
  let rs ← (← arr j "replies").mapM reply
  let (e, s) := AgentLoop.iterate cfg rs {}
  let base := [("nudges", toJson (nudgeCount s)), ("requests", toJson s.requests.length)]
  return Json.mkObj <| match e with
    | .result r => [("end", toJson "result"), ("content", toJson r.content), ("stop", toJson (stopName r.stop))] ++ base
    | .raised m => [("end", toJson "raised"), ("malformed", toJson m)] ++ base
    | .outOfOracle => [("end", toJson "out")] ++ base

def filter (j : Json) : Except String Json := do
  let ds ← (← arr j "deltas").mapM (·.getStr?)
  return toJson (filterStream ds)

def reasoningOf (j : Json) : Except String Json := do
  return toJson (AgentLoop.reasoningOf (← pairs j "payload"))

def toMessage (j : Json) : Except String Json := do
  let c ← completion j
  let m := AgentLoop.toMessage c
  return Json.mkObj [("content", match m.content with | some s => toJson s | none => Json.null),
                     ("calls", toJson m.calls)]

def callJson (c : WireCall) : Json :=
  Json.mkObj [("id", toJson c.id), ("name", toJson c.name), ("args", toJson c.args)]

def streamCalls (j : Json) : Except String Json := do
  let ds ← (← arr j "deltas").mapM fun d =>
    return ({ index := optNat d "index", id := strD d "id", name := strD d "name",
              args := strD d "args" } : CallDelta)
  return toJson ((AgentLoop.streamCalls ds).map callJson)

def normaliseCalls (j : Json) : Except String Json := do
  let cs ← (← arr j "calls").mapM fun d =>
    return ({ id := strD d "id", name := strD d "name", args := strD d "args" } : Slot)
  return toJson ((AgentLoop.normaliseCalls cs).map callJson)

def effortField (j : Json) : Except String Json := do
  return match AgentLoop.effortField (← pairs j "extras") (optStr j "effort") with
    | some e => toJson e
    | none => Json.null

def recordAttempts (j : Json) : Except String Json := do
  let as := (recordAll ⟨[], []⟩ (← pairs j "steps")).kept
  return toJson (as.map fun a => Json.mkObj [("stage", toJson a.stage),
    ("number", toJson a.number), ("feedback", toJson a.feedback)])

def sessionRecord (j : Json) : Except String Json := do
  -- Configured values as Python receives them (an int, or null/absent for "unset", which means
  -- the default), turned into bounds exactly as `SessionMemory.__init__` does
  -- (`AutoSE.Session.Store.effective`).
  let intO (k : String) : Option Int := (j.getObjValAs? Int k).toOption
  let cfg : SessionCfg := { maxVerbatim := AutoSE.Session.Store.effective (intO "max_verbatim") 4,
                            maxSummary := AutoSE.Session.Store.effective (intO "max_summary") 2000,
                            compress := boolD j "compress" true,
                            maxExchange := AutoSE.Session.Store.effectiveCap (intO "max_exchange") 100000 }
  let outs ← (← arr j "outs").mapM fun o => return (o.getStr?).toOption
  let recs ← pairs j "records"
  -- each record consumes the summariser outputs its own re-bound needs, in order
  let rec go : List (String × String) → List (Option String) → Session → Session
    | [], _, s => s
    | (p, a) :: rest, outs, s =>
      let need := match cfg.maxVerbatim with
        | none => 0
        | some k => (s.exchanges.length + 1) - k
      go rest (outs.drop need) (record cfg outs p a s).1
  let s := go recs outs {}
  return Json.mkObj [("exchanges", toJson (s.exchanges.map fun (p, a) => [p, a])),
    ("summary", toJson s.summary), ("dropped", toJson s.dropped), ("failures", toJson s.failures)]

/-- `Session._record` over a run of turns: per turn, what it emits and how many summaries failed
(the `history_dropped` event's `exchanges`), then the memory it leaves (#27). -/
def promoteTurns (j : Json) : Except String Json := do
  let intO (k : String) : Option Int := (j.getObjValAs? Int k).toOption
  let cfg : SessionCfg := { maxVerbatim := AutoSE.Session.Store.effective (intO "max_verbatim") 4,
                            maxSummary := AutoSE.Session.Store.effective (intO "max_summary") 2000 }
  let outs ← (← arr j "outs").mapM fun o => return (o.getStr?).toOption
  let turns ← (← arr j "turns").mapM fun t => do
    return (⟨← str t "prompt", ← str t "answer", boolD t "succeeded" true, [], []⟩ : Turn)
  let rec go : List Turn → List (Option String) → Session → List Json → Session × List Json
    | [], _, s, acc => (s, acc.reverse)
    | t :: rest, outs, s, acc =>
      let need := if !t.succeeded then 0 else match cfg.maxVerbatim with
        | none => 0
        | some k => (s.exchanges.length + 1) - k
      let r := promote cfg outs t s
      go rest (outs.drop need) r.1
        (Json.mkObj [("events", toJson r.2), ("lost", toJson (r.1.failures - s.failures))] :: acc)
  let (s, per) := go turns outs {} []
  return Json.mkObj [("turns", toJson per),
    ("exchanges", toJson (s.exchanges.map fun (p, a) => [p, a])),
    ("dropped", toJson s.dropped), ("failures", toJson s.failures)]

/-- `recordInterrupted`: a session holding `exchanges` (and `dropped`), then one `record` whose
summary request is interrupted. -/
def sessionRecordInterrupted (j : Json) : Except String Json := do
  let intO (k : String) : Option Int := (j.getObjValAs? Int k).toOption
  let cfg : SessionCfg := { maxVerbatim := AutoSE.Session.Store.effective (intO "max_verbatim") 4,
                            maxSummary := AutoSE.Session.Store.effective (intO "max_summary") 2000,
                            compress := boolD j "compress" true }
  let s : Session := { exchanges := ← pairs j "exchanges", dropped := (optNat j "dropped").getD 0 }
  let (r, interrupted) := recordInterrupted cfg (strD j "prompt") (strD j "answer") s
  return Json.mkObj [("exchanges", toJson (r.exchanges.map fun (p, a) => [p, a])),
    ("summary", toJson r.summary), ("dropped", toJson r.dropped), ("failures", toJson r.failures),
    ("interrupted", toJson interrupted)]

/-- `promoteInterrupted`: a session holding `exchanges` (and `dropped`), then one turn whose
history summary request is interrupted. -/
def promoteInterruptedJ (j : Json) : Except String Json := do
  let intO (k : String) : Option Int := (j.getObjValAs? Int k).toOption
  let cfg : SessionCfg := { maxVerbatim := AutoSE.Session.Store.effective (intO "max_verbatim") 4,
                            maxSummary := AutoSE.Session.Store.effective (intO "max_summary") 2000,
                            compress := boolD j "compress" true }
  let s : Session := { exchanges := ← pairs j "exchanges", dropped := (optNat j "dropped").getD 0 }
  let t : Turn := ⟨strD j "prompt", strD j "answer", boolD j "succeeded" true, [], []⟩
  let r := promoteInterrupted cfg t s
  let m := r.session
  return Json.mkObj [("exchanges", toJson (m.exchanges.map fun (p, a) => [p, a])),
    ("summary", toJson m.summary), ("dropped", toJson m.dropped), ("failures", toJson m.failures),
    ("events", toJson r.events), ("interrupted", toJson r.interrupted),
    ("recorded", toJson r.recorded), ("saved", toJson r.saved)]

def put (j : Json) : Except String Json := do
  let max := (optNat j "max").getD 0
  return toJson ((AgentLoop.put max [] "a" (← str j "content")).isSome)

def commandsBody (j : Json) : Except String Json := do
  return toJson (AgentLoop.commandsBody (← pairs j "commands"))

def fenced (j : Json) : Except String Json := do
  return toJson (String.ofList (AgentLoop.fenced (← str j "info").toList (← str j "body").toList))

def splitPrompt (j : Json) : Except String Json := do
  let p := AgentLoop.splitPrompt (← str j "full").toList (← str j "shared").toList
  return toJson [String.ofList p.1, String.ofList p.2]

def withStageRules (j : Json) : Except String Json := do
  return toJson (String.ofList
    (AgentLoop.withStageRules (← str j "rules").toList (← str j "prompt").toList))

def sourceName : Source → String
  | .model => "model" | .textScan => "text_scan" | .fallback => "fallback"

def classifierRead (j : Json) : Except String Json := do
  let r := AgentLoop.classifierRead (← str j "content") (optStr j "json") (optStr j "scan_content")
    (← str j "reasoning") (optStr j "scan_reasoning")
  return toJson [r.1, sourceName r.2]

def streamRound (j : Json) : Except String Json := do
  let cs ← (← arr j "chunks").mapM fun c => do
    let result ← match c.getObjVal? "result" with
      | .ok Json.null | .error _ => pure none
      | .ok r => some <$> completion r
    let resent := (c.getObjValAs? Bool "resent").toOption.getD false
    return ({ content := strD c "content", reasoning := strD c "reasoning", result, resent } : Chunk)
  let (y, e, c) := AgentLoop.streamRound cs
  return Json.mkObj [("yielded", toJson y),
    ("reasoning", toJson (e.filterMap fun | .reasoningDelta s => some s | _ => none)),
    ("resent", toJson (e.filter (· == .streamResent)).length),
    ("content", toJson c.content), ("calls", toJson (c.calls.map (·.name)))]

/-- `openaiStream` on a scripted endpoint: the chunks (content, `resent`, the result's content)
and the number of requests (#22). -/
def openaiStreamJ (j : Json) : Except String Json := do
  let ds ← (← arr j "deltas").mapM fun d => match d.getStr? with
    | .ok s => pure s | .error e => throw e
  let w : Wire := { deltas := ds, dropped := boolD j "dropped" false,
                    final := { content := String.join (ds.filter (· ≠ "")) },
                    retried := { content := strD j "retried", reasoning := strD j "retried_reasoning" } }
  let (cs, n) := AgentLoop.openaiStream w
  return Json.mkObj [("requests", toJson n),
    ("chunks", toJson (cs.map fun ch => Json.mkObj [("content", toJson ch.content),
      ("reasoning", toJson ch.reasoning), ("resent", toJson ch.resent),
      ("result", match ch.result with | some c => toJson c.content | none => Json.null)])),
    ("after_mark", toJson (AgentLoop.afterMark cs))]

def finalAnswer (j : Json) : Except String Json := do
  return toJson (AgentLoop.finalAnswer (← pairs j "artifacts") (optStr j "ledger"))

def facts (_ : Json) : Except String Json := do
  return Json.mkObj [
    ("agent_memory_sites", toJson agentMemorySites),
    ("agent_memory_attributes", toJson agentMemoryAttributes),
    ("dropped_readers", toJson droppedReaders),
    ("builtin_shared", toJson (builtinShared.map fun (n, b) => Json.mkObj [("stage", toJson n), ("shared", toJson b)])),
    ("effort_callers", toJson effortCallers),
    ("classifier_default_effort", toJson classifierDefaultEffort)]

end AutoSE.AgentLoop.Json
