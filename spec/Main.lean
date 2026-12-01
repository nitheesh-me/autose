/-
`autose-model`: evaluate the Lean model on JSON cases, one per line, for the Python differential
tests (`tests/model/`). Each input line is `{"fn": <name>, ...arguments}`; each output line is
`{"ok": <result>}` or `{"error": <message>}`.
-/
import AutoSEModel

open Lean AutoSE

def rawTier (s : String) : RawTier :=
  match s with
  | "spark" => .known .spark | "craft" => .known .craft | "forge" => .known .forge
  | _ => .junk

def tierName : Tier → String
  | .spark => "spark" | .craft => "craft" | .forge => "forge"

def status? : String → Option Status
  | "Not Started" => some .notStarted | "Implemented" => some .implemented
  | "In Progress" => some .inProgress | "Blocked" => some .blocked
  | "Verified" => some .verified | "Failed" => some .failed | "Unverified" => some .unverified
  | _ => none

def stage? : String → Option Stage
  | "design" => some .design | "plan" => some .plan
  | "execute" => some .execute | "validate" => some .validate | _ => none

def stageName : Stage → String
  | .design => "design" | .plan => "plan" | .execute => "execute" | .validate => "validate"

def feedbackJson : Feedback → Json
  | .stated ws => Json.mkObj [("stated", toJson ws)]
  | .unmetIds ids => Json.mkObj [("unmet_ids", toJson ids)]
  | .rejected => "rejected"
  | .noVerdictLine => "no_verdict_line"

def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def getStrs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList

def eval (j : Json) : Except String Json := do
  match ← getStr j "fn" with
  | "ratchet" =>
    let cur ← getStr j "current"
    let cur := match rawTier cur with | .known t => some t | .junk => none
    return toJson (tierName (ratchet cur (rawTier (← getStr j "proposed"))))
  | "derive_verdict" =>
    let ledger ← j.getObjValAs? (Array Json) "ledger"
    let rs ← ledger.toList.mapM fun r => do
      let st ← getStr r "status"
      let some s := status? st | throw s!"unknown status {st}"
      return ({ id := ← getStr r "id", description := ← getStr r "description", status := s } : Req)
    let line ← match j.getObjVal? "line" with
      | .ok Json.null | .error _ => pure none
      | .ok l => do pure (some ((← l.getObjValAs? Bool "passed"), (← getStrs l "words")))
    let av ← (← getStrs j "available").mapM fun s =>
      match stage? s with | some st => pure st | none => throw s!"unknown stage {s}"
    let v := deriveVerdict line rs av
    return Json.mkObj [("passed", toJson v.passed), ("target", toJson (stageName v.target)),
      ("feedback", feedbackJson v.feedback), ("unmet", toJson v.unmet),
      ("overridden", toJson v.overridden), ("unchecked_only", toJson v.uncheckedOnly)]
  | "pattern_from" =>
    return match Allowance.patternFrom (← getStrs j "words") with
      | some p => toJson p
      | none => Json.null
  | "count" =>
    return toJson (Tools.pyCount (← getStr j "content").toList (← getStr j "old").toList)
  | "record" =>
    let steps ← j.getObjValAs? (Array (Array String)) "steps"
    let r := steps.foldl (fun acc s => Tools.record acc (s[0]!) (s[1]!)) none
    return match r with
      | some c => Json.mkObj [("before", toJson c.before), ("after", toJson c.after)]
      | none => Json.null
  | "classify_ollama" =>
    return toJson (reprStr (Retry.classifyOllama (← j.getObjValAs? Nat "code") (← getStrs j "hints")))
  | "classify_openai" =>
    return toJson (reprStr (Retry.classifyOpenAI (← j.getObjValAs? Nat "code") (← getStrs j "hints")))
  | other => throw s!"unknown fn {other}"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let out := match Json.parse line >>= eval with
    | .ok v => Json.mkObj [("ok", v)]
    | .error e => Json.mkObj [("error", toJson e)]
  stdout.putStrLn out.compress
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
