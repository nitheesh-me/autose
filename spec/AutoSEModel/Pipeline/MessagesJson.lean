/-
JSON entry points for `autose-model` (`spec/Main.lean`), used by
`tests/model/test_differential_messages.py`: each `msg_*` function decodes its arguments, runs a
mirror from `Pipeline.Messages`, and encodes the result.
-/
import Lean
import AutoSEModel.Pipeline.Messages

namespace AutoSE.Pipeline.MessagesJson
open Lean Messages

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def strs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList

/-- A change as `dashboard_review_changes` reads it: path, restorable, reason, edited outside. -/
def change (j : Json) : Except String Session.Journal.FileChange := do
  return { path := ← str j "path", before := none, after := none,
           restorable := ← j.getObjValAs? Bool "restorable", reason := ← str j "reason",
           editedOutside := ← j.getObjValAs? Bool "edited_outside" }

def changes (j : Json) : Except String (List Session.Journal.FileChange) := do
  (← j.getObjValAs? (Array Json) "changes").toList.mapM change

def exc (j : Json) : Except String Exc := do
  match ← str j "kind" with
  | "malformed" => return .malformed (← str j "message") (← str j "reason")
  | "autose" => return .autose (← str j "message")
  | "foreign" => return .foreign (← str j "type") (← str j "message")
  | k => throw s!"unknown exception kind {k}"

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "msg_cancellation" =>
    return toJson (render (cancellationMessage (← str j "stage") (← strs j "artifacts")
      (← strs j "files") (← str j "reason") (← str j "review")))
  | "msg_out_of_time" =>
    return toJson (render (outOfTime (← str j "limit") (← str j "stage") (← strs j "artifacts")
      (← strs j "files") (← str j "review")))
  | "msg_stuck" =>
    return toJson (render (stuckMessage (← j.getObjValAs? Nat "n") (← str j "said") (← str j "tier")))
  | "msg_review_words" =>
    return toJson (reviewWords (sessionReview (← j.getObjValAs? Bool "dashboard")) (← changes j))
  | "msg_failure" => return toJson (failureMessage (← exc j))
  | "msg_stage_stop" =>
    let f := Staged.stageStop (← j.getObjValAs? Bool "person_asked") (← j.getObjValAs? Bool "expired")
    let (m, r, c) := agentCancelled (← str j "agent") (stopReasonCause f (← str j "person_reason"))
    return toJson [m, r, c]
  | "msg_stopped_stage" =>
    let f := Staged.stageStop (← j.getObjValAs? Bool "person_asked") (← j.getObjValAs? Bool "expired")
    let (r, m) := stoppedStage f (← str j "limit") (← str j "stage") (← str j "person_reason")
      (← str j "review") (← strs j "artifacts") (← strs j "files")
    return toJson [r, render m]
  | "msg_bound_reason" => return toJson (boundReason (← j.getObjValAs? Bool "time_budget"))
  | other => throw s!"unknown fn {other}"

end AutoSE.Pipeline.MessagesJson
