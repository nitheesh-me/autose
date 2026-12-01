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
  | "context_reserved_output" => Context.Json.evalFn "context_reserved_output" j
  | "context_message_budget" => Context.Json.evalFn "context_message_budget" j
  | "context_max_output" => Context.Json.evalFn "context_max_output" j
  | "context_estimate" => Context.Json.evalFn "context_estimate" j
  | "context_looks_truncated" => Context.Json.evalFn "context_looks_truncated" j
  | "context_loaded_entry" => Context.Json.evalFn "context_loaded_entry" j
  | "context_to_model_info" => Context.Json.evalFn "context_to_model_info" j
  | "context_advise" => Context.Json.evalFn "context_advise" j
  | "context_window_choices" => Context.Json.evalFn "context_window_choices" j
  | "context_capability_warnings" => Context.Json.evalFn "context_capability_warnings" j
  | "context_doctor" => Context.Json.evalFn "context_doctor" j
  | "context_serves" => Context.Json.evalFn "context_serves" j
  | "context_adopt" => Context.Json.evalFn "context_adopt" j
  | "context_request" => Context.Json.evalFn "context_request" j
  | "context_set_window" => Context.Json.evalFn "context_set_window" j
  | "context_match_loaded" => Context.Json.evalFn "context_match_loaded" j
  | "context_save_workspace" => Context.Json.evalFn "context_save_workspace" j
  | "context_facts" => Context.Json.evalFn "context_facts" j
  | "agentloop_iterate" => AgentLoop.Json.iterate j
  | "agentloop_filter" => AgentLoop.Json.filter j
  | "agentloop_reasoning_of" => AgentLoop.Json.reasoningOf j
  | "agentloop_to_message" => AgentLoop.Json.toMessage j
  | "agentloop_stream_calls" => AgentLoop.Json.streamCalls j
  | "agentloop_normalise_calls" => AgentLoop.Json.normaliseCalls j
  | "agentloop_effort_field" => AgentLoop.Json.effortField j
  | "agentloop_record_attempts" => AgentLoop.Json.recordAttempts j
  | "agentloop_session_record" => AgentLoop.Json.sessionRecord j
  | "agentloop_put" => AgentLoop.Json.put j
  | "agentloop_commands_body" => AgentLoop.Json.commandsBody j
  | "agentloop_split_prompt" => AgentLoop.Json.splitPrompt j
  | "agentloop_with_stage_rules" => AgentLoop.Json.withStageRules j
  | "agentloop_classifier_read" => AgentLoop.Json.classifierRead j
  | "agentloop_stream_round" => AgentLoop.Json.streamRound j
  | "agentloop_final_answer" => AgentLoop.Json.finalAnswer j
  | "agentloop_facts" => AgentLoop.Json.facts j
  | "tools_edit_file" => Tools.Diff.eval "tools_edit_file" j
  | "tools_preview" => Tools.Diff.eval "tools_preview" j
  | "tools_safe_name" => Tools.Diff.eval "tools_safe_name" j
  | "tools_rotate" => Tools.Diff.eval "tools_rotate" j
  | "tools_is_error_result" => Tools.Diff.eval "tools_is_error_result" j
  | "tools_failed_writes" => Tools.Diff.eval "tools_failed_writes" j
  | "tools_child_env" => Tools.Diff.eval "tools_child_env" j
  | "tools_git_env" => Tools.Diff.eval "tools_git_env" j
  | "tools_git_request" => Tools.Diff.eval "tools_git_request" j
  | "tools_git_translate" => Tools.Diff.eval "tools_git_translate" j
  | "tools_matches_name" => Tools.Diff.eval "tools_matches_name" j
  | "tools_facts" => Tools.Diff.eval "tools_facts" j
  | "dashboard_facts" => Dashboard.Json.evalFn "dashboard_facts" j
  | "dashboard_hostname" => Dashboard.Json.evalFn "dashboard_hostname" j
  | "dashboard_authorize" => Dashboard.Json.evalFn "dashboard_authorize" j
  | "dashboard_cron_field" => Dashboard.Json.evalFn "dashboard_cron_field" j
  | "dashboard_parse_cron" => Dashboard.Json.evalFn "dashboard_parse_cron" j
  | "dashboard_day_matches" => Dashboard.Json.evalFn "dashboard_day_matches" j
  | "dashboard_on_failure" => Dashboard.Json.evalFn "dashboard_on_failure" j
  | "dashboard_render_prompt" => Dashboard.Json.evalFn "dashboard_render_prompt" j
  | "dashboard_bg_form" => Dashboard.Json.evalFn "dashboard_bg_form" j
  | "dashboard_record" => Dashboard.Json.evalFn "dashboard_record" j
  | "dashboard_replay" => Dashboard.Json.evalFn "dashboard_replay" j
  | "dashboard_output" => Dashboard.Json.evalFn "dashboard_output" j
  | "dashboard_preview" => Dashboard.Json.evalFn "dashboard_preview" j
  | "dashboard_request_title" => Dashboard.Json.evalFn "dashboard_request_title" j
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
