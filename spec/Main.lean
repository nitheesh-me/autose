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

/-- The differential tests only send `run_command` requests; URLs are never parsed. -/
def approvalUrl : Approval.Url := { hostOf := fun _ => none, hostOk := fun _ => false }

/-- `args`: a list of `[name, value]`, a value being a string or `null` for anything else. -/
def approvalArgs (j : Json) : Except String Approval.Gate.Args := do
  let items ← j.getObjValAs? (Array (Array Json)) "args"
  items.toList.mapM fun kv => do
    let k ← (kv[0]!).getStr?
    match kv[1]! with
    | Json.str s => pure (k, Approval.Gate.Val.str s)
    | _ => pure (k, Approval.Gate.Val.other)

def approvalEvent : Approval.Gate.Ev → Json
  | .approvalRequested _ _ => toJson ["approval_requested"]
  | .approvalResolved _ ok reason => Json.arr #[toJson "approval_resolved", toJson ok, toJson reason]
  | .toolCalled _ _ => toJson ["tool_called"]
  | .handlerRan _ _ => toJson ["handler"]
  | .toolCompleted _ => toJson ["tool_completed"]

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
  | "providers_classify_os" => Providers.Json.evalFn "providers_classify_os" j
  | "providers_post" => Providers.Json.evalFn "providers_post" j
  | "providers_stream" => Providers.Json.evalFn "providers_stream" j
  | "providers_classifier_calls" => Providers.Json.evalFn "providers_classifier_calls" j
  | "providers_headless" => Providers.Json.evalFn "providers_headless" j
  | "providers_registry" => Providers.Json.evalFn "providers_registry" j
  | "providers_load_inference" => Providers.Json.evalFn "providers_load_inference" j
  | "providers_capability" => Providers.Json.evalFn "providers_capability" j
  | "providers_setup_sites" => Providers.Json.evalFn "providers_setup_sites" j
  | "providers_reserved_output" => Providers.Json.evalFn "providers_reserved_output" j
  | "providers_setup" => Providers.Json.evalFn "providers_setup" j
  | "providers_discover" => Providers.Json.evalFn "providers_discover" j
  | "providers_resolve_prompt" => Providers.Json.evalFn "providers_resolve_prompt" j
  | "providers_prompt_sites" => Providers.Json.evalFn "providers_prompt_sites" j
  | "providers_merged" => Providers.Json.evalFn "providers_merged" j
  | "providers_tuning_sections" => Providers.Json.evalFn "providers_tuning_sections" j
  | "providers_deep_merge" => Providers.Json.evalFn "providers_deep_merge" j
  | "providers_overlay" => Providers.Json.evalFn "providers_overlay" j
  | "providers_bounds" => Providers.Json.evalFn "providers_bounds" j
  | "providers_validate_api_key" => Providers.SessionJson.evalFn "providers_validate_api_key" j
  | "providers_mask_key" => Providers.SessionJson.evalFn "providers_mask_key" j
  | "providers_table" => Providers.SessionJson.evalFn "providers_table" j
  | "providers_startup_key" => Providers.SessionJson.evalFn "providers_startup_key" j
  | "providers_startup_address" => Providers.SessionJson.evalFn "providers_startup_address" j
  | "providers_cloud_window" => Providers.SessionJson.evalFn "providers_cloud_window" j
  | "providers_published_context" => Providers.SessionJson.evalFn "providers_published_context" j
  | "providers_user_config_file" => Providers.SessionJson.evalFn "providers_user_config_file" j
  | "providers_settings" => Providers.SessionJson.evalFn "providers_settings" j
  | "providers_explicit_window" => Providers.SessionJson.evalFn "providers_explicit_window" j
  | "providers_recorded_address" => Providers.SessionJson.evalFn "providers_recorded_address" j
  | "providers_return_to_recorded" => Providers.SessionJson.evalFn "providers_return_to_recorded" j
  | "providers_key_check" => Providers.SessionJson.evalFn "providers_key_check" j
  | "providers_connection" => Providers.SessionJson.evalFn "providers_connection" j
  | "providers_turn_gate" => Providers.SessionJson.evalFn "providers_turn_gate" j
  | "providers_status" => Providers.SessionJson.evalFn "providers_status" j
  | "providers_tables" => Providers.SessionJson.evalFn "providers_tables" j
  | "approval_split_chain" =>
    return toJson ((Approval.splitChain (← getStr j "command").toList).map String.ofList)
  | "approval_without_output_shaping" =>
    return toJson (String.ofList (Approval.withoutOutputShaping (← getStr j "command").toList))
  | "approval_shlex_split" =>
    return match Approval.shlexSplit (← getStr j "text").toList with
      | some ws => toJson ws
      | none => Json.null
  | "approval_background_form" =>
    return match Approval.backgroundForm (← getStr j "command").toList with
      | some s => toJson (String.ofList s)
      | none => Json.null
  | "approval_offer_for" =>
    let r : Approval.Req := { tool := "run_command", command := some (← getStr j "command") }
    return match Approval.offerFor approvalUrl r with
      | .ok every => toJson (every.map (·.pattern))
      | .error _ => Json.null
  | "approval_allowance_for_rule" =>
    return match Approval.allowanceForRule approvalUrl "run_command" (← getStr j "pattern") with
      | .ok a => toJson a.pattern
      | .error _ => Json.null
  | "approval_standing_for" =>
    let r : Approval.Req := { tool := "run_command", command := some (← getStr j "command") }
    let held := (← getStrs j "allowed").map (fun p => ({ tool := "run_command", pattern := p } : Approval.Allow))
    return match Approval.standingFor approvalUrl r held with
      | some a => toJson a.pattern
      | none => Json.null
  | "approval_recheck_rule" =>
    return match Approval.recheckRule approvalUrl (← getStr j "tool") (← getStr j "pattern") with
      | .ok a => Json.mkObj [("tool", toJson a.tool), ("pattern", toJson a.pattern)]
      | .error _ => Json.null
  | "approval_summary" =>
    return match Approval.Gate.summary (← approvalArgs j) with
      | some s => toJson s
      | none => Json.null
  | "approval_denial_result" =>
    let d : Approval.Gate.Decision := ⟨false, ← getStr j "reason"⟩
    return toJson (String.ofList
      (Approval.Gate.denialResult (← getStr j "tool") (← getStr j "summary") d))
  | "approval_execute" =>
    let call : Approval.Gate.Call :=
      { name := ← getStr j "name", args := ← approvalArgs j,
        parseError := (j.getObjValAs? Bool "parse_error").toOption.getD false }
    let policy := Approval.Gate.Policy.resolve ((j.getObjValAs? Bool "require_edit").toOption.getD false)
    let g ← j.getObjVal? "gate"
    let gate : Option Approval.Gate.Gate ← match ← getStr g "kind" with
      | "none" => pure none
      | "decides" =>
        let d : Approval.Gate.Decision := ⟨← g.getObjValAs? Bool "approved", ← getStr g "reason"⟩
        pure (some fun _ => .decides d)
      | "raises" => let m ← getStr g "message"; pure (some fun _ => .raises m)
      | k => throw s!"unknown gate {k}"
    let (res, evs) := Approval.Gate.execute (← getStrs j "tools") policy gate call
    return Json.mkObj [("executed", toJson res.executed), ("approved", toJson res.approved),
      ("denial", match res.denial with
        | some s => if res.approved then Json.null else toJson (String.ofList s)
        | none => Json.null),
      ("events", toJson (evs.map approvalEvent))]
  | "approval_tui_decide" =>
    let r : Approval.Req := { tool := "run_command", command := some (← getStr j "command") }
    let (d, g, said) := Approval.Tui.decide approvalUrl {} r (← getStr j "answer")
    return Json.mkObj [("approved", toJson d.approved), ("reason", toJson d.reason),
      ("always", toJson (g.always.map (·.pattern))),
      ("note", toJson (match said with | .onceNote _ => true | _ => false))]
  | "approval_facts" =>
    return Json.mkObj [
      ("gated_set_sites", toJson (Approval.Facts.gatedSetSites.map (fun (m, ns) => [toJson m, toJson ns]))),
      ("adapter_gated_literals", toJson Approval.Facts.adapterGatedLiterals),
      ("offer_readers", toJson (Approval.Facts.offerReaders.map (fun (m, ns) => [toJson m, toJson ns]))),
      ("adapter_own_pattern_code", toJson Approval.Facts.adapterOwnPatternCode),
      ("yolo_assignments", toJson (Approval.Facts.yoloAssignments.map (fun (m, v) => [m, v]))),
      ("yolo_modules", toJson Approval.Facts.yoloModules),
      ("tui_allowance_file_uses", toJson Approval.Facts.tuiAllowanceFileUses),
      ("tools_lists_workspace", toJson Approval.Facts.toolsListsWorkspace),
      ("rule_writers", toJson (Approval.Facts.ruleWriters.map (fun (m, v) => [toJson m, toJson v])))]
  | "pipeline_parse" => Pipeline.JsonIO.evalFn "pipeline_parse" j
  | "pipeline_same_ids" => Pipeline.JsonIO.evalFn "pipeline_same_ids" j
  | "pipeline_scan" => Pipeline.JsonIO.evalFn "pipeline_scan" j
  | "pipeline_read" => Pipeline.JsonIO.evalFn "pipeline_read" j
  | "pipeline_path_tokens" => Pipeline.JsonIO.evalFn "pipeline_path_tokens" j
  | "pipeline_named_section" => Pipeline.JsonIO.evalFn "pipeline_named_section" j
  | "pipeline_run_changes" => Pipeline.JsonIO.evalFn "pipeline_run_changes" j
  | "pipeline_finished" => Pipeline.JsonIO.evalFn "pipeline_finished" j
  | "pipeline_note_commands" => Pipeline.JsonIO.evalFn "pipeline_note_commands" j
  | "pipeline_limits" => Pipeline.JsonIO.evalFn "pipeline_limits" j
  | "pipeline_from_dict" => Pipeline.JsonIO.evalFn "pipeline_from_dict" j
  | "pipeline_resolve_prompt" => Pipeline.JsonIO.evalFn "pipeline_resolve_prompt" j
  | "pipeline_facts" => Pipeline.JsonIO.evalFn "pipeline_facts" j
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
