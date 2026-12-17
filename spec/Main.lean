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
  | .unmetIds ids said => Json.mkObj [("unmet_ids", toJson ids), ("said", toJson said)]
  | .rejected => "rejected"
  | .noVerdictLine => "no_verdict_line"
  | .recheck ids reason => Json.mkObj [("recheck_ids", toJson ids), ("reason", toJson reason)]

def verdictJson (v : Verdict) : Json :=
  Json.mkObj [("passed", toJson v.passed), ("target", toJson (stageName v.target)),
    ("feedback", feedbackJson v.feedback), ("unmet", toJson v.unmet),
    ("overridden", toJson v.overridden), ("unchecked_only", toJson v.uncheckedOnly),
    ("reason", toJson v.reason)]

/-- A tool as the tests send it. -/
def toolOf (j : Json) : Except String Tools.ToolDef.ToolDef := do
  let name ← j.getObjValAs? String "name"
  let description ← j.getObjValAs? String "description"
  let parameters ← j.getObjVal? "parameters"
  let required ← j.getObjValAs? (Array String) "required"
  return Tools.ToolDef.ToolDef.mk name description parameters required.toList
    ((j.getObjValAs? String "handler").toOption.getD "") (j.getObjValAs? String "precheck").toOption

def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k

/-- A session record's `version` as `from_dict` meets it: `float` says the JSON number had a
fraction part in Python (`1.0`), which a JSON reader may write back without one. -/
def sessJVal (j : Json) : Except String Session.Store.JVal := do
  let isFloat := (j.getObjValAs? Bool "float").toOption.getD false
  match j.getObjVal? "v" with
  | .error _ => pure .missing
  | .ok Json.null => pure .null
  | .ok (Json.bool b) => pure (.bool b)
  | .ok (Json.str s) => pure (.str s)
  | .ok (Json.num n) =>
    let t : Int := n.mantissa.tdiv (10 ^ n.exponent : Nat)
    pure (if isFloat || n.exponent ≠ 0 then .float t else .int n.mantissa)
  | .ok _ => throw "unsupported version value"
def getStrs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList

/-- The differential tests only send `run_command` requests; URLs are never parsed. -/
def approvalUrl : Approval.Url := { hostOf := fun _ => none, hostOk := fun _ => false }

/-- `approvalUrl` with `commands_confined()` read from the request's `confined` (default true). -/
def approvalUrlFor (j : Json) : Approval.Url :=
  { approvalUrl with sandboxed := ((j.getObjValAs? Bool "confined").toOption).getD true }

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
def sessAt {α : Type} [FromJson α] (j : Json) (i : Nat) : Except String α := do
  fromJson? (← j.getArrVal? i)

def sessContent (v : Json) : Except String Session.Journal.Content :=
  match v with
  | Json.null => pure none
  | _ => do pure (some (← fromJson? (α := Array Nat) v).toList)

def sessContentJson : Session.Journal.Content → Json
  | none => Json.null
  | some b => toJson b

/-- A fingerprint: `null` unknown, `"absent"`, or the content it is the fingerprint of. -/
def sessPrintJson : Session.Journal.Print → Json
  | none => Json.null
  | some none => Json.str "absent"
  | some (some b) => toJson b

def sessPrint (v : Json) : Except String Session.Journal.Print :=
  match v with
  | Json.null => pure none
  | Json.str "absent" => pure (some none)
  | _ => do pure (some (some (← fromJson? (α := Array Nat) v).toList))

def sessChangeJson (c : Session.Journal.FileChange) : Json :=
  Json.arr #[toJson c.path, sessContentJson c.before, sessContentJson c.after,
    toJson c.restorable, toJson c.reason, toJson c.editedOutside,
    sessPrintJson c.beforePrint, sessPrintJson c.afterPrint, toJson c.kind]

def sessChange (c : Json) : Except String Session.Journal.FileChange := do
  pure { path := ← (sessAt (α := String) c 0), before := ← sessContent (← c.getArrVal? 1),
         after := ← sessContent (← c.getArrVal? 2), restorable := ← (sessAt (α := Bool) c 3),
         reason := ← (sessAt (α := String) c 4), editedOutside := ← (sessAt (α := Bool) c 5) }

/-- `"absent"`, `"present"`, or anything else for not known. -/
def sPrint (v : Json) : Session.Store.SPrint :=
  match v with
  | Json.str "absent" => .absent
  | Json.str "present" => .present
  | _ => .unknown

def sessFS (v : Json) : Except String Session.Journal.FS := do
  let o ← v.getObj?
  let entries ← o.toArray.toList.mapM fun ⟨k, x⟩ => do pure (k, ← sessContent x)
  pure fun p => (entries.lookup p).getD none

def sessFSJson (fs : Session.Journal.FS) (paths : List String) : Json :=
  Json.mkObj (paths.map fun p => (p, sessContentJson (fs p)))

def sessOptInt (j : Json) (k : String) : Except String (Option Int) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => do pure (some (← fromJson? (α := Int) v))

/-- An address `[name, parses, is_global]`. -/
def webAddr (a : Json) : Except String Web.Fetch.Addr := do
  pure ⟨← sessAt a 0, ← sessAt a 1, ← sessAt a 2⟩

/-- A DNS answer: `null` for `gaierror`, else a list of addresses. -/
def webAnswer (a : Json) : Except String (Option (List Web.Fetch.Addr)) :=
  match a with
  | Json.null => pure none
  | _ => do pure (some (← (← fromJson? (α := Array Json) a).toList.mapM webAddr))

def webEntry (e : Json) : Except String (String × Option (List Web.Fetch.Addr)) := do
  pure (← sessAt e 0, ← webAnswer (← e.getArrVal? 1))

def webResp (r : Json) : Except String Web.Fetch.Resp := do
  match ← sessAt (α := String) r 0 with
  | "page" => pure .page
  | "redirect" => pure (.redirect (← sessAt (α := String) r 1).toList)
  | "status" => pure (.status (← sessAt r 1))
  | _ => pure .down

def webRefusalJson : Option Web.Fetch.Refusal → Json
  | none => Json.null
  | some .notHttp => toJson ["not_http"]
  | some (.unresolved h) => toJson ["unresolved", h]
  | some (.nonPublic h) => toJson ["non_public", h]

def webOutJson : Web.Fetch.Out → Json
  | .refused r => Json.arr #[toJson "refused", webRefusalJson (some r)]
  | .blocked r => Json.arr #[toJson "blocked", webRefusalJson (some r)]
  | .connectRefused r => Json.arr #[toJson "connect_refused", webRefusalJson (some r)]
  | .httpError c => Json.arr #[toJson "http", toJson c]
  | .unreachable => toJson ["unreachable"]
  | .page => toJson ["page"]
  | .emptyQuery => toJson ["empty_query"]

def sandboxKindName : Tools.Sandbox.Kind → String
  | .ro => "ro" | .rw => "rw" | .tmpfs => "tmpfs" | .dev => "dev" | .proc => "proc"
  | .hide => "hide" | .overlay => "overlay"

def sandboxMountJson (m : Tools.Sandbox.Mount) : Json :=
  Json.mkObj [("kind", toJson (sandboxKindName m.kind)), ("path", toJson m.path)]

/-- `[[key, int], ...]` as an association list. -/
def settingsPairs (j : Json) (k : String) : Except String (List (String × Int)) := do
  let arr ← j.getObjValAs? (Array (Array Json)) k
  arr.toList.mapM fun kv => do return ((← (kv[0]!).getStr?), ← (kv[1]!).getInt?)

def settingsVal (j : Json) : Except String Providers.Settings.Val := do
  match ← j.getObjValAs? String "t" with
  | "num" =>
    let h ← j.getObjValAs? Int "h"
    let isInt ← j.getObjValAs? Bool "is_int"
    let whole ← j.getObjValAs? Bool "whole"
    let finite ← j.getObjValAs? Bool "finite"
    return .num h isInt whole finite
  | "str" =>
    let blank ← j.getObjValAs? Bool "blank"
    let notAscii ← j.getObjValAs? Bool "not_ascii"
    return .str blank notAscii
  | "bool" => return .bool
  | _ => return .other

def settingsSpec (j : Json) : Except String Providers.Settings.Spec := do
  let kind : Providers.Settings.Kind ← match ← j.getObjValAs? String "kind" with
    | "int" => pure .int | "float" => pure .float | _ => pure .str
  return { kind, minimum := ← j.getObjValAs? Int "minimum", fraction := ← j.getObjValAs? Bool "fraction" }

def refusalName : Providers.Settings.Refusal → String
  | .unknown => "unknown" | .notText => "not_text" | .notOneLine => "not_one_line"
  | .notNumber => "not_number" | .tooLarge => "too_large" | .notWhole => "not_whole"
  | .notFinite => "not_finite"
  | .belowMinimum => "below_minimum" | .aboveOne => "above_one"

def eval (j : Json) : Except String Json := do
  match ← getStr j "fn" with
  | "ratchet" =>
    let cur ← getStr j "current"
    let cur := match rawTier cur with | .known t => some t | .junk => none
    return toJson (tierName (ratchet cur (rawTier (← getStr j "proposed"))))
  | "derive_verdict" | "recheck" =>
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
    -- `recheck`: `_recheck` applied to the verdict `derive_verdict` returns.
    let v := if (← getStr j "fn") == "recheck" then Staged.recheck v else v
    return (verdictJson v).mergeObj (Json.mkObj [("describe", toJson v.describe)])
  | "stage_stop" =>
    -- `_StageStop`: whose stop it is, if any (`Staged.stageStop`).
    let c := Staged.stageStop (← j.getObjValAs? Bool "person") (← j.getObjValAs? Bool "expired")
    return toJson (match c with | some .person => "person" | some .budget => "time_budget" | none => "")
  | "staged_run" =>
    -- craft with Validate (`run Staged.craft`): one oracle step per stage, a failing pass
    -- sending the work back to Execute.
    let budget := (j.getObjValAs? Nat "budget").toOption
    let obs ← j.getObjValAs? (Array Json) "obs"
    let os ← obs.toList.mapM fun o => do
      return ({ duration := ← o.getObjValAs? Nat "duration",
                judged := ⟨← o.getObjValAs? Bool "passed", .execute, false⟩ } : Staged.Obs)
    let r := Staged.run Staged.craft { budget := budget } os {}
    let outcome := match r.1 with
      | .completed => "completed" | .cancelled => "cancelled"
      | .attemptsExhausted => "attempts_exhausted"
      | .timeBudgetExhausted => "time_budget_exhausted" | .outOfOracle => "out"
    return Json.mkObj [("outcome", toJson outcome), ("stages", toJson r.2.route.length)]
  | "staged_checks_run" =>
    -- craft with Validate: a step per stage; a Validate step passes, fails, or checks nothing
    -- (R1 unmet, reason "returns None"), and leaves the check scripts it wrote.
    let obs ← j.getObjValAs? (Array Json) "obs"
    let os ← obs.toList.mapM fun o => do
      match o.getObjValAs? Bool "passed" with
      | .error _ => return ({} : Staged.Obs)
      | .ok passed =>
        let unchecked ← o.getObjValAs? Bool "unchecked"
        return ({ judged := ⟨passed, .execute, unchecked⟩,
                  wrote := (← o.getObjValAs? (Array String) "wrote").toList,
                  unmet := if passed then [] else ["R1"],
                  reason := if unchecked then ["returns", "None"] else [] } : Staged.Obs)
    let r := Staged.run Staged.craft {} os {}
    let outcome := match r.1 with
      | .completed => "completed" | .cancelled => "cancelled"
      | .attemptsExhausted => "attempts_exhausted"
      | .timeBudgetExhausted => "time_budget_exhausted" | .outOfOracle => "out"
    let told : Option Feedback → Bool
      | some (.recheck _ (_ :: _)) => true
      | _ => false
    return Json.mkObj [("outcome", toJson outcome),
      ("stages", toJson (r.2.handed.map (stageName ·.stage))),
      ("validate", toJson ((r.2.handed.filter (·.stage == .validate)).map fun h =>
        Json.mkObj [("checks", toJson h.checks), ("told_reason", toJson (told h.feedback))]))]
  | "count" =>
    return toJson (Tools.pyCount (← getStr j "content").toList (← getStr j "old").toList)
  | "match_count" =>
    return toJson (Tools.matchCount (← getStr j "content").toList (← getStr j "old").toList)
  | "classify_ollama" =>
    return toJson (reprStr (Retry.classifyOllama (← j.getObjValAs? Nat "code") (← getStrs j "hints")))
  | "classify_openai" =>
    return toJson (reprStr (Retry.classifyOpenAI (← j.getObjValAs? Nat "code") (← getStrs j "hints")))
  | "unparsed_tool_call" => return toJson (Retry.unparsedToolCall (← getStrs j "hints"))
  | "self_check_cause" =>
    let b (k : String) := j.getObjValAs? Bool k
    let f : AgentLoop.SelfCheck.Facts :=
      ⟨← b "code_changed", ← b "unchecked", ← b "failed", ← b "satisfied", ← b "denied", ← b "gave_up"⟩
    return toJson ((AgentLoop.SelfCheck.cause f (← j.getObjValAs? Nat "rounds")
      (← j.getObjValAs? Nat "limit")).map AgentLoop.SelfCheck.Cause.name)
  | "self_check_limit" => return toJson AgentLoop.SelfCheck.maxRounds
  | "self_check_keeps_claim" =>
    return toJson (AgentLoop.SelfCheck.keepsClaim (← j.getObjValAs? Bool "unchecked")
      (← j.getObjValAs? Bool "failed"))
  | "offers_rewrite" =>
    let b (k : String) := j.getObjValAs? Bool k
    return toJson (AgentLoop.SelfCheck.offersRewrite (← b "requires_changes") (← b "write_failed")
      (← b "offered") (← b "can_write") (← b "stopped"))
  | "classify_in_stream" =>
    return toJson (reprStr (Retry.classifyInStream (← getStrs j "hints")))
  | "sandbox_mount_table" =>
    let paths (k : String) : Except String (List (List String)) := do
      let a ← j.getObjValAs? (Array (Array String)) k
      pure (a.toList.map Array.toList)
    let root := (← j.getObjValAs? (Array String) "root").toList
    let t := Tools.Sandbox.mountTable root (← paths "homes") (← paths "tools") (← paths "caches")
      (← paths "run_keep") (← paths "shown") (← paths "pinned") (← paths "protected") (← paths "hidden")
    return toJson (t.map sandboxMountJson)
  | "sandbox_resolve" =>
    let entries ← j.getObjValAs? (Array Json) "table"
    let t ← entries.toList.mapM fun e => do
      let kind ← match ← e.getObjValAs? String "kind" with
        | "ro" => pure Tools.Sandbox.Kind.ro | "rw" => pure .rw | "tmpfs" => pure .tmpfs
        | "dev" => pure .dev | "proc" => pure .proc | "hide" => pure .hide
        | "overlay" => pure .overlay | other => throw s!"unknown kind {other}"
      pure ({ kind, path := (← e.getObjValAs? (Array String) "path").toList } : Tools.Sandbox.Mount)
    let p := (← j.getObjValAs? (Array String) "path").toList
    return match Tools.Sandbox.resolveMount t p with
      | some m => sandboxMountJson m
      | none => Json.null
  | "context_reserved_output" => Context.Json.evalFn "context_reserved_output" j
  | "context_message_budget" => Context.Json.evalFn "context_message_budget" j
  | "context_max_output" => Context.Json.evalFn "context_max_output" j
  | "context_estimate" => Context.Json.evalFn "context_estimate" j
  | "context_looks_truncated" => Context.Json.evalFn "context_looks_truncated" j
  | "context_loaded_entry" => Context.Json.evalFn "context_loaded_entry" j
  | "context_to_model_info" => Context.Json.evalFn "context_to_model_info" j
  | "context_advise" => Context.Json.evalFn "context_advise" j
  | "context_window_choices" => Context.Json.evalFn "context_window_choices" j
  | "context_fit" => Context.Json.evalFn "context_fit" j
  | "context_capability_warnings" => Context.Json.evalFn "context_capability_warnings" j
  | "context_doctor" => Context.Json.evalFn "context_doctor" j
  | "context_serves" => Context.Json.evalFn "context_serves" j
  | "context_adopt" => Context.Json.evalFn "context_adopt" j
  | "context_request" => Context.Json.evalFn "context_request" j
  | "context_set_window" => Context.Json.evalFn "context_set_window" j
  | "context_match_loaded" => Context.Json.evalFn "context_match_loaded" j
  | "context_save_workspace" => Context.Json.evalFn "context_save_workspace" j
  | "context_facts" => Context.Json.evalFn "context_facts" j
  | "cheap_fit_noticed" => Context.CheapJson.evalFn "cheap_fit_noticed" j
  | "cheap_record_turns" => Context.CheapJson.evalFn "cheap_record_turns" j
  | "cheap_wait" => Context.CheapJson.evalFn "cheap_wait" j
  | "cheap_cells" => Context.CheapJson.evalFn "cheap_cells" j
  | "cheap_clip" => Context.CheapJson.evalFn "cheap_clip" j
  | "cheap_reason_row" => Context.CheapJson.evalFn "cheap_reason_row" j
  | "cheap_malformed" => Context.CheapJson.evalFn "cheap_malformed" j
  | "agentloop_iterate" => AgentLoop.Json.iterate j
  | "agentloop_filter" => AgentLoop.Json.filter j
  | "agentloop_reasoning_of" => AgentLoop.Json.reasoningOf j
  | "agentloop_to_message" => AgentLoop.Json.toMessage j
  | "agentloop_stream_calls" => AgentLoop.Json.streamCalls j
  | "agentloop_normalise_calls" => AgentLoop.Json.normaliseCalls j
  | "agentloop_effort_field" => AgentLoop.Json.effortField j
  | "agentloop_record_attempts" => AgentLoop.Json.recordAttempts j
  | "agentloop_session_record" => AgentLoop.Json.sessionRecord j
  | "agentloop_promote" => AgentLoop.Json.promoteTurns j
  | "agentloop_session_record_interrupted" => AgentLoop.Json.sessionRecordInterrupted j
  | "agentloop_promote_interrupted" => AgentLoop.Json.promoteInterruptedJ j
  | "agentloop_put" => AgentLoop.Json.put j
  | "agentloop_commands_body" => AgentLoop.Json.commandsBody j
  | "agentloop_fenced" => AgentLoop.Json.fenced j
  | "agentloop_split_prompt" => AgentLoop.Json.splitPrompt j
  | "agentloop_with_stage_rules" => AgentLoop.Json.withStageRules j
  | "agentloop_classifier_read" => AgentLoop.Json.classifierRead j
  | "agentloop_stream_round" => AgentLoop.Json.streamRound j
  | "agentloop_openai_stream" => AgentLoop.Json.openaiStreamJ j
  | "agentloop_final_answer" => AgentLoop.Json.finalAnswer j
  | "agentloop_facts" => AgentLoop.Json.facts j
  | "tools_edit_file" => Tools.Diff.eval "tools_edit_file" j
  | "tools_no_change_message" => Tools.Diff.eval "tools_no_change_message" j
  | "tools_remove_scratch" =>
    let entries ← j.getObjValAs? (Array (Array String)) "entries"
    let fs : Tools.Scratch.Top := entries.toList.map fun e =>
      let name := e.getD 0 ""
      match e.getD 1 "" with
      | "dir" => (name, .dir)
      | "link" => (name, .link (e.getD 2 ""))
      | _ => (name, .file)
    return toJson ((Tools.Scratch.removeScratch fs).map (·.1))
  | "tools_preview" => Tools.Diff.eval "tools_preview" j
  | "tools_floor_cap" => Tools.Diff.eval "tools_floor_cap" j
  | "tools_safe_name" => Tools.Diff.eval "tools_safe_name" j
  | "tools_rotate" => Tools.Diff.eval "tools_rotate" j
  | "tools_is_error_result" => Tools.Diff.eval "tools_is_error_result" j
  | "tools_failed_writes" => Tools.Diff.eval "tools_failed_writes" j
  | "tools_counts_as_change" => Tools.Diff.eval "tools_counts_as_change" j
  | "tools_child_env" => Tools.Diff.eval "tools_child_env" j
  | "tools_git_env" => Tools.Diff.eval "tools_git_env" j
  | "git_reading_env" => Tools.Diff.eval "git_reading_env" j
  | "git_harden" => Tools.Diff.eval "git_harden" j
  | "git_carried" => Tools.Diff.eval "git_carried" j
  | "git_read_carried" => Tools.Diff.eval "git_read_carried" j
  | "git_bare_checked" => Tools.Diff.eval "git_bare_checked" j
  | "git_bare_at" => Tools.Diff.eval "git_bare_at" j
  | "git_listing" => Tools.Diff.eval "git_listing" j
  | "git_inside" => Tools.Diff.eval "git_inside" j
  | "git_workspace_config" => Tools.Diff.eval "git_workspace_config" j
  | "git_program" => Tools.Diff.eval "git_program" j
  | "git_invoke" => Tools.Diff.eval "git_invoke" j
  | "git_refusal" => Tools.Diff.eval "git_refusal" j
  | "tools_git_request" => Tools.Diff.eval "tools_git_request" j
  | "tools_dispatch" => Tools.Diff.eval "tools_dispatch" j
  | "tools_pattern_escapes" => Tools.Diff.eval "tools_pattern_escapes" j
  | "tools_git_translate" => Tools.Diff.eval "tools_git_translate" j
  | "tools_matches_name" => Tools.Diff.eval "tools_matches_name" j
  | "tools_facts" => Tools.Diff.eval "tools_facts" j
  | "text_tool_call" =>
    let known := (← j.getObjValAs? (Array String) "known").toList
    return match Tools.TextCall.parse (fun n => known.contains (String.ofList n))
        (← j.getObjValAs? String "content").toList with
      | none => Json.null
      | some (name, args) => Json.mkObj [("name", toJson (String.ofList name)),
          ("arguments", toJson (args.map fun kv => [String.ofList kv.1, String.ofList kv.2]))]
  | "service_quote" => return toJson (Dashboard.Service.quote (← j.getObjValAs? String "arg"))
  | "service_unit" =>
    return toJson (Dashboard.Service.renderUnit (← j.getObjValAs? String "python")
      (← j.getObjValAs? String "workspace") (← j.getObjValAs? Nat "port")
      (← j.getObjValAs? String "host") (← j.getObjValAs? String "pythonpath"))
  | "service_unit_path" =>
    return toJson (Dashboard.Service.unitPath (j.getObjValAs? String "xdg").toOption
      (← j.getObjValAs? String "home"))
  | "errors_make" =>
    let msg ← j.getObjValAs? String "message"
    let opt (k : String) : Option String := (j.getObjValAs? String k).toOption
    match ← j.getObjValAs? String "kind" with
    | "stage" =>
      let st ← j.getObjValAs? String "stage"
      let e := match (j.getObjValAs? Bool "recoverable").toOption with
        | some r => Errors.StageError.make st msg r
        | none => Errors.StageError.make st msg
      return Json.mkObj [("text", toJson e.text), ("stage", toJson e.stage),
        ("detail", toJson e.detail), ("recoverable", toJson e.recoverable)]
    | "bound" =>
      let e := match opt "stage", (j.getObjValAs? Nat "iterations").toOption with
        | some st, some n => Errors.BoundExhausted.make msg st n
        | some st, none => Errors.BoundExhausted.make msg st
        | none, some n => Errors.BoundExhausted.make msg (iterations := n)
        | none, none => Errors.BoundExhausted.make msg
      return Json.mkObj [("text", toJson e.text), ("stage", toJson e.stage),
        ("iterations", toJson e.iterations)]
    | "cancelled" =>
      let e := match opt "stage", opt "reason" with
        | some st, some r => Errors.Cancelled.make msg st r
        | some st, none => Errors.Cancelled.make msg st
        | none, some r => Errors.Cancelled.make msg (reason := r)
        | none, none => Errors.Cancelled.make msg
      return Json.mkObj [("text", toJson e.text), ("stage", toJson e.stage),
        ("reason", toJson e.reason)]
    | _ =>
      let e := match opt "reason" with
        | some r => AgentLoop.Malformed.MalformedError.make msg r
        | none => AgentLoop.Malformed.MalformedError.make msg
      return Json.mkObj [("text", toJson e.message), ("reason", toJson e.reason)]
  | "followups_path" =>
    let p ← j.getObjValAs? String "path"
    return Json.mkObj [("name", toJson (Session.FollowUps.nameOf p)),
      ("is_test", toJson (Session.FollowUps.isTestPath p)),
      ("is_code", toJson (Session.FollowUps.isCodePath p))]
  | "followups_answer" =>
    let a ← j.getObjValAs? String "answer"
    return Json.mkObj [("proposes", toJson (Session.FollowUps.proposesAChange a)),
      ("mentioned", toJson (Session.FollowUps.mentionedPaths a))]
  | "followups_code_suffixes" => return toJson Session.FollowUps.codeSuffixes
  | "notify_raises" =>
    let perm : Dashboard.Notify.Permission := match ← j.getObjValAs? String "perm" with
      | "granted" => .granted | "denied" => .denied | _ => .default
    let b (k : String) : Except String Bool := j.getObjValAs? Bool k
    return toJson (Dashboard.Notify.raises (← b "supported") (← b "wanted") perm (← b "hidden")
      (← b "focused_here") (← b "always") (← b "has_focus"))
  | "notify_title" =>
    let n := Dashboard.Notify.waitingCount (← j.getObjValAs? Nat "approvals")
      (← j.getObjValAs? Nat "held") (← j.getObjValAs? Nat "plans")
    return toJson (Dashboard.Notify.titleFor n)
  | "notify_facts" =>
    return Json.mkObj [
      ("frames", toJson (Dashboard.Notify.notifyFrames.map fun (n, u, a) => (n, u, a))),
      ("routes", toJson Dashboard.Notify.apiRoutes),
      ("network", toJson Dashboard.Notify.notifyNetworkCalls)]
  | "usage_meter" =>
    let rs ← (← j.getObjValAs? (Array (Array Nat)) "rounds").toList.mapM fun r =>
      return ({ prompt := r.getD 0 0, estimated := r.getD 1 0 } : Dashboard.Usage.Round)
    return toJson (Dashboard.Usage.meterAfterTurn rs (← j.getObjValAs? Nat "turn_prompt")
      (← j.getObjValAs? Nat "prev"))
  | "usage_panel" =>
    let b (k : String) : Except String Bool := j.getObjValAs? Bool k
    return Json.mkObj [
      ("detail", toJson (Dashboard.Usage.showsRunDetail (← b "present") (← b "stored")
        (← b "loaded") (← j.getObjValAs? Nat "rounds"))),
      ("bars", toJson (Dashboard.Usage.turnBars (← j.getObjValAs? (List Nat) "totals")))]
  | "usage_inline_styles" => return toJson Dashboard.Usage.inlineStyleScripts
  | "palette_ask_rows" =>
    let rows := Dashboard.Palette.askRows (← j.getObjValAs? String "subject")
      (← j.getObjValAs? Bool "allow")
    return toJson (rows.map fun
      | .runOnce => "once" | .alwaysAllow => "session" | .readFull => "look" | .deny => "deny")
  | "palette_plan_rows" =>
    return toJson (Dashboard.Palette.planRows (← j.getObjValAs? Bool "on_screen")
      (← j.getObjValAs? Nat "elsewhere"))
  | "palette_default_row" =>
    let rows ← (← j.getObjValAs? (Array (Array Bool)) "rows").toList.mapM fun r =>
      return (r.getD 0 false, r.getD 1 false)
    return toJson (Dashboard.Palette.defaultRow rows (← j.getObjValAs? Bool "typed"))
  | "palette_remember" =>
    let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM fun st => do
      return ((← st.getObjValAs? String "id"), (← st.getObjValAs? Bool "remember"))
    return toJson (steps.foldl (fun r (id, b) => Dashboard.Palette.remember r id b) [])
  | "palette_this_run" =>
    let running ← j.getObjValAs? Bool "running"
    let changed ← j.getObjValAs? Nat "changed"
    let edits ← j.getObjValAs? Nat "edits"
    return Json.mkObj [("diff", toJson (Dashboard.Palette.diffUnavailable running changed edits)),
      ("undo", toJson (Dashboard.Palette.undoUnavailable running changed edits))]
  | "palette_calls" =>
    let pair (x : String × String) : Json := Json.arr #[toJson x.1, toJson x.2]
    return Json.mkObj [("calls", Json.arr (Dashboard.Palette.paletteCalls.map pair).toArray),
      ("controls", Json.arr (Dashboard.Palette.pageControls.map pair).toArray)]
  | "records_facts" =>
    return Json.mkObj [("supersessions", toJson (Records.supersessions.map fun (x, y, b) =>
        Json.arr #[toJson x, toJson y, toJson b])), ("misnamed", toJson Records.misnamed),
      ("bad_titles", toJson Records.badTitles), ("missing_metadata", toJson Records.missingMetadata),
      ("bad_statuses", toJson Records.badStatuses),
      ("required_sections", toJson Records.requiredSections),
      ("missing_sections", toJson Records.missingSections)]
  | "discovery_runtime" =>
    let ms ← (← j.getObjValAs? (Array Json) "models").toList.mapM fun m => do
      let a ← m.getArr?
      return ((← (a.getD 0 Json.null).getStr?), (a.getD 1 Json.null).getNat?.toOption)
    let provider ← j.getObjValAs? String "provider"
    let baseUrl ← j.getObjValAs? String "base_url"
    let reachable ← j.getObjValAs? Bool "reachable"
    let r : Providers.Config.DetectedRuntime :=
      { provider := provider, baseUrl := baseUrl, reachable := reachable, models := ms }
    let ask ← j.getObjValAs? String "ask"
    return Json.mkObj [("has_models", toJson r.hasModels), ("usable", toJson r.usable),
      ("model", match r.model ask with
        | some (n, c) => Json.arr #[toJson n, toJson c] | none => Json.null),
      ("settings", match r.settings ask with
        | .ok st => Json.arr #[toJson st.baseUrl, toJson st.model, toJson st.provider,
            toJson st.contextLimit]
        | .error e => Json.mkObj [("error", toJson e)]),
      ("summary", toJson r.summary)]
  | "browse_list" =>
    let fs ← (← j.getObjValAs? (Array Json) "files").toList.mapM fun f => do
      return ({ parts := ← f.getObjValAs? (List String) "parts",
                inside := ← f.getObjValAs? Bool "inside", stats := ← f.getObjValAs? Bool "stats" } :
        Dashboard.Facts.WalkedFile)
    let (ps, stopped) := Dashboard.Facts.listWorkspace fs
    return Json.mkObj [("paths", toJson (ps.map ("/".intercalate ·))), ("stopped", toJson stopped)]
  | "browse_read" =>
    let r : Dashboard.Facts.Resolved := match (j.getObjValAs? (List String) "parts").toOption with
      | none => .escapes
      | some ps => .inside ps ((j.getObjValAs? Bool "is_file").toOption.getD false)
    match Dashboard.Facts.readFile r with
    | .error code => return Json.mkObj [("status", toJson code)]
    | .ok ps =>
      let sh := Dashboard.Facts.show_ (← j.getObjValAs? Nat "size") (← j.getObjValAs? (List Nat) "data")
      return Json.mkObj [("status", toJson 200), ("path", toJson ("/".intercalate ps)),
        ("text", toJson sh.text), ("binary", toJson sh.binary), ("truncated", toJson sh.truncated)]
  | "browse_file_text_keys" => return toJson Dashboard.Facts.fileTextKeys
  | "tuning_doc" =>
    let ov : Providers.Config.Override := match ← j.getObjValAs? String "doc" with
      | "absent" => .absent | "mapping" => .mapping [] | _ => .notMapping
    return toJson (Providers.Config.fromMappingDoc ov).isSome
  | "tuning_unknown_tiers" =>
    return toJson (Providers.Config.unknownTiers Providers.Config.tierNames
      (← j.getObjValAs? (List String) "given"))
  | "tuning_usable_floor" =>
    return toJson (Session.Limits.usableFloor (← j.getObjValAs? Int "min_usable"))
  | "settings_ops" =>
    let sj (st : Except String Providers.Config.InferenceSettings) : Json := match st with
      | .ok v => Json.mkObj [("base_url", toJson v.baseUrl), ("model", toJson v.model),
          ("api_key", toJson v.apiKey), ("provider", toJson v.provider),
          ("context_limit", toJson v.contextLimit)]
      | .error e => Json.mkObj [("error", toJson e)]
    let raw : Providers.Config.InferenceSettings := {
      baseUrl := ← j.getObjValAs? String "base_url", model := ← j.getObjValAs? String "model",
      apiKey := ← j.getObjValAs? String "api_key", provider := ← j.getObjValAs? String "provider",
      contextLimit := (j.getObjValAs? Nat "context_limit").toOption }
    let newModel ← j.getObjValAs? String "new_model"
    let newLimit := (j.getObjValAs? Nat "new_limit").toOption
    let init := raw.init
    return Json.mkObj [("init", sj init),
      ("require", sj (init.bind (·.requireModel))),
      ("with_model", sj (init.bind (·.withModel newModel))),
      ("with_limit", sj (init.bind (·.withContextLimit newLimit)))]
  | "settings_same_address" =>
    return toJson (Providers.Session.sameAddress (← j.getObjValAs? String "left")
      (← j.getObjValAs? String "right"))
  | "tier_str" =>
    let s ← j.getObjValAs? String "value"
    return Json.mkObj [("is_tier", toJson (Pipeline.Facts.isTierStr s)),
      ("normalised", toJson (Pipeline.Facts.normaliseTierStr s)),
      ("described", toJson (Pipeline.Facts.describeTier s))]
  | "tier_specs" =>
    return toJson (Pipeline.Facts.tierNamesStr.map fun n =>
      Json.mkObj [("name", toJson n), ("rank", toJson (Pipeline.Facts.tierSpecRank n)),
        ("multi", toJson (Pipeline.Facts.tierSpecMultiStage n))])
  | "run_longest_backticks" =>
    return toJson (Pipeline.Inputs.longestBacktickRun (← j.getObjValAs? String "text").toList)
  | "run_one_line" =>
    let bad := (← j.getObjValAs? String "unprintable").toList
    return toJson (String.ofList
      (Pipeline.Inputs.oneLine (fun c => !bad.contains c) (← j.getObjValAs? String "path").toList))
  | "advice_dict_keys" => return toJson Context.Advice.adviceDictKeys
  | "choice_dict_keys" => return toJson Context.Advice.choiceDictKeys
  | "tool_schema" => return (← toolOf (← j.getObjVal? "tool")).schema
  | "tools_schema" =>
    return Tools.ToolDef.toolsSchema (← (← j.getObjValAs? (Array Json) "tools").toList.mapM toolOf)
  | "tool_clone" =>
    let t ← toolOf (← j.getObjVal? "tool")
    let r ← match j.getObjVal? "replacement" with
      | .ok Json.null | .error _ => pure none
      | .ok r => do
        let h ← r.getObjValAs? String "handler"
        let k ← r.getObjValAs? Bool "class_has_precheck"
        pure (some (Tools.ToolDef.Replacement.mk h k (r.getObjValAs? String "precheck").toOption))
    let c := t.clone r
    return Json.mkObj [("handler", toJson c.handler), ("precheck", toJson c.precheck),
      ("schema", c.schema)]
  | "tool_call" =>
    let t ← toolOf (← j.getObjVal? "tool")
    return toJson (t.call (fun h (_ : Unit) => h) ())
  | "dr051_keep_checks" =>
    let es ← (← j.getObjValAs? (Array Json) "entries").toList.mapM fun e => do
      return ({ name := ← e.getObjValAs? String "name", link := ← e.getObjValAs? Bool "link",
                file := ← e.getObjValAs? Bool "file", size := ← e.getObjValAs? Nat "size" } :
        DR.DR_051.Entry)
    return toJson (DR.DR_051.keepChecks (← j.getObjValAs? Bool "scratch_link")
      (← j.getObjValAs? Bool "is_dir") es ((← j.getObjValAs? (Array String) "kept").toList))
  | "dr_facts" =>
    return Json.mkObj [("choose_tier_callers", toJson DR.DR_049.chooseTierCallers),
      ("bounded_for_every_tool", toJson DR.DR_011.boundedForEveryTool),
      ("returns_before_bounding", toJson DR.DR_011.returnsBeforeBounding),
      ("longest_tool_name", toJson DR.DR_011.longestToolName),
      ("package_edges", toJson (DR.DR_002.packageEdges.map fun e => [e.1, e.2])),
      ("private_reaches", toJson DR.DR_002.privateReaches),
      ("batch_edit_tools", toJson DR.DR_007.batchEditTools),
      ("spark_counting_tools", toJson DR.DR_003.sparkCountingTools),
      ("track_changes_callers", toJson DR.DR_024.trackChangesCallers),
      ("named_files_heading", toJson DR.DR_069.heading),
      ("write_file_steers_to_edit", toJson DR.DR_007.writeFileSteersToEdit),
      ("counter_mentions", toJson DR.DR_065.counterMentions),
      ("edition_flags", toJson DR.DR_013.editionFlags),
      ("gui_in_public_tree", toJson DR.DR_013.guiInPublicTree),
      ("default_safety", toJson [DR.DR_010.defaultSafety.1, DR.DR_010.defaultSafety.2]),
      ("accepts_factor", toJson ([0, 50, 99, 100, 101, 110, 250].map fun n =>
        DR.DR_010.acceptsFactor n 100))]
  | "dr006_facts" =>
    return Json.mkObj [("vendor_imports", toJson DR.DR_006.vendorImports),
      ("provider_models", toJson (DR.DR_006.providerModels.map fun pm => [pm.1, pm.2])),
      ("quirk_leaks", toJson DR.DR_006.quirkLeaks),
      ("any_endpoint", toJson [toJson DR.DR_006.anyEndpointProvider.1,
        toJson DR.DR_006.anyEndpointProvider.2.1, toJson DR.DR_006.anyEndpointProvider.2.2])]
  | "sandbox_decide" => Tools.Diff.eval "sandbox_decide" j
  | "sandbox_choose" => Tools.Diff.eval "sandbox_choose" j
  | "slips_wait_seconds" => Tools.SlipsJson.evalFn "slips_wait_seconds" j
  | "ollama_post" => Providers.OllamaJson.evalFn "ollama_post" j
  | "ollama_stream" => Providers.OllamaJson.evalFn "ollama_stream" j
  | "ollama_loaded_window" => Providers.OllamaJson.evalFn "ollama_loaded_window" j
  | "slips_look" => Tools.SlipsJson.evalFn "slips_look" j
  | "slips_ends_at" => Tools.SlipsJson.evalFn "slips_ends_at" j
  | "slips_effective_limit" => Tools.SlipsJson.evalFn "slips_effective_limit" j
  | "slips_keep_ledger" => Tools.SlipsJson.evalFn "slips_keep_ledger" j
  | "slips_recorded" => Tools.SlipsJson.evalFn "slips_recorded" j
  | "slips_decodes" => Tools.SlipsJson.evalFn "slips_decodes" j
  | "slips_located" => Tools.SlipsJson.evalFn "slips_located" j
  | "slips_bare_status" => Tools.SlipsJson.evalFn "slips_bare_status" j
  | "slips_asks_no_changes" => Tools.SlipsJson.evalFn "slips_asks_no_changes" j
  | "slips_named" => Tools.SlipsJson.evalFn "slips_named" j
  | "slips_tool_typed" => Tools.SlipsJson.evalFn "slips_tool_typed" j
  | "slips_runs_in" => Tools.SlipsJson.evalFn "slips_runs_in" j
  | "slips_changes_files" => Tools.SlipsJson.evalFn "slips_changes_files" j
  | "readonly_refusal" =>
    return toJson (Tools.ReadOnly.refusal (← getStr j "command").toList)
  | "readonly_segments" =>
    return match Tools.ReadOnly.segments (← getStr j "command").toList with
      | .ok segs => Json.mkObj [("segments", toJson segs)]
      | .error why => Json.mkObj [("refused", toJson why)]
  | "readonly_message" =>
    return toJson (Tools.ReadOnly.message (← getStr j "stage") (← getStr j "why"))
  | "readonly_not_posix" =>
    return toJson (Tools.ReadOnly.notPosixMessage (← getStr j "stage") (← getStr j "after"))
  | "readonly_runs" =>
    return toJson (Tools.ReadOnly.runs (← j.getObjValAs? Bool "posix") (← getStr j "command").toList)
  | "readonly_facts" =>
    return Json.mkObj [
      ("programs", toJson Tools.ReadOnly.programs),
      ("git", toJson Tools.ReadOnly.gitSubcommands),
      ("find_writes", toJson Tools.ReadOnly.findWrites),
      ("options", toJson (Tools.ReadOnly.programs.map fun p =>
        (p, Tools.ReadOnly.optionsThatWrite p))),
      ("short", toJson (Tools.ReadOnly.programs.map fun p =>
        (p, String.ofList (Tools.ReadOnly.shortThatWrite p)))),
      ("refused_chars", toJson (Tools.ReadOnly.refusedChars.map fun c =>
        (String.singleton c, (Tools.ReadOnly.unquotedRefused c).getD "")))]
  | "slips_reading_refusal" => Tools.SlipsJson.evalFn "slips_reading_refusal" j
  | "slips_warns" => Tools.SlipsJson.evalFn "slips_warns" j
  | "slips_problem" => Tools.SlipsJson.evalFn "slips_problem" j
  | "slips_escape" => Tools.SlipsJson.evalFn "slips_escape" j
  | "slips_note_facts" => Tools.SlipsJson.evalFn "slips_note_facts" j
  | "pipeline_craft_workflow" => Pipeline.JsonIO.evalFn "pipeline_craft_workflow" j
  | "pipeline_as_on_disk" => Pipeline.JsonIO.evalFn "pipeline_as_on_disk" j
  | "pipeline_forge_workflow" => Pipeline.JsonIO.evalFn "pipeline_forge_workflow" j
  | "pipeline_format_prompt" => Pipeline.JsonIO.evalFn "pipeline_format_prompt" j
  | "terminal_strip_escapes" =>
    return toJson (String.ofList (Terminal.Keys.stripEscapes (← j.getObjValAs? String "text").toList))
  | "tools_catalog_subset" =>
    let builtin ← (j.getObjValAs? (Array String) "builtin").map Array.toList
    let names ← (j.getObjValAs? (Array String) "names").map Array.toList
    return match Tools.Stages.catalogSubset builtin names with
      | .ok ns => Json.mkObj [("names", toJson ns)]
      | .error e => Json.mkObj [("error", toJson e)]
  | "slips_write_checked" => Tools.SlipsJson.evalFn "slips_write_checked" j
  | "slips_suggestions" => Tools.SlipsJson.evalFn "slips_suggestions" j
  | "slips_facts" => Tools.SlipsJson.evalFn "slips_facts" j
  | "small_refuse" => SmallModels.Json.eval "small_refuse" j
  | "small_split_heredocs" => SmallModels.Json.eval "small_split_heredocs" j
  | "small_mask_globs" => SmallModels.Json.eval "small_mask_globs" j
  | "small_refuse_command" => SmallModels.Json.eval "small_refuse_command" j
  | "small_ws_resolve" => SmallModels.Json.eval "small_ws_resolve" j
  | "small_stops_at" => SmallModels.Json.eval "small_stops_at" j
  | "small_new_evidence" => SmallModels.Json.eval "small_new_evidence" j
  | "small_facts" => SmallModels.Json.eval "small_facts" j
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
  | "dashboard_unreadable_saves" => Dashboard.Json.evalFn "dashboard_unreadable_saves" j
  | "dashboard_replay" => Dashboard.Json.evalFn "dashboard_replay" j
  | "dashboard_output" => Dashboard.Json.evalFn "dashboard_output" j
  | "dashboard_preview" => Dashboard.Json.evalFn "dashboard_preview" j
  | "dashboard_request_title" => Dashboard.Json.evalFn "dashboard_request_title" j
  | "providers_classify_os" => Providers.Json.evalFn "providers_classify_os" j
  | "providers_post" => Providers.Json.evalFn "providers_post" j
  | "providers_stream" => Providers.Json.evalFn "providers_stream" j
  | "providers_stream_request" => Providers.Json.evalFn "providers_stream_request" j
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
  | "settings_get" =>
    let given : Option Int := match j.getObjValAs? Int "given" with | .ok g => some g | .error _ => none
    return toJson (Providers.Settings.setting (← settingsPairs j "values") (← getStr j "key")
      (← j.getObjValAs? Int "default") given)
  | "settings_check" =>
    let arr ← j.getObjValAs? (Array (Array Json)) "specs"
    let specs ← arr.toList.mapM fun kv => do return ((← (kv[0]!).getStr?), ← settingsSpec (kv[1]!))
    return toJson ((Providers.Settings.checkSetting specs (← getStr j "key")
      (← settingsVal (← j.getObjVal? "value"))).map refusalName)
  | "settings_read" =>
    let caps ← settingsPairs j "caps"
    let arr ← j.getObjValAs? (Array (Array Json)) "workspace"
    let ws ← arr.toList.mapM fun kv => do
      let v : Option Int := match (kv[1]!).getInt? with | .ok i => some i | .error _ => none
      return ((← (kv[0]!).getStr?), v)
    let r := Providers.Settings.readSettings
      (fun k v => match caps.lookup k with | some c => decide (v ≤ c) | none => false)
      (← settingsPairs j "own") ws
    return Json.mkObj [("values", toJson (r.values.map fun (k, v) => (k, v))),
      ("decided", toJson (r.decided.map fun (k, v) => (k, v))), ("warnings", toJson r.warnings)]
  | "providers_cloud_window" => Providers.SessionJson.evalFn "providers_cloud_window" j
  | "providers_published_context" => Providers.SessionJson.evalFn "providers_published_context" j
  | "providers_user_config_file" => Providers.SessionJson.evalFn "providers_user_config_file" j
  | "providers_settings" => Providers.SessionJson.evalFn "providers_settings" j
  | "providers_explicit_window" => Providers.SessionJson.evalFn "providers_explicit_window" j
  | "providers_recorded_address" => Providers.SessionJson.evalFn "providers_recorded_address" j
  | "providers_return_to_recorded" => Providers.SessionJson.evalFn "providers_return_to_recorded" j
  | "providers_key_check" => Providers.SessionJson.evalFn "providers_key_check" j
  | "providers_connection" => Providers.SessionJson.evalFn "providers_connection" j
  | "providers_allowed_key" => Providers.SessionJson.evalFn "providers_allowed_key" j
  | "providers_key_from_elsewhere" =>
    Providers.SessionJson.evalFn "providers_key_from_elsewhere" j
  | "providers_startup_elsewhere" =>
    Providers.SessionJson.evalFn "providers_startup_elsewhere" j
  | "providers_turn_gate" => Providers.SessionJson.evalFn "providers_turn_gate" j
  | "providers_status" => Providers.SessionJson.evalFn "providers_status" j
  | "providers_tables" => Providers.SessionJson.evalFn "providers_tables" j
  | "approval_normalise" =>
    return toJson (String.ofList (Allowance.normalise (← getStr j "command").toList))
  | "approval_contexts" =>
    let r := Allowance.contexts (← getStr j "command").toList
    return Json.mkObj [("contexts", toJson (r.1.map fun
        | .plain => "" | .squote => "'" | .dquote => "\"" | .comment => "#")),
      ("open", toJson r.2)]
  | "approval_once_reason" =>
    return match Allowance.onceReason (← getStr j "command").toList with
      | some (.expands c) => Json.mkObj [("kind", "expands"), ("char", toJson c.toString)]
      | some (.paren c) => Json.mkObj [("kind", "paren"), ("char", toJson c.toString)]
      | some (.doubled c) => Json.mkObj [("kind", "doubled"), ("char", toJson c.toString)]
      | some .unclosed => Json.mkObj [("kind", "unclosed")]
      | none => Json.null
  | "approval_background_form" =>
    return match Approval.backgroundForm (← getStr j "command").toList with
      | some s => toJson (String.ofList s)
      | none => Json.null
  | "approval_offer_for" =>
    let cmd ← getStr j "command"
    let cwd : Option String := (j.getObjValAs? String "cwd").toOption
    let r : Approval.Req := { tool := "run_command", command := some cmd, cwd := cwd }
    return match Approval.offerFor (approvalUrlFor j) r with
      | .ok every => toJson (every.map (·.pattern))
      | .error _ => Json.null
  | "approval_allowance_for_rule" =>
    return match Approval.allowanceForRule approvalUrl "run_command" (← getStr j "pattern") with
      | .ok a => toJson a.pattern
      | .error _ => Json.null
  | "approval_standing_for" =>
    let cmd ← getStr j "command"
    let cwd : Option String := (j.getObjValAs? String "cwd").toOption
    let r : Approval.Req := { tool := "run_command", command := some cmd, cwd := cwd }
    let held := (← getStrs j "allowed").map (fun p => ({ tool := "run_command", pattern := p } : Approval.Allow))
    return match Approval.standingFor (approvalUrlFor j) r held with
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
    let schema := (j.getObjValAs? (Array String) "schema").toOption.map Array.toList
    let (res, evs) := Approval.Gate.execute (← getStrs j "tools") policy gate call schema
    return Json.mkObj [("executed", toJson res.executed), ("approved", toJson res.approved),
      ("denial", match res.denial with
        | some s => toJson (String.ofList s)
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
  | "pipeline_ledger_render" => Pipeline.JsonIO.evalFn "pipeline_ledger_render" j
  | "pipeline_strip_section" => Pipeline.JsonIO.evalFn "pipeline_strip_section" j
  | "pipeline_plan_decision" => Pipeline.JsonIO.evalFn "pipeline_plan_decision" j
  | "pipeline_keep_text" => Pipeline.JsonIO.evalFn "pipeline_keep_text" j
  | "pipeline_scan" => Pipeline.JsonIO.evalFn "pipeline_scan" j
  | "pipeline_spark_stop_reason" => Pipeline.JsonIO.evalFn "pipeline_spark_stop_reason" j
  | "pipeline_spark_edits" => Pipeline.JsonIO.evalFn "pipeline_spark_edits" j
  | "pipeline_read" => Pipeline.JsonIO.evalFn "pipeline_read" j
  | "pipeline_path_tokens" => Pipeline.JsonIO.evalFn "pipeline_path_tokens" j
  | "pipeline_failure_reason" => Pipeline.JsonIO.evalFn "pipeline_failure_reason" j
  | "pipeline_retry_pause" => Pipeline.JsonIO.evalFn "pipeline_retry_pause" j
  | "pipeline_named_section" => Pipeline.JsonIO.evalFn "pipeline_named_section" j
  | "pipeline_run_changes" => Pipeline.JsonIO.evalFn "pipeline_run_changes" j
  | "pipeline_finished" => Pipeline.JsonIO.evalFn "pipeline_finished" j
  | "pipeline_note_commands" => Pipeline.JsonIO.evalFn "pipeline_note_commands" j
  | "pipeline_limits" => Pipeline.JsonIO.evalFn "pipeline_limits" j
  | "pipeline_from_dict" => Pipeline.JsonIO.evalFn "pipeline_from_dict" j
  | "pipeline_resolve_prompt" => Pipeline.JsonIO.evalFn "pipeline_resolve_prompt" j
  | "pipeline_facts" => Pipeline.JsonIO.evalFn "pipeline_facts" j
  | "session_stop_on_interrupt" =>
    let (installed, steps, restored) := Session.Limits.stopOnInterrupt
      (← j.getObjValAs? Bool "main") (← j.getObjValAs? Bool "announce")
      (← j.getObjValAs? Bool "first") (← j.getObjValAs? Nat "presses")
    return Json.mkObj [("installed", toJson installed), ("restored", toJson restored),
      ("steps", toJson (steps.map fun
        | .requested => Json.str "requested" | .announced b => Json.mkObj [("announced", toJson b)]
        | .restored => Json.str "restored" | .raised => Json.str "raised"))]
  | "session_record" =>
    let steps ← j.getObjValAs? (Array Json) "steps"
    let mut jr : Session.Journal.Journal := { maxFiles := ← j.getObjValAs? Nat "max_files" }
    for st in steps do
      let bp ← match st.getArrVal? 4 with | .ok v => sessPrint v | .error _ => pure none
      let ap ← match st.getArrVal? 5 with | .ok v => sessPrint v | .error _ => pure none
      jr := Session.Journal.recordP jr (← (sessAt (α := String) st 0))
        (← sessContent (← st.getArrVal? 1)) (← sessContent (← st.getArrVal? 2))
        (← (sessAt (α := Bool) st 3)) bp ap
    return Json.mkObj [("changes", Json.arr (jr.changes.toArray.map sessChangeJson)),
      ("overflowed", toJson jr.overflowed)]
  | "session_revert" =>
    let cs ← (← j.getObjValAs? (Array Json) "changes").toList.mapM sessChange
    let fs ← sessFS (← j.getObjVal? "fs")
    let (r, fs', j') := Session.Journal.revert (Session.Journal.fromChanges cs) fs
    return Json.mkObj [("restored", toJson r.restored),
      ("skipped", Json.arr (r.skipped.toArray.map fun (p, w) => Json.arr #[toJson p, toJson w])),
      ("fs", sessFSJson fs' (cs.map (·.path))), ("remaining", toJson (j'.changes.map (·.path)))]
  | "session_undo_file" =>
    let turns ← (← j.getObjValAs? (Array Json) "turns").toList.mapM fun t => do
      let ch ← (← t.getObjValAs? (Array Json) "changes").toList.mapM sessChange
      let un ← (← t.getObjValAs? (Array Json) "undone").toList.mapM sessChange
      pure ({ changes := ch, undone := un } : Session.Journal.TurnR)
    let fs ← sessFS (← j.getObjVal? "fs")
    let paths ← getStrs j "paths"
    let p ← getStr j "path"
    return match Session.Journal.undoFile turns (← j.getObjValAs? Nat "turn") p fs with
      | .lookupError => Json.mkObj [("kind", "lookup")]
      | .skipped _ why => Json.mkObj [("kind", "skipped"), ("why", toJson why)]
      | .restored ts fs' saved ev => Json.mkObj [("kind", "restored"),
          ("fs", sessFSJson fs' paths), ("saved", toJson saved), ("event", toJson ev.2),
          ("turns", Json.arr (ts.toArray.map fun t => Json.mkObj [
            ("changes", toJson (t.changes.map (·.path))),
            ("undone", toJson (t.undone.map (·.path)))]))]
  | "session_undo_last" =>
    let turns ← (← j.getObjValAs? (Array Json) "turns").toList.mapM fun t => do
      let ch ← (← t.getObjValAs? (Array Json) "changes").toList.mapM sessChange
      let un ← (← t.getObjValAs? (Array Json) "undone").toList.mapM sessChange
      pure ({ changes := ch, undone := un } : Session.Journal.TurnR)
    let fs ← sessFS (← j.getObjVal? "fs")
    let paths ← getStrs j "paths"
    let pairs (xs : List (String × String)) : Json :=
      Json.arr (xs.toArray.map fun (p, w) => Json.arr #[toJson p, toJson w])
    return match Session.Journal.undoLast turns fs with
      | none => Json.null
      | some u => Json.mkObj [("restored", toJson u.report.restored),
          ("skipped", pairs u.report.skipped), ("passed_over", pairs u.passed),
          ("turn", toJson u.turn), ("fs", sessFSJson u.fs paths),
          ("changes", toJson (u.record.changes.map (·.path))),
          ("undone", toJson (u.record.undone.map (·.path)))]
  | "session_safe_id" => return toJson (Session.Store.safeId (← getStr j "s"))
  | "session_abort_note" => return toJson (Outcome.abortNote ((j.getObjValAs? Bool "kept").toOption.getD false))
  | "session_bound_changes" =>
    let cs ← (← j.getObjValAs? (Array Json) "changes").toList.mapM fun (c : Json) => do
      pure ({ path := ← (sessAt (α := String) c 0), size := ← (sessAt (α := Nat) c 1),
              restorable := ← (sessAt (α := Bool) c 2), reason := ← (sessAt (α := String) c 3) } :
            Session.Store.SChange)
    let (out, left) := Session.Store.boundChanges (← j.getObjValAs? Nat "max_change") cs
      (← j.getObjValAs? Nat "budget")
    return Json.mkObj [
      ("changes", Json.arr (out.toArray.map fun c =>
        Json.arr #[toJson c.path, toJson c.size, toJson c.restorable, toJson c.reason])),
      ("budget", toJson left)]
  | "session_bounded" =>
    let turns ← (← j.getObjValAs? (Array Json) "turns").toList.mapM fun t => do
      let sc := fun (c : Json) => do
        pure ({ path := ← (sessAt (α := String) c 0), size := ← (sessAt (α := Nat) c 1),
                restorable := ← (sessAt (α := Bool) c 2), reason := ← (sessAt (α := String) c 3),
                hasBefore := ← (sessAt (α := Bool) c 4), hasAfter := ← (sessAt (α := Bool) c 5),
                beforePrint := sPrint ((c.getArrVal? 6).toOption.getD Json.null),
                afterPrint := sPrint ((c.getArrVal? 7).toOption.getD Json.null) } :
              Session.Store.SChange)
      let ch ← (← t.getObjValAs? (Array Json) "changes").toList.mapM sc
      let un ← (← t.getObjValAs? (Array Json) "undone").toList.mapM sc
      let tr ← match t.getObjVal? "trace" with
        | .ok Json.null | .error _ => pure none
        | .ok x => do
          let size ← x.getObjValAs? Nat "size"
          let st ← x.getObjValAs? Nat "stage_times"
          let steps ← x.getObjValAs? Nat "steps"
          let rounds ← x.getObjValAs? Nat "rounds"
          let ledger ← x.getObjValAs? Nat "ledger"
          let ds ← x.getObjValAs? Nat "dropped_steps"
          let dr ← x.getObjValAs? Nat "dropped_rounds"
          let tr : Session.Store.STrace := ⟨size, st, steps, rounds, ledger, ds, dr⟩
          pure (some tr)
      pure ({ changes := ch, undone := un, trace := tr } : Session.Store.STurn)
    let out := Session.Store.bounded (← j.getObjValAs? Nat "max_change")
      (← j.getObjValAs? Nat "max_session") (← j.getObjValAs? Nat "max_trace") turns
    let cj := fun (c : Session.Store.SChange) =>
      Json.arr #[toJson c.path, toJson c.size, toJson c.restorable, toJson c.reason, toJson c.kind]
    return Json.arr (out.toArray.map fun t => Json.mkObj [
      ("changes", Json.arr (t.changes.toArray.map cj)), ("undone", Json.arr (t.undone.toArray.map cj)),
      ("trace", match t.trace with
        | none => Json.null
        | some x => Json.mkObj [("steps", toJson x.steps), ("rounds", toJson x.rounds),
            ("ledger", toJson x.ledger), ("stage_times", toJson x.stageTimes),
            ("dropped_steps", toJson x.droppedSteps), ("dropped_rounds", toJson x.droppedRounds)])])
  | "session_count_limit" =>
    return toJson (Session.Limits.countLimit (← sessOptInt j "v") (← j.getObjValAs? Int "minimum"))
  | "session_duration_limit" => return toJson (Session.Limits.durationLimit (← sessOptInt j "v"))
  | "session_describe_limit" =>
    return match Session.Limits.describeLimit (← sessOptInt j "v") with
      | .unlimited => "unlimited"
      | .number d => toJson d
  | "session_counted" =>
    let lim ← match j.getObjVal? "limit" with
      | .ok Json.null => pure none
      | _ => do pure (some (← j.getObjValAs? Nat "limit"))
    return toJson (Session.Limits.counted lim (← j.getObjValAs? Nat "k"))
  | "session_text_cut" =>
    return toJson (String.ofList (Session.Steps.textCut (← getStr j "s").toList (← j.getObjValAs? Nat "limit")))
  | "session_preview" =>
    let (t, cut) := Session.Steps.preview (← getStr j "s").toList
    return Json.arr #[toJson (String.ofList t), toJson cut]
  | "session_kept" =>
    let n ← j.getObjValAs? Nat "n"
    let k := (List.range n).foldl Session.Steps.Kept.append (Session.Steps.Kept.new (← j.getObjValAs? Nat "cap"))
    return Json.mkObj [("items", toJson k.items), ("dropped", toJson k.dropped)]
  | "session_version_refused" =>
    return toJson (Session.Store.refusal (← sessJVal j) "x").isSome
  | "session_answer_of" =>
    return toJson (Session.Store.answerOf (← sessJVal j))
  | "session_reopened_answer" =>
    return toJson (Session.Store.reopenedAnswer (← j.getObjValAs? String "answer"))
  | "session_int" =>
    return toJson (Session.Store.pyInt (← sessJVal j))
  | "session_list" =>
    let files ← (← j.getObjValAs? (Array (Array String)) "files").toList.mapM fun a =>
      pure ({ name := a[0]!, id := a[1]! } : Session.Store.SFile)
    let refs ← getStrs j "refs"
    return Json.mkObj [("listed", toJson (Session.Store.listed files)),
      ("loaded", toJson (refs.map (Session.Store.loadFile files)))]
  | "session_mem_restore" =>
    let ex ← (← j.getObjValAs? (Array (Array String)) "exchanges").toList.mapM fun a =>
      pure (a[0]!, a[1]!)
    let (s, xs) := Session.Store.memRestore
      (Session.Store.effective (j.getObjValAs? Int "max_summary").toOption 2000)
      (Session.Store.effective (j.getObjValAs? Int "max_verbatim").toOption 4)
      (Session.Store.effectiveCap (j.getObjValAs? Int "max_exchange").toOption 100000)
      (← getStr j "summary").toList ex
    return Json.arr #[toJson (String.ofList s), Json.arr (xs.toArray.map fun (a, b) => toJson #[a, b])]
  | "session_prune" =>
    let mt ← j.getObjValAs? (Array Nat) "mtimes"
    let names := (j.getObjValAs? (Array String) "names").toOption.getD (mt.map fun _ => "")
    let kept := Session.Store.pruneSessions (fun i => names[i]!) (fun i => mt[i]!)
      (← j.getObjValAs? Nat "cap") (List.range mt.size)
    return toJson kept
  | "session_resolve" =>
    return toJson (Session.Store.resolve (← getStrs j "store") (← getStr j "ref"))
  | "session_follow_ups" =>
    let t ← j.getObjVal? "turn"
    let reqs ← (← t.getObjValAs? (Array Json) "requirements").toList.mapM fun r => do
      pure ({ id := ← getStr r "id", status := ← getStr r "status",
              description := ← getStr r "description", evidence := ← getStr r "evidence" } :
            Session.FollowUps.Req)
    let route ← (← t.getObjValAs? (Array Json) "route").toList.mapM fun r => do
      pure ({ kind := ← getStr r "kind", title := ← getStr r "title",
              stageTitle := ← getStr r "stage_title" } : Session.FollowUps.RouteStep)
    let changes ← (← t.getObjValAs? (Array Json) "changes").toList.mapM fun c => do
      pure ({ path := ← getStr c "path", name := ← getStr c "name",
              isTest := ← c.getObjValAs? Bool "is_test", isCode := ← c.getObjValAs? Bool "is_code" } :
            Session.FollowUps.Changed)
    let pairs := fun (k : String) => do
      let a ← t.getObjValAs? (Array (Array String)) k
      pure (a.toList.map fun x => (x[0]!, x[1]!))
    let tf : Session.FollowUps.TurnF := {
      prompt := ← getStr t "prompt", answer := ← getStr t "answer",
      stopReason := ← getStr t "stop_reason", requirements := reqs, route := route,
      changes := changes, undoneAny := ← t.getObjValAs? Bool "undone_any",
      proposes := ← t.getObjValAs? Bool "proposes", mentioned := ← pairs "mentioned",
      functions := ← pairs "functions" }
    return Json.arr ((Session.FollowUps.suggest tf).toArray.map fun (l, p) => toJson #[l, p])
  | "msg_cancellation" => Pipeline.MessagesJson.evalFn "msg_cancellation" j
  | "msg_out_of_time" => Pipeline.MessagesJson.evalFn "msg_out_of_time" j
  | "msg_stuck" => Pipeline.MessagesJson.evalFn "msg_stuck" j
  | "msg_review_words" => Pipeline.MessagesJson.evalFn "msg_review_words" j
  | "msg_failure" => Pipeline.MessagesJson.evalFn "msg_failure" j
  | "msg_stage_stop" => Pipeline.MessagesJson.evalFn "msg_stage_stop" j
  | "msg_bound_reason" => Pipeline.MessagesJson.evalFn "msg_bound_reason" j
  | "msg_stopped_stage" => Pipeline.MessagesJson.evalFn "msg_stopped_stage" j
  | "web_refuse" =>
    let table ← (← j.getObjValAs? (Array Json) "table").toList.mapM webEntry
    let resolve := fun h => ((table.find? (·.1 == h)).map (·.2)).getD none
    return webRefusalJson (Web.Fetch.refuse resolve (← getStr j "url").toList)
  | "web_fetch" | "web_search" =>
    let answers ← (← j.getObjValAs? (Array Json) "answers").toList.mapM webAnswer
    let serve ← (← j.getObjValAs? (Array Json) "serve").toList.mapM fun e => do
      pure ((← sessAt (α := Nat) e 0), ← webResp (← e.getArrVal? 1))
    let w : Web.Fetch.World := {
      dns := fun t _ => (answers[t]?).getD none
      connHost := fun u => (Web.Fetch.hostOf u).getD ""
      serve := fun a _ => ((serve.find? (·.1 == a.name)).map (·.2)).getD .down }
    let r ← if (← getStr j "fn") == "web_fetch" then
        pure (Web.Fetch.fetchUrl w (← getStr j "url").toList)
      else pure (Web.Fetch.webSearch w (← getStr j "query").toList (← getStr j "quoted").toList)
    return Json.mkObj [("out", webOutJson r.1),
      ("connects", toJson (r.2.filterMap fun | .connect _ a => some a.name | _ => none))]
  | "web_facts" =>
    return Json.mkObj [
      ("tools", Json.arr (Web.Fetch.toolFacts.toArray.map fun (n, o, ex) =>
        Json.arr #[toJson n, toJson o, toJson ex])),
      ("handlers", toJson Web.Fetch.openerHandlers)]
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
