/-
JSON entry points for the Pipeline mirrors, used by `autose-model` (`spec/Main.lean`) and the
differential tests in `tests/model/test_differential_pipeline.py`.
-/
import Lean.Data.Json
import AutoSEModel.Pipeline.Ledger
import AutoSEModel.Pipeline.Classifier
import AutoSEModel.Pipeline.Inputs
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Runner
import AutoSEModel.Pipeline.Review
import AutoSEModel.Staged

namespace AutoSE.Pipeline.JsonIO

open Lean AutoSE

def str (l : List Char) : Json := Json.str (String.ofList l)
def strs (l : List (List Char)) : Json := Json.arr (l.map fun x => Json.str (String.ofList x)).toArray

def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def getStrs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList

def tierName : Tier → String
  | .spark => "spark" | .craft => "craft" | .forge => "forge"

def tier? : String → Option Tier
  | "spark" => some .spark | "craft" => some .craft | "forge" => some .forge | _ => none

def errJson : Ledger.Err → Json
  | .missingHeading => Json.mkObj [("error", "missing_heading")]
  | .malformed _ => Json.mkObj [("error", "malformed")]
  | .duplicate i => Json.mkObj [("error", "duplicate"), ("id", str i)]
  | .badStatus i => Json.mkObj [("error", "bad_status"), ("id", str i)]
  | .empty => Json.mkObj [("error", "empty")]

def reqJson (r : Ledger.LReq) : Json :=
  Json.mkObj [("id", str r.id), ("description", str r.description), ("status", str r.status),
    ("evidence", str r.evidence)]

def optInt (j : Json) (k : String) : Option Int :=
  match j.getObjValAs? Int k with | .ok v => some v | .error _ => none

def optNat (j : Json) (k : String) : Option Nat :=
  match j.getObjValAs? Nat k with | .ok v => some v | .error _ => none

def factsJson : Json :=
  let f := Facts.flags
  Json.mkObj [
    ("tier_name_sites", toJson Facts.tierNameSites),
    ("tier_spec_stages", Json.mkObj (Facts.tierSpecStages.map fun (k, v) => (k, toJson v))),
    ("craft_stages", toJson Facts.craftStages),
    ("forge_stages", toJson Facts.forgeStages),
    ("stage_statuses", Json.mkObj (Facts.stageStatuses.map fun (k, v) => (k, toJson v))),
    ("spark", Json.mkObj [("staged", toJson Facts.spark.staged),
      ("imports_requirements", toJson Facts.spark.importsRequirements),
      ("has_write_file", toJson Facts.spark.hasWriteFile),
      ("has_edit_file", toJson Facts.spark.hasEditFile),
      ("default_max_tool_rounds", toJson Facts.spark.defaultMaxToolRounds),
      ("edit_files_cap", toJson Facts.spark.editFilesCap)]),
    ("outcome_returns", toJson (Facts.outcomeReturns.map fun (r, a, b, c) =>
      Json.arr #[toJson r, toJson a, toJson b, toJson c])),
    ("ledger_payload_sites", toJson Facts.ledgerPayloadSites),
    ("request_tier_callers", toJson (Facts.requestTierCallers.map fun (n, b) => Json.arr #[toJson n, toJson b])),
    ("review_gate_setters", toJson Facts.reviewGateSetters),
    ("stop_callers", toJson Facts.stopCallers),
    ("validate_prompt_constants", toJson Facts.validatePromptConstants),
    ("workflow_bounds_defaults", Json.mkObj (Facts.workflowBoundsDefaults.map fun (k, v) => (k, toJson v))),
    ("tier_bounds_defaults", Json.mkObj (Facts.tierBoundsDefaults.map fun (t, d) =>
      (t, Json.mkObj (d.map fun (k, v) => (k, toJson v))))),
    ("flags", Json.mkObj [
      ("stage_finished_uses_as_payload", toJson f.stageFinishedUsesAsPayload),
      ("turn_has_requirements", toJson f.turnHasRequirements),
      ("record_writes_requirements", toJson f.recordWritesRequirements),
      ("record_reads_requirements_optional", toJson f.recordReadsRequirementsOptional),
      ("payload_sends_requirements", toJson f.payloadSendsRequirements),
      ("session_plan_review_default_none", toJson f.sessionPlanReviewDefaultNone),
      ("set_plan_review_takes_session_id", toJson f.setPlanReviewTakesSessionId),
      ("build_agent_in_attempt_loop", toJson f.buildAgentInAttemptLoop),
      ("stage_prompt_in_attempt_loop", toJson f.stagePromptInAttemptLoop),
      ("session_context_first_stage_only", toJson f.sessionContextFirstStageOnly),
      ("validate_prompt_resolved", toJson f.validatePromptResolved),
      ("track_commands_with_changes", toJson f.trackCommandsWithChanges),
      ("diff_section_validate_only", toJson f.diffSectionValidateOnly),
      ("diff_note_says_computed", toJson f.diffNoteSaysComputed),
      ("diff_note_says_not_execute_account", toJson f.diffNoteSaysNotExecuteAccount),
      ("diff_note_says_shell_not_shown", toJson f.diffNoteSaysShellNotShown),
      ("commands_section_validate_only", toJson f.commandsSectionValidateOnly),
      ("commands_heading_right", toJson f.commandsHeadingRight),
      ("ledger_rule_allows_input_evidence", toJson f.ledgerRuleAllowsInputEvidence),
      ("requirement_frozen", toJson f.requirementFrozen),
      ("requirements_imports_inference", toJson f.requirementsImportsInference)])]

/-- A fingerprint: absent or `null` is unknown, `"absent"` a missing file, a number content. -/
def optPrint (j : Json) (k : String) : Inputs.Print :=
  match j.getObjVal? k with
  | .ok (Json.str "absent") => some none
  | .ok v => match v.getNat? with | .ok n => some (some n) | .error _ => none
  | .error _ => none

def disk (j : Json) : Except String Inputs.Disk := do
  match ← getStr j "kind" with
  | "file" => return .file (← j.getObjValAs? Nat "content") ((j.getObjValAs? Bool "big").toOption.getD false)
  | "missing" => return .missing
  | _ => return .unreadable

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "pipeline_parse" =>
    let allowed := (← getStrs j "allowed").map String.toList
    return match Ledger.parse allowed (← getStr j "text").toList with
      | .ok rs => Json.mkObj [("ok", Json.arr (rs.map reqJson).toArray)]
      | .error e => errJson e
  | "pipeline_ledger_render" =>
    let rs ← (← j.getObjValAs? (Array Json) "reqs").toList.mapM fun (r : Json) => do
      return ({ id := (← getStr r "id").toList, description := (← getStr r "description").toList,
                status := (← getStr r "status").toList, evidence := (← getStr r "evidence").toList } :
        Ledger.LReq)
    let vs : List Req := rs.map fun r =>
      { id := String.ofList r.id, description := String.ofList r.description,
        status := if r.status == "Verified".toList then .verified else .failed }
    return Json.mkObj [
      ("verified", toJson (rs.map Ledger.LReq.isVerified)),
      ("format", str (Ledger.formatRequirements rs)),
      ("payload", Json.arr ((Ledger.asPayload rs).map fun (a, b, c, d) =>
        Json.arr #[str a, str b, str c, str d]).toArray),
      ("summary", str (Ledger.summarise rs)),
      ("unverified", toJson (unverifiedIds vs))]
  | "pipeline_plan_decision" =>
    let text ← getStr j "text"
    let d := match ← getStr j "action" with
      | "approve" => Runner.PlanDecision.approve
      | "revise" => Runner.PlanDecision.revise text
      | "edit" => Runner.PlanDecision.edit text
      | "stop_default" => Runner.PlanDecision.stop
      | _ => Runner.PlanDecision.stop text
    return Json.mkObj [("action", toJson d.action), ("feedback", toJson d.feedback),
      ("plan", toJson d.plan)]
  | "pipeline_strip_section" =>
    return str (Ledger.stripRequirementsSection (← getStr j "text").toList)
  | "pipeline_same_ids" =>
    let e := (← getStrs j "expected").map String.toList
    let a := (← getStrs j "actual").map String.toList
    return match Ledger.requireSameIds e a with
      | none => Json.null
      | some (m, ad) => Json.mkObj [("missing", strs m), ("added", strs ad)]
  | "pipeline_keep_text" =>
    let ledger := fun (k : String) => do
      let items ← j.getObjValAs? (Array Json) k
      items.toList.mapM fun (r : Json) => do
        return ({ id := (← getStr r "id").toList, description := (← getStr r "description").toList,
                  status := (← getStr r "status").toList,
                  evidence := (← getStr r "evidence").toList } : Ledger.LReq)
    let (kept, changed) := Ledger.keepPlannedText (← ledger "planned") (← ledger "actual")
    return Json.mkObj [("kept", Json.arr (kept.map reqJson).toArray), ("changed", strs changed),
      ("feedback", str (Ledger.textKeptFeedback changed))]
  | "pipeline_spark_stop_reason" =>
    return toJson (Staged.sparkStopReason (← getStr j "reason")
      (← j.getObjValAs? Bool "cancel"))
  | "pipeline_spark_edits" =>
    -- Each edit's file key and whether it would succeed: which ran, and the files changed.
    let edits ← j.getObjValAs? (List (String × Bool)) "edits"
    let step := fun (acc : List Bool × List String) (e : String × Bool) =>
      let (ran, changed) := Facts.sparkEdit Facts.sparkMaxFiles acc.2 e.1 e.2
      (acc.1 ++ [ran], changed)
    let (ran, changed) := edits.foldl step ([], [])
    return Json.mkObj [("ran", toJson ran), ("changed", toJson changed)]
  | "pipeline_scan" =>
    return match Classifier.scan (← getStrs j "words") with
      | some t => toJson (tierName t) | none => Json.null
  | "pipeline_read" =>
    let json := match j.getObjValAs? String "json" with
      | .ok s => tier? s | .error _ => none
    let (t, src) := Classifier.read json (← getStrs j "content") (← getStrs j "reasoning")
    let srcName := match src with | .model => "model" | .textScan => "text_scan" | .fallback => "fallback"
    return Json.mkObj [("tier", toJson (tierName t)), ("source", toJson srcName)]
  | "pipeline_path_tokens" =>
    return strs (Inputs.pathTokens (← getStr j "text").toList)
  | "pipeline_failure_reason" =>
    return str (Runner.failureReason (← getStr j "complaint").toList)
  | "pipeline_retry_pause" =>
    return toJson (Runner.retryPause (← j.getObjValAs? Nat "attempt"))
  | "pipeline_named_section" =>
    let files ← j.getObjValAs? (Array (Array String)) "files"
    let views ← j.getObjValAs? (Array Json) "views"
    let viewList ← views.toList.mapM fun v => do
      let p ← getStr v "path"
      return (p.toList, optNat v "length")
    let resolve : Inputs.Str → Option Inputs.Str := fun t =>
      (files.toList.find? (fun f => f[0]!.toList == t)).map (fun f => f[1]!.toList)
    let view : Inputs.Str → Option Nat := fun p =>
      ((viewList.find? (·.1 == p)).map (·.2)).getD none
    let text := (← getStr j "text").toList
    return Json.mkObj [("named", strs (Inputs.namedFiles resolve text)),
      ("included", strs ((Inputs.namedSection resolve view text).map (·.1)))]
  | "pipeline_run_changes" =>
    match j.getObjVal? "journal" with
    | .ok Json.null | .error _ => return Json.null
    | .ok js =>
      let arr ← js.getArr?
      let cs ← arr.toList.mapM fun c => do
        let ch : Inputs.Change := {
          path := (← getStr c "path").toList, before := optNat c "before", after := optNat c "after",
          restorable := (c.getObjValAs? Bool "restorable").toOption.getD true,
          diffLen := ← c.getObjValAs? Nat "diff_len",
          beforePrint := optPrint c "before_print", afterPrint := optPrint c "after_print" }
        return (ch, ← disk (← c.getObjVal? "disk"))
      return match Inputs.runChanges (some cs) with
        | none => Json.null
        | some s => Json.mkObj [("shown", strs (s.shown.map (·.1))), ("left_out", strs s.leftOut),
            ("fenced_len", toJson (Inputs.fencedLength s))]
  | "pipeline_as_on_disk" =>
    let ch : Inputs.Change := {
      path := (← getStr j "path").toList, before := optNat j "before", after := optNat j "after",
      restorable := ← j.getObjValAs? Bool "restorable",
      beforePrint := optPrint j "before_print", afterPrint := optPrint j "after_print" }
    let c := Inputs.asOnDisk (← disk (← j.getObjVal? "disk")) ch
    let pr : Json := match c.afterPrint with
      | none => Json.null | some none => "absent" | some (some n) => toJson n
    return Json.mkObj [("after", toJson c.after), ("after_print", pr)]
  | "pipeline_finished" =>
    return toJson (Inputs.finished (← getStr j "text").toList)
  | "pipeline_note_commands" =>
    let ops ← j.getObjValAs? (Array (Array String)) "ops"
    let m := ops.foldl (fun m op =>
      if op[0]! == "write" then Inputs.afterWrite op[1]!.toList op[2]!.toList m
      else Inputs.noteCommand op[1]!.toList op[2]!.toList m) ([] : Inputs.Cmds)
    return Json.arr (m.map fun (c, o) => Json.arr #[str c, str o]).toArray
  | "pipeline_limits" =>
    let v := optInt j "value"
    return Json.mkObj [("is_unlimited", toJson (Facts.isUnlimited v)),
      ("count_limit", toJson (Facts.countLimit v)), ("count_limit0", toJson (Facts.countLimit v 0)),
      ("duration_limit", toJson (Facts.durationLimit v))]
  | "pipeline_from_dict" =>
    let stored ← match j.getObjVal? "requirements" with
      | .error _ => pure none
      | .ok arr => do
        let items ← arr.getArr?
        let parsed ← items.toList.mapM fun it =>
          match it.getObj? with
          | .ok _ => pure (some (["id", "status", "description", "evidence"].filterMap fun k =>
              match it.getObjValAs? String k with | .ok s => some (k, s) | .error _ => none))
          | .error _ => pure none
        pure (some parsed)
    return toJson (Facts.fromDictReqs stored)
  | "pipeline_resolve_prompt" =>
    let o := match j.getObjValAs? String "override" with | .ok s => some s | .error _ => none
    return toJson (Facts.resolvePrompt (← getStr j "default") o)
  | "pipeline_facts" => return factsJson
  | "pipeline_craft_workflow" => return toJson Facts.craftWorkflow
  | "pipeline_forge_workflow" => return toJson Facts.forgeWorkflow
  | "pipeline_format_prompt" =>
    let names ← getStrs j "names"
    let got ← match (← getStr j "outcome") with
      | "ok" => pure (Facts.Formatted.ok (← getStr j "text"))
      | "key" => pure (Facts.Formatted.keyError (← getStr j "text"))
      | _ => pure (Facts.Formatted.otherError (← getStr j "text"))
    return match Facts.formatPrompt names got with
      | .ok t => Json.mkObj [("ok", toJson t)]
      | .error e => Json.mkObj [("error", toJson e)]
  | other => throw s!"unknown fn {other}"

end AutoSE.Pipeline.JsonIO
