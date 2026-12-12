/-
JSON entry points of the Dashboard model for `autose-model` (`spec/Main.lean` dispatches every
`dashboard_*` fn here), used by `tests/model/test_differential_dashboard.py`.
-/
import Lean.Data.Json
import AutoSEModel.Dashboard.Server
import AutoSEModel.Dashboard.Live
import AutoSEModel.Dashboard.Automation
import AutoSEModel.Dashboard.Processes
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Desk

namespace AutoSE.Dashboard.Json

open Lean

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def nat (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def int (j : Json) (k : String) : Except String Int := j.getObjValAs? Int k
def bool (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k
def optStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def chars (cs : List Char) : Json := toJson (String.ofList cs)
def optChars : Option (List Char) → Json
  | some cs => chars cs
  | none => Json.null

def kindOf (s : String) : Live.Kind :=
  match s with
  | "workflow_started" => .workflowStarted
  | "stage_started" => .stageStarted
  | "stage_output_delta" => .stageOutputDelta
  | "agent_reasoning_delta" => .reasoningDelta
  | "agent_reasoning" => .reasoning
  | other => .other (other.toList.foldl (fun n c => n * 31 + c.toNat) 7)

def kindName (names : List String) (k : Live.Kind) : String :=
  (names.find? (fun n => kindOf n == k)).getD "?"

def facts : Json :=
  let t (xs : List String) : Json := toJson xs
  Json.mkObj [
    ("headless_event_fields", t Facts.headlessEventFields),
    ("headless_change_keys", t Facts.headlessChangeKeys),
    ("headless_from_setup_keywords", t Facts.headlessFromSetupKeywords),
    ("headless_writer_catches", t Facts.headlessWriterCatches),
    ("bus_publish_callers", t Facts.busPublishCallers),
    ("idle_guarded", t Desk.idleGuarded),
    ("published_frame_keys", t Facts.publishedFrameKeys),
    ("rail_payload_keys", t Facts.railPayloadKeys),
    ("current_keys", t Facts.currentKeys),
    ("round_usage_keys", t Facts.roundUsageKeys),
    ("tool_called_keys", t Facts.toolCalledKeys),
    ("tool_completed_keys", t Facts.toolCompletedKeys),
    ("invoke_injects", t Facts.invokeInjects),
    ("reserved_arguments", t Facts.reservedArguments),
    ("change_payload_keys", t Facts.changePayloadKeys),
    ("turn_payload_change_kwargs", t Facts.turnPayloadChangeKwargs),
    ("store_methods_touching", t Facts.storeMethodsTouching),
    ("store_methods_fresh", t Facts.storeMethodsFresh),
    ("automation_escape_checkers", t Facts.automationEscapeCheckers),
    ("browse_calls", t Facts.browseCalls),
    ("browse_open_modes", t Facts.browseOpenModes),
    ("skip_directories", t Facts.skipDirectories),
    ("forge_stages", t Facts.forgeStages),
    ("design_tools", t Facts.designTools),
    ("design_artifact", t Facts.designArtifact),
    ("known_prompt_names", t Facts.knownPromptNames),
    ("tuning_sections", t Facts.tuningSections),
    ("process_closers", t Facts.processClosers),
    ("process_events", t Processes.events),
    ("session_record_fields", t Facts.sessionRecordFields),
    ("approval_required", t Processes.gated),
    ("max_open_sessions", toJson Desk.maxOpen),
    ("max_output_lines", toJson Processes.maxOutputLines),
    ("max_running", toJson Processes.maxRunning),
    ("output_limit", toJson Automation.outputLimit),
    ("preview_chars", toJson Facts.previewChars),
    ("max_shown", toJson Facts.maxShown),
    ("frame_history", toJson Live.frameHistory),
    ("timeline_limit", toJson Live.timelineLimit),
    ("stream_tail", toJson Live.streamTail)]

def cronJson (c : Automation.Cron) : Json :=
  Json.mkObj [("minutes", toJson c.minutes), ("hours", toJson c.hours), ("days", toJson c.days),
    ("months", toJson c.months), ("weekdays", toJson c.weekdays.eraseDups.mergeSort),
    ("days_restricted", toJson c.daysRestricted),
    ("weekdays_restricted", toJson c.weekdaysRestricted)]

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "dashboard_facts" => return facts
  | "dashboard_hostname" => return toJson (Server.hostname (← str j "netloc"))
  | "dashboard_authorize" =>
    let c : Server.Config := { bound := ← str j "bound", every := ← bool j "every",
                               token := ← str j "token", port := ← str j "port" }
    let scheme := (optStr j "origin_scheme").getD "http"
    let r : Server.Request := { host := ← str j "host", origin := optStr j "origin",
                                scheme := scheme, token := ← str j "presented" }
    return toJson (reprStr (Server.authorize c r))
  | "dashboard_cron_field" =>
    return match Automation.parseField (← str j "text").toList (← nat j "low") (← nat j "high") with
      | some vs => toJson vs
      | none => Json.null
  | "dashboard_parse_cron" =>
    return match Automation.parseCron (← str j "expr").toList with
      | some c => cronJson c
      | none => Json.null
  | "dashboard_day_matches" =>
    let day ← nat j "day"
    let wd ← nat j "weekday"
    return match Automation.parseCron (← str j "expr").toList with
      | some c => toJson (Automation.dayMatches c day wd)
      | none => Json.null
  | "dashboard_on_failure" =>
    let p : Automation.Obs := ⟨← int j "prev_exit", ← nat j "prev_digest"⟩
    let c : Automation.Obs := ⟨← int j "cur_exit", ← nat j "cur_digest"⟩
    return Json.mkObj [("failure", toJson (Automation.onFailure p c)),
                       ("change", toJson (Automation.onChange p c))]
  | "dashboard_render_prompt" =>
    return chars (Automation.renderPrompt (← str j "template").toList (← str j "output").toList
      (← int j "exit_code"))
  | "dashboard_bg_form" => return optChars (Processes.bgForm (← str j "command").toList)
  | "dashboard_record" =>
    let evs ← j.getObjValAs? (Array (Array String)) "events"
    let names := evs.toList.map (·[0]!)
    let st := evs.foldl (fun s e => Live.record s (kindOf e[0]!) e[1]!.toList) ({} : Live.LiveSt)
    return Json.mkObj [("timeline", toJson (st.timeline.map (kindName names))),
      ("narration", chars st.narration), ("thinking", chars st.thinking)]
  | "dashboard_unreadable_saves" =>
    -- Before save `i`, the file holds content `i`: unreadable or not.
    let bad ← j.getObjValAs? (Array Bool) "unreadable"
    let (s, _) := bad.foldl (fun (acc : Automation.Store × Nat) b =>
        let (s, i) := acc
        let c := if b then Automation.Content.unreadable i else .good i
        (Automation.save (Automation.load { s with file := some c }) (bad.size + i), i + 1))
      (({ file := none } : Automation.Store), 0)
    return toJson (s.kept.map fun | .unreadable n => n | .good n => n)
  | "dashboard_replay" =>
    let n ← nat j "count"
    return toJson (Live.replay (List.range' 1 n) (← nat j "since"))
  | "dashboard_output" =>
    let m ← nat j "max_lines"
    let chunks ← j.getObjValAs? (Array String) "chunks"
    let o := chunks.foldl (fun o c => Processes.feed m o c.toList) ({} : Processes.Out)
    let sl := Processes.output o (← nat j "since")
    return Json.mkObj [("lines", toJson (sl.lines.map String.ofList)), ("start", toJson sl.start),
      ("cursor", toJson sl.cursor), ("skipped", toJson sl.skipped), ("partial", chars sl.partial_)]
  | "dashboard_preview" => return chars (Facts.preview (← str j "content").toList)
  | "dashboard_request_title" => return chars (Facts.requestTitle (← str j "prompt").toList)
  | other => throw s!"unknown fn {other}"

end AutoSE.Dashboard.Json
