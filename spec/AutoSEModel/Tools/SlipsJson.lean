/-
JSON adapters for the `slips_*` cases of `autose-model`, used by
`tests/model/test_differential_slips.py`. Not part of the model.
-/
import AutoSEModel.Tools.Slips

namespace AutoSE.Tools.SlipsJson
open Lean AutoSE.Tools.Slips

def strs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList

def paths (j : Json) (k : String) : Except String (List (List String)) := do
  let a ← j.getObjValAs? (Array (Array String)) k
  return a.toList.map Array.toList

def optNat (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .ok .null => .ok none
  | .ok v => v.getNat? |>.map some
  | .error _ => .ok none

def json1 : String → Except String Json1
  | "arr" => .ok .arr | "obj" => .ok .obj | "other" => .ok .other | "invalid" => .ok .invalid
  | s => .error s!"unknown prefix {s}"

def whereJson : Where → Json
  | .given => Json.mkObj [("runs", "given")]
  | .root said => Json.mkObj [("runs", "root"), ("said", toJson said)]
  | .refused => Json.mkObj [("runs", "refused")]

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "slips_wait_seconds" =>
    let w : Option Int ← match j.getObjVal? "wait" with
      | .ok .null => pure none
      | .ok v => v.getInt? |>.map some
      | .error _ => pure none
    return toJson (waitSeconds w)
  | "slips_look" =>
    let p : Proc := ⟨← j.getObjValAs? Bool "running", ← j.getObjValAs? Nat "lines",
      ← j.getObjValAs? Nat "shown"⟩
    let (q, still) := look p
    return Json.mkObj [("waits", toJson (waits p)), ("shown", toJson q.shown),
      ("still", toJson still)]
  | "slips_ends_at" =>
    let looks ← j.getObjValAs? (Array (Nat × Bool)) "looks"
    return toJson (endsAt looks.toList {} 0)
  | "slips_effective_limit" =>
    return toJson (effectiveLimit (← optNat j "limit") (← optNat j "asked"))
  | "slips_keep_ledger" =>
    return toJson (keepLedger (← strs j "allowed") (← strs j "reqs") (← strs j "changed"))
  | "slips_recorded" =>
    -- `before` / `after`: what the path holds, `null` when `_file_digest` cannot tell, the
    -- string "absent" when nothing is there, else `{"x": content, "big": past the cap}`.
    let state : String → Except String DigestIn := fun k => do
      match j.getObjVal? k with
      | .ok Json.null => pure .unknown
      | .ok (Json.str "absent") => pure .missing
      | .ok o => pure (.file (← o.getObjValAs? String "x")
          ((o.getObjValAs? Bool "big").toOption.getD false))
      | .error e => throw e
    return toJson (recorded (← j.getObjValAs? String "result")
      (fileDigest (← state "before")) (fileDigest (← state "after")))
  | "slips_decodes" =>
    return toJson (decodes (← json1 (← j.getObjValAs? String "prefix"))
      (← j.getObjValAs? String "tail").toList)
  | "slips_located" =>
    return toJson (located (← json1 (← j.getObjValAs? String "prefix"))
      (← j.getObjValAs? String "tail").toList)
  | "slips_bare_status" => return toJson (bareStatus (← strs j "allowed"))
  | "slips_asks_no_changes" => return toJson (asksNoChanges (← strs j "words"))
  | "slips_named" =>
    let text ← j.getObjValAs? (Array (Nat × String)) "text"
    return toJson (named text.toList)
  | "slips_tool_typed" =>
    return toJson (toolTyped (← strs j "words") (← j.getObjValAs? Nat "code"))
  | "slips_runs_in" =>
    return whereJson (runsIn (← j.getObjValAs? Bool "inside") (← j.getObjValAs? Bool "background")
      (← strs j "cwd") (← strs j "root"))
  | "slips_changes_files" => return toJson (changesFiles (← strs j "words"))
  | "slips_reading_refusal" =>
    return toJson (readingRefusal (← j.getObjValAs? String "stage") (← j.getObjValAs? String "found"))
  | "slips_problem" =>
    let compiled ← match ← j.getObjValAs? String "compiled" with
      | "parses" => pure Compiled.parses
      | "syntax_error" => pure (Compiled.syntaxError (← j.getObjValAs? Nat "line"))
      | "gave_up" => pure Compiled.gaveUp
      | other => throw s!"unknown compile outcome {other}"
    return toJson (problem (← j.getObjValAs? String "suffix") compiled)
  | "slips_escape" => return toJson (escapeU (← j.getObjValAs? Nat "cp"))
  | "slips_note_facts" =>
    let text ← j.getObjValAs? (Array (Nat × String)) "text"
    return match noteFacts (← j.getObjValAs? Nat "first_line") text.toList with
      | none => Json.null
      | some (kinds, line, before, esc) =>
        Json.mkObj [("kinds", toJson kinds), ("line", toJson line),
          ("before", toJson before), ("escape", toJson esc)]
  | "slips_warns" =>
    return toJson (warns (← j.getObjValAs? String "suffix") (← j.getObjValAs? Bool "parses"))
  | "slips_write_checked" =>
    return toJson (writeChecked (← j.getObjValAs? Bool "append") (← j.getObjValAs? Bool "exists"))
  | "slips_suggestions" =>
    return toJson (suggestions (← paths j "files") (← paths j "dirs") (← paths j "walk")
      (← strs j "given"))
  | "slips_facts" =>
    return Json.mkObj [
      ("tool_names", toJson toolNames), ("harmless_devices", toJson harmlessDevices),
      ("reads_only", toJson readsOnlyStages),
      ("writing_programs", toJson writingPrograms), ("writing_git", toJson writingGit),
      ("redirects", toJson redirects), ("command_breaks", toJson commandBreaks),
      ("still_working", toJson stillWorking), ("quiet_note", toJson quietNote),
      ("timed_out", toJson (timedOut "120 seconds")),
      ("description_end", toJson runCommandDescriptionEnd),
      ("wait_default", toJson waitDefault), ("wait_max", toJson waitMax),
      ("max_patient", toJson maxPatient), ("max_stalled", toJson maxStalled),
      ("max_timeout", toJson maxTimeout),
      ("removed_function_warning", toJson removedFunctionWarning),
      ("design_prompt_not_a_file", toJson designPromptNotAFile),
      ("negations", toJson negations), ("verb_stems", toJson verbStems),
      ("determiners", toJson determiners), ("objects", toJson objects),
      ("make_verbs", toJson makeVerbs), ("change_nouns", toJson changeNouns),
      ("goes_on", toJson goesOn),
      ("leads_in", toJson leadsIn), ("narrowers", toJson narrowers), ("not_ends", toJson notEnds), ("made", toJson made), ("modals", toJson modals), ("kinds", toJson kinds), ("then_end", toJson thenEnd)]
  | _ => throw s!"unknown fn {fn}"

end AutoSE.Tools.SlipsJson
