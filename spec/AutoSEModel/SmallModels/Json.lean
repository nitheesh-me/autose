/-
JSON adapters for the `small_*` cases of `autose-model`, used by
`tests/model/test_differential_small_models.py`. Not part of the model.
-/
import AutoSEModel.SmallModels.Claims

namespace AutoSE.SmallModels.Json
open Lean AutoSE.SmallModels AutoSE.SmallModels.Shell

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def strs (j : Json) (k : String) : Except String (List String) :=
  (j.getObjValAs? (Array String) k).map Array.toList
def bool (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k

def compsJson (cs : List (List Char)) : Json := toJson (cs.map String.ofList)
def compsOf (xs : List String) : List (List Char) := xs.map String.toList

def refusalName : Option Refusal → String
  | none => "none" | some .home => "home" | some .absolute => "absolute"
  | some .parent => "parent" | some .cd => "cd" | some .nested => "nested"
  | some .braces => "braces"

/-- The `_shell_words` oracle from a table of `[text, words]` the test recorded. -/
def wordsTable (j : Json) : Except String (List Char → List String) := do
  let rows ← j.getObjValAs? (Array (String × Array String)) "words_of"
  return fun t => ((rows.toList.find? (·.1 == String.ofList t)).map (·.2.toList)).getD []

/-- The `_HOME_VAR` oracle: the texts it matched. -/
def homeTable (j : Json) : Except String (List Char → Bool) := do
  let rows ← strs j "home_in"
  return fun t => rows.contains (String.ofList t)

def facts : Json :=
  Json.mkObj [
    ("provider_models", toJson (providerModels.map fun (p, m) => #[p, m])),
    ("stream_checks", toJson (streamChecksRepetition.map fun (m, b) => (m, b))),
    ("shared_check", Json.mkObj [
      ("sse_accumulator", toJson sharedCheckFacts.sseAccumulatorIsRepetitionCheck),
      ("native_accumulator", toJson sharedCheckFacts.nativeAccumulatorIsRepetitionCheck),
      ("sse_keeps_shared_repeating", toJson sharedCheckFacts.sseKeepsSharedRepeating),
      ("native_keeps_shared_repeating", toJson sharedCheckFacts.nativeKeepsSharedRepeating)]),
    ("native_args", Json.mkObj [
      ("written_parts_reads_raw_arguments", toJson nativeArgFacts.writtenPartsReadsRawArguments),
      ("object_arguments_dumped_as_json", toJson nativeArgFacts.objectArgumentsDumpedAsJson)]),
    ("child", Json.mkObj [("run_stdin_devnull", toJson childFacts.runStdinDevnull),
      ("run_errors_replace", toJson childFacts.runErrorsReplace),
      ("background_stdin_devnull", toJson childFacts.backgroundStdinDevnull),
      ("background_errors_replace", toJson childFacts.backgroundErrorsReplace)]),
    ("dr083", Json.mkObj [("execute_nothing_checks", toJson dr083.executeNothingChecks),
      ("execute_against_request", toJson dr083.executeAgainstRequest),
      ("execute_run_and_fix", toJson dr083.executeRunAndFix),
      ("execute_no_scratch", toJson dr083.executeNoScratch),
      ("execute_says_later_verify", toJson dr083.executeSaysLaterVerify),
      ("execute_findings_paragraph", toJson dr083.executeFindingsParagraph),
      ("plan_missing_file", toJson dr083.planMissingFile),
      ("init_requires_validate", toJson dr083.initRequiresValidate),
      ("validate_registered", toJson dr083.validateRegistered),
      ("verdict_module", toJson dr083.verdictModule)])]

def eval (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "small_refuse" =>
    let machine ← strs j "machine"
    let root ← (j.getObjValAs? (Option (Array String)) "root")
    let base ← strs j "base"
    let r := refuse (← bool j "home_var") (fun f => machine.contains (String.ofList f))
      (root.map fun a => compsOf a.toList) (compsOf base) (← strs j "words")
    return toJson (refusalName r)
  | "small_mask_globs" =>
    return toJson (String.ofList (maskQuotedGlobs none (← str j "text").toList))
  | "small_split_heredocs" =>
    let (text, bodies) := splitHeredocs (← wordsTable j) (← str j "command").toList
    return Json.mkObj [("text", toJson (String.ofList text)),
      ("bodies", toJson (bodies.map fun (p, b) => #[p, String.ofList b]))]
  | "small_refuse_command" =>
    let machine ← strs j "machine"
    let root ← (j.getObjValAs? (Option (Array String)) "root")
    let base ← strs j "base"
    let r := refuseCommand (← wordsTable j) (← homeTable j)
      (fun f => machine.contains (String.ofList f)) (root.map fun a => compsOf a.toList)
      (compsOf base) 5 (← str j "command").toList
    return toJson (refusalName r)
  | "small_ws_resolve" =>
    let r := wsResolve (compsOf (← strs j "root")) (← bool j "exists") (← str j "path").toList
    return match r with | some cs => compsJson cs | none => Json.null
  | "small_stops_at" =>
    let steps ← (← j.getObjValAs? (Array (Array Json)) "steps").toList.mapM fun s => do
      let n ← (s[0]!).getNat?
      let b ← (s[1]!).getBool?
      pure (n, b)
    return toJson (stopsAt steps 0 0 0)
  | "small_new_evidence" =>
    -- Fold over the results of one tool: which were new evidence.
    let tool ← str j "tool"
    let results ← strs j "results"
    let (_, out) := results.foldl (fun (acc : List (String × String) × List Bool) r =>
      let c : Tools.FailedWrite.Call := ⟨.other, tool, none, r, true, true, false, true⟩
      let isNew := Tools.FailedWrite.newEvidence acc.1 c
      ((tool, Tools.FailedWrite.evidenceText r) :: acc.1, acc.2 ++ [isNew])) ([], [])
    return toJson out
  | "small_facts" => return facts
  | _ => throw s!"unknown function {fn}"

end AutoSE.SmallModels.Json
