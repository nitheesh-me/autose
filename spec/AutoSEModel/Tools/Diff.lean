/-
JSON adapters for the `tools_*` cases of `autose-model`, used by
`tests/model/test_differential_tools.py`. Not part of the model.
-/
import AutoSEModel.Tools.EditClaims
import AutoSEModel.Tools.Output
import AutoSEModel.Tools.FailedWrite
import AutoSEModel.Tools.Stages
import AutoSEModel.Tools.Git
import AutoSEModel.Tools.Env
import AutoSEModel.Tools.GitGuard
import AutoSEModel.Tools.Names
import AutoSEModel.Tools.Listing
import AutoSEModel.Tools.SandboxRun

namespace AutoSE.Tools.Diff
open Lean

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k

def errJson : Edit.Err → Json
  | .escape => Json.mkObj [("kind", "escape")]
  | .refused => Json.mkObj [("kind", "refused")]
  | .undecodable => Json.mkObj [("kind", "undecodable")]
  | .fileNotFound => Json.mkObj [("kind", "file_not_found")]
  | .notFile => Json.mkObj [("kind", "not_file")]
  | .missingEdits => Json.mkObj [("kind", "missing_edits")]
  | .notArray => Json.mkObj [("kind", "not_array")]
  | .emptyBatch => Json.mkObj [("kind", "empty_batch")]
  | .tooMany l g => Json.mkObj [("kind", "too_many"), ("limit", toJson l), ("got", toJson g)]
  | .notUtf8 => Json.mkObj [("kind", "not_utf8")]
  | .notObject i => Json.mkObj [("kind", "not_object"), ("index", toJson i)]
  | .notStrings i => Json.mkObj [("kind", "not_strings"), ("index", toJson i)]
  | .emptyOld i => Json.mkObj [("kind", "empty_old"), ("index", toJson i)]
  | .oldNotFound i => Json.mkObj [("kind", "not_found"), ("index", toJson i)]
  | .ambiguous i c => Json.mkObj [("kind", "ambiguous"), ("index", toJson i), ("count", toJson c)]
  | .overlap i j => Json.mkObj [("kind", "overlap"), ("index", toJson i), ("other", toJson j)]
  | .noChange sk p => Json.mkObj [("kind", "no_change"), ("skipped", toJson sk),
      ("present", toJson p)]

def entry (j : Json) : Except String Edit.Entry :=
  match j with
  | .str "not_object" => .ok .notObject
  | .str "not_strings" => .ok .notStrings
  | .arr #[.str o, .str n] => .ok (.pair o.toList n.toList)
  | _ => .error "bad entry"

/-- `{bom, text, cap, edits}`. -/
def editFile (j : Json) : Except String Json := do
  let bom ← j.getObjValAs? Bool "bom"
  let text ← str j "text"
  let cap : Option Nat := match j.getObjValAs? Nat "cap" with | .ok n => some n | .error _ => none
  let edits ← match j.getObjVal? "edits" with
    | .ok (.str "missing") => pure Edit.EditsArg.missing
    | .ok (.str "not_array") => pure .notArray
    | .ok (.str "undecodable") => pure .undecodable
    | .ok (.arr es) => do pure (.array (← es.toList.mapM entry))
    | _ => throw "bad edits"
  let target : Edit.Target := match str j "target" with
    | .ok "escape" => .escape
    | .ok "refused" => .refused
    | .ok "missing" => .missing
    | .ok "not_file" => .notFile
    | .ok "not_utf8" => .file bom none
    | _ => .file bom (some text.toList)
  return match Edit.editFile target cap edits with
    | .error e => Json.mkObj [("error", errJson e)]
    | .ok (w, n, sk) => Json.mkObj [("bom", toJson w.bom), ("text", toJson (String.ofList w.text)),
        ("blocks", toJson n), ("skipped", toJson sk)]

/-- `{max_chars, result, location}`. -/
def preview (j : Json) : Except String Json := do
  let m ← j.getObjValAs? Nat "max_chars"
  let r ← str j "result"
  let loc := match str j "location" with | .ok s => some s.toList | .error _ => none
  let (out, l) := Output.apply (some (Output.floorCap m)) loc r.toList
  return Json.mkObj [("out", toJson (String.ofList out)),
    ("location", match l with | some s => toJson (String.ofList s) | none => Json.null)]

def rotate (j : Json) : Except String Json := do
  let m : Option Nat := match j.getObjValAs? Nat "max" with | .ok n => some n | .error _ => none
  let others ← j.getObjValAs? (Array (Array Nat)) "others"
  let (kept, removed) := Output.rotate m (others.toList.map fun a => (a[0]!, a[1]!))
  return Json.mkObj [("kept", toJson (kept.map (·.2))), ("removed", toJson (removed.map (·.2)))]

def envOf (j : Json) (k : String) : Except String Env.Env := do
  let a ← j.getObjValAs? (Array (Array String)) k
  return a.toList.map fun p => (p[0]!, p[1]!)

def envJson (e : Env.Env) : Json := toJson (e.map fun kv => #[kv.1, kv.2]).toArray

def pathArg (j : Json) : Git.PathArg :=
  match j.getObjVal? "path" with
  | .ok (.str "") => .empty
  | .ok (.str s) => .inside s
  | _ => .escape

def gitRequest (j : Json) : Except String Json := do
  let r ← match ← str j "kind" with
    | "status" => pure Git.Request.status
    | "diff" => do pure (.diff (← j.getObjValAs? Bool "staged") (pathArg j))
    | "log" => do pure (.log (← j.getObjValAs? Int "n") (pathArg j))
    | k => throw s!"bad kind {k}"
  return match Git.request (← j.getObjValAs? Bool "sub") r with
    | .ok a => Json.mkObj [("argv", toJson a)]
    | .error e => Json.mkObj [("error", toJson e)]

/-- A scripted run of one call per round, for the DR-070 guard: `badA`/`badB` (an `edit_file`
that fails), `write` (a `write_file` of fresh content), `read` (`read_file` of one file),
`cmd` (an approved `run_command`), `refusedcmd` (a `run_command` its own checks refuse), `deny` (a `run_command` the person denies), `denyw` (a
`write_file` the person denies), `unknown` (a tool name that does not exist), `fetch` (a
`fetch_url` that runs and is refused), `fetchok` (a `fetch_url` that returns a page), `wait` (`process_output` with no process id), `stopu`
(`stop_process` of an unknown id) and `outside` (`t.py` rewritten by something other than a call, as a
background command does, then a `read_file` of it). `version` counts `t.py`'s rewrites, and
`failedAt` what it was when each recorded write failed: a write's `fileSame` (#120). `background` says what the run's process manager holds:
`none` (no manager), `empty` (nothing started) or `started` (one command started). Returns how many `edit_file` calls ran and whether a
failed write ended the stage. The read-only repeat tally (`_MAX_IDENTICAL_READ_ONLY_CALLS` = 2)
is simulated too, cleared by a successful write. -/
def failedWrites (j : Json) : Except String Json := do
  let calls ← j.getObjValAs? (Array String) "calls"
  let background ← str j "background"
  let mut record : FailedWrite.Record := []
  let mut counts : FailedWrite.Record := []
  let mut edits := 0
  let mut stopped := false
  let mut i := 0
  let mut version := 1
  let mut failedAt : FailedWrite.Record := []
  for c in calls do
    if stopped then break
    i := i + 1
    if c == "outside" then version := version + 1
    let call : FailedWrite.Call ← match c with
      | "badA" => pure { kind := .write, tool := "edit_file", key := some ("edit_file", "A"),
                         result := "Error: edits[0].old_str was not found" }
      | "badB" => pure { kind := .write, tool := "edit_file", key := some ("edit_file", "B"),
                         result := "Error: edits[0].old_str was not found" }
      | "write" => pure { kind := .write, tool := "write_file",
                          key := some ("write_file", toString i), result := "Wrote 1 line(s)" }
      | "read" | "outside" => pure { kind := .readOnly, tool := "read_file",
                                     key := some ("read_file", "t"), result := "x" }
      | "cmd" => pure { kind := .other, tool := "run_command", key := some ("run_command", "e"),
                        result := "hi" }
      | "deny" => pure { kind := .other, tool := "run_command", key := some ("run_command", "d"),
                         result := "Denied: the user did not approve this 'run_command' call",
                         executed := false }
      | "unknown" => pure { kind := .other, tool := "delete_file",
                            key := some ("delete_file", "u"),
                            result := "Error: unknown tool 'delete_file'", executed := false }
      | "refusedcmd" => pure { kind := .other, tool := "run_command",
                               key := some ("run_command", "r"), started := false,
                               result := "Error: working directory not found: nope" }
      | "fetch" => pure { kind := .other, tool := "fetch_url", key := some ("fetch_url", "f"),
                          result := "Error: refused" }
      | "fetchok" => pure { kind := .other, tool := "fetch_url",
                            key := some ("fetch_url", "ok"), result := "Example Domain." }
      | "wait" => pure { kind := .other, tool := "process_output", key := none,
                         result := match background with
                           | "none" => "Error: nothing in this run can keep a command running"
                           | "empty" => FailedWrite.noBackgroundProcesses
                           | _ => "Background processes in this session:" }
      | "stopu" => pure { kind := .other, tool := "stop_process",
                          key := some ("stop_process", "u"), result := "Error: no process p999999" }
      | "denyw" => pure { kind := .write, tool := "write_file", key := some ("write_file", "no"),
                          result := "Denied: the user did not approve this 'write_file' call",
                          executed := false }
      | x => throw s!"bad call {x}"
    let refused := call.kind != .write &&
      (match call.key with | some k => FailedWrite.lookup counts k + 1 > 2 | none => false)
    if call.kind != .write then
      counts := FailedWrite.repeatTally counts call
    let fileSame := match call.key with
      | some k => FailedWrite.lookup failedAt k == version
      | none => true
    let call := { call with refusedRepeat := refused, fileSame := fileSame }
    let a := FailedWrite.onCall record call
    if call.kind == .write && a.ran && FailedWrite.isErrorResult call.result then
      match call.key with
      | some k => failedAt := FailedWrite.set failedAt k version
      | none => pure ()
    if call.tool == "edit_file" && a.ran then edits := edits + 1
    if call.kind == .write && a.ran && !FailedWrite.isErrorResult call.result then counts := []
    record := a.record
    stopped := a.stop
  return Json.mkObj [("edits_run", toJson edits), ("stopped", toJson stopped)]

def facts : Json :=
  Json.mkObj [
    ("read_only", toJson Stages.readOnlyNames), ("git", toJson Stages.gitNames),
    ("background", toJson Stages.backgroundNames),
    ("approval_required", toJson Stages.approvalRequired),
    ("edit_approval", toJson Stages.editApproval),
    ("stages", toJson (Stages.stages.map fun s => Json.mkObj [("name", toJson s.name),
      ("tools", toJson s.tools), ("guarded", toJson s.guarded)])),
    ("registry_assignments", toJson Stages.registryAssignments),
    ("env_sites", toJson (Env.sites.map fun s => Json.mkObj [("function", toJson s.function),
      ("call", toJson s.call), ("env", toJson (match s.env with
        | .stripped => "child_environment()" | .strippedUnbuffered => "_unbuffered_environment()"
        | .strippedGit => "environment" | .strippedReading => "_reading_environment()"
        | .inherited => "none"))])),
    ("matches_name_callers", toJson Names.matchesNameCallers),
    ("matcher_calls", toJson Names.matcherCalls),
    ("skip_directories", toJson Names.skipDirectories),
    ("result_shapes", toJson Names.resultShapes),
    ("path_argument_names", toJson Names.pathArgumentNames),
    ("box_sites", toJson (SandboxRun.boxSites.map fun s => Json.mkObj [
      ("function", toJson s.function), ("call", toJson s.call),
      ("boxed", toJson (match s.boxed with
        | .wrapped => "wrapped" | .callerArgv => "caller_argv" | .plain => "plain")),
      ("windows", toJson s.windows)])),
    ("starts", toJson (SandboxRun.starts.map fun s => Json.mkObj [
      ("function", toJson s.function), ("sandbox_argv", toJson s.sandboxArgv)])),
    ("background_calls", toJson (SandboxRun.backgroundCalls.map fun c => Json.mkObj [
      ("function", toJson c.function), ("passes_root", toJson c.passesRoot)])),
    ("guards", toJson (SandboxRun.guards.map fun g => Json.mkObj [
      ("function", toJson g.function), ("refuses_first", toJson g.refusesFirst)])),
    ("callers", toJson (SandboxRun.callers.map fun c => [c.1, c.2])) ]

/-- A loaded YAML value: a string is a leaf, a list of `[key, value]` pairs a mapping. -/
partial def yOf (j : Json) : Except String Providers.Config.Y := do
  match j with
  | Json.null => return SandboxRun.nullY
  | Json.str s => return .leaf s
  | Json.arr kvs => return .map (← kvs.toList.mapM fun kv => do
      let k ← kv.getArrVal? 0 >>= (·.getStr?)
      return (k, ← yOf (← kv.getArrVal? 1)))
  | _ => throw "a leaf or a list of pairs"

def docOf (j : Json) (k : String) : Except String (List (String × Providers.Config.Y)) := do
  match j.getObjVal? k with
  | .error _ => return []
  | .ok v => return [("sandbox", ← yOf v)]

def sandboxDecide (j : Json) : Except String Json := do
  let mode ← match (← str j "mode") with
    | "auto" => pure SandboxRun.Mode.auto | "require" => pure .require | "off" => pure .off
    | m => throw s!"mode {m}"
  let s : SandboxRun.Settings := ⟨mode, ← j.getObjValAs? Bool "network"⟩
  let probeOf (k : String) : Except String SandboxRun.Probe := do
    match j.getObjValAs? String k with
    | .ok why => return .fails why
    | .error _ => return .works
  let pOn ← probeOf "why_network"
  let pOff ← probeOf "why_no_network"
  let probe : Bool → SandboxRun.Probe := fun n => if n then pOn else pOff
  let check : Option String := (j.getObjValAs? String "check").toOption
  let st := SandboxRun.status s probe
  return Json.mkObj [("active", toJson st.active), ("reason", toJson st.reason),
    ("wrap", toJson (SandboxRun.wrap s probe)),
    ("refusal", toJson (SandboxRun.refusal s probe)),
    ("notice", toJson (SandboxRun.notice s probe)),
    ("run", match SandboxRun.runCommand check s probe with
      | .refused m => Json.mkObj [("refused", toJson m)]
      | .ran b => Json.mkObj [("boxed", toJson b)])]

def sandboxChoose (j : Json) : Except String Json := do
  let c := SandboxRun.chooseSandbox (← j.getObjValAs? Bool "in_workspace") (← docOf j "own")
    (← j.getObjValAs? Bool "exists") (← j.getObjValAs? Bool "same") (← docOf j "overlay")
  return Json.mkObj [("used", toJson c.used.isSome),
    ("ignored", toJson (match c.ignored with
      | .none => "" | .found => "found" | .workspace => "workspace"))]

def eval (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "tools_edit_file" => editFile j
  | "tools_no_change_message" =>
    return toJson (Edit.noChangeMessage (← j.getObjValAs? (List Nat) "skipped") (← str j "path")
      (← j.getObjValAs? Bool "present"))
  | "tools_preview" => preview j
  | "tools_floor_cap" => return toJson (Output.floorCap (← j.getObjValAs? Nat "max_chars"))
  | "tools_safe_name" => return toJson (String.ofList (Output.safeName (← str j "tool").toList))
  | "tools_rotate" => rotate j
  | "tools_is_error_result" => return toJson (FailedWrite.isErrorResult (← str j "content"))
  | "tools_failed_writes" => failedWrites j
  | "tools_counts_as_change" =>
    let c : FailedWrite.Call := { kind := .write, tool := "write_file", key := none,
                                  result := (← str j "result"),
                                  executed := (← j.getObjValAs? Bool "executed") }
    return toJson (FailedWrite.countsAsChange c)
  | "tools_child_env" =>
    return envJson (Env.childEnv String.toUpper (← envOf j "env") (← j.getObjValAs? Bool "unbuffered"))
  | "tools_git_env" => return envJson (Env.gitEnv String.toUpper (← envOf j "env"))
  | "git_reading_env" => return envJson (GitGuard.readingEnv String.toUpper (← envOf j "env"))
  | "git_carried" =>
    let fs ← (← j.getObjValAs? (Array Json) "files").toList.mapM fun f => do
      return ({ inside := ← f.getObjValAs? Bool "inside",
                values := ← f.getObjValAs? (List String) "values" } : GitGuard.CarriedFile)
    return toJson (GitGuard.carriedArgs (← str j "home") fs)
  | "git_read_carried" =>
    let outs ← (← j.getObjValAs? (Array Json) "outs").toList.mapM fun o => do
      match o with
      | .null => return none
      | _ => return some (← (fromJson? o : Except String (List (String × String))))
    return toJson ((GitGuard.readCarriedOut outs).map fun (a, b) => #[a, b])
  | "git_bare_checked" =>
    return toJson (GitGuard.bareAtChecked (← j.getObjValAs? Bool "unreadable")
      (← j.getObjValAs? (List String) "entries"))
  | "git_harden" => return toJson (GitGuard.harden (← j.getObjValAs? (List String) "args"))
  | "git_bare_at" => return toJson (GitGuard.bareAt (← j.getObjValAs? (List String) "entries"))
  | "git_listing" =>
    let l ← str j "listing"
    let names := GitGuard.filterNames l
    return Json.mkObj [("files", toJson (GitGuard.configFiles l)), ("names", toJson names),
      ("pins", toJson (GitGuard.filterPins names))]
  | "git_inside" =>
    return toJson (GitGuard.insideParts (← j.getObjValAs? (List String) "path")
      (← j.getObjValAs? (List String) "root"))
  | "git_workspace_config" =>
    let fs ← j.getObjValAs? (Array Json) "files"
    let files := fs.toList.map fun f => (fromJson? f : Except String (List String)).toOption
    return toJson (GitGuard.workspaceConfig files)
  | "git_program" =>
    let es ← (← j.getObjValAs? (Array Json) "entries").toList.mapM fun e => do
      return ((← e.getObjValAs? String "entry"), (e.getObjValAs? Bool "inside").toOption)
    return toJson (GitGuard.gitProgram es)
  | "git_invoke" =>
    let ran : GitGuard.Ran ← match ← str j "kind" with
      | "not_found" => pure .notFound
      | "timeout" => pure .timedOut
      | "os_error" => pure (.osError (← str j "message"))
      | _ => pure (.exited (← j.getObjValAs? Nat "code") (← str j "out") (← str j "err"))
    let (ok, out) := GitGuard.invoke ran
    return Json.arr #[toJson ok, toJson out]
  | "git_refusal" =>
    return toJson (GitGuard.runGitRefusal (← str j "unconfined") (← j.getObjValAs? Bool "bare")
      (← j.getObjValAs? Bool "git_found")
      ((← j.getObjValAs? Bool "listing_ok"), (← str j "listing"))
      (j.getObjValAs? String "written").toOption (← j.getObjValAs? (List String) "filters"))
  | "tools_git_request" => gitRequest j
  | "tools_dispatch" =>
    let pairs (k : String) : Except String Tools.Args := do
      let a ← j.getObjValAs? (Array (String × Int)) k
      return a.toList
    let schema ← (j.getObjValAs? (Array String) "schema").map Array.toList
    return match Tools.dispatch schema (← pairs "bound") (← pairs "model") with
      | some args => Json.mkObj [("args", toJson (args.map fun kv => (kv.1, kv.2)).toArray)]
      | none => Json.mkObj [("refused", toJson true)]
  | "tools_pattern_escapes" => return toJson (Listing.patternEscapes (← str j "pattern").toList)
  | "tools_git_translate" =>
    let r := Git.translate String.toLower (← j.getObjValAs? Bool "ok") (← str j "output")
    return Json.mkObj [("ok", toJson r.1), ("output", toJson r.2)]
  | "tools_matches_name" =>
    return toJson (Names.matchesName String.toLower (← str j "name") (← str j "pattern"))
  | "tools_facts" => return facts
  | "sandbox_decide" => sandboxDecide j
  | "sandbox_choose" => sandboxChoose j
  | other => throw s!"unknown fn {other}"

end AutoSE.Tools.Diff
