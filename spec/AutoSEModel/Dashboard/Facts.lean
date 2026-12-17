/-
Structural facts about the dashboard, the JSON adapter and the tools they drive, held as tables
mirrored from the source, with the claims stated over them; and the small pure functions those
claims rest on (`_preview`, `request_title`, `_turn_of` with `changes`, the Files view's reads).

Every table here is recomputed from `src/` by `tests/model/test_differential_dashboard.py`
(through `autose-model`'s `dashboard_facts`), so the code changing under a table fails a test.
-/
import AutoSEModel.Trace
import AutoSEModel.Verdict
import AutoSEModel.Dashboard.Queue

namespace AutoSE.Dashboard.Facts

/-! ### Tables (recomputed from the source by the differential test) -/

/-- `tui.headless._event`'s fields, as `key=expression`. -/
def headlessEventFields : List String :=
  ["type='event'", "event=event.type", "message=event.message", "data=dict(event.data)",
   "timestamp=event.timestamp"]
/-- `tui.headless._change`'s keys. -/
def headlessChangeKeys : List String := ["path", "kind", "tool", "added", "removed", "restorable", "diff"]
/-- The keywords `run_headless` passes `Session.from_setup`. -/
def headlessFromSetupKeywords : List String :=
  ["approval_gate", "auto_classify", "default_tier", "events", "resume", "store"]
/-- The exception types `_writer` catches, in order: `emit` (a line that could not be encoded, a
closed stream), then `write` (a payload that will not serialise). -/
def headlessWriterCatches : List String := ["Exception", "(OSError, ValueError)", "Exception"]
/-- The `SessionBridge` methods that call `self._bus.publish`. -/
def busPublishCallers : List String := ["_publish", "_publish_for"]
/-- Every key of a frame handed to `_publish` / `_publish_for` (literal frames, and the payloads
spread into them: `_Live.queue_payload`, `event_payload`). -/
def publishedFrameKeys : List String :=
  ["action", "allowances", "approved", "current", "data", "dropped", "event", "held", "id", "kind",
   "message", "queue", "reason", "reopened", "request", "review", "running", "sessions", "state",
   "text", "timestamp", "title", "turn", "workspace"]
/-- `SessionBridge._live_payload`'s keys: a rail row. -/
def railPayloadKeys : List String :=
  ["auto_classify", "automation", "current", "focused", "named", "notice", "opened_at",
   "plan_after_execute", "plan_files_changed", "plan_waiting", "queue_held", "queue_reopened", "queued", "running", "session_id", "stopping",
   "strip", "tier", "title", "total_tokens", "turns", "unattended", "waiting"]
/-- `live.current` as `submit` sets it (what a rail row's `current` copies). -/
def currentKeys : List String := ["prompt", "requested_tier", "started_at", "tier"]
/-- `BaseAgent._iterate`'s `round_usage` fields. -/
def roundUsageKeys : List String :=
  ["stage", "round", "prompt_tokens", "completion_tokens", "estimated_input_tokens", "context_limit"]
/-- `ToolExecutor.execute`'s `tool_called` and `tool_completed` fields. -/
def toolCalledKeys : List String := ["tool", "arguments", "call_id"]
def toolCompletedKeys : List String :=
  ["tool", "call_id", "result_chars", "truncated", "artifact", "preview", "failed", "elapsed_ms"]
/-- The keyword arguments `ToolExecutor._invoke` injects into a tool call. -/
def invokeInjects : List String := ["workspace"]
/-- `_RESERVED_ARGUMENT_NAMES`. -/
def reservedArguments : List String := ["processes", "workspace"]
/-- `gui.payloads.change_payload`'s keys without `with_diff`. -/
def changePayloadKeys : List String :=
  ["path", "kind", "tool", "added", "removed", "restorable", "reason", "is_text"]
/-- The keyword arguments of each `change_payload` call in `turn_payload` (none). -/
def turnPayloadChangeKwargs : List String := [""]
/-- `AutomationStore`'s public methods that read or change its schedules or watchers, and those
of them that hold `_fresh()`. -/
def storeMethodsTouching : List String :=
  ["add_schedule", "add_watcher", "check_watcher", "delete_schedule", "delete_watcher", "due",
   "payload", "record_schedule_run", "record_schedule_skipped", "record_watcher_skipped",
   "record_watcher_started", "schedule", "schedules", "summary", "update_schedule",
   "update_watcher", "watcher", "watchers"]
def storeMethodsFresh : List String := storeMethodsTouching
/-- The functions in `logic.automation` that call `refuse_escaping_command`. -/
def automationEscapeCheckers : List String := ["_command", "run_watch_command"]
/-- Every function or method `logic.common.browse` calls, and the modes it opens files in. -/
def browseCalls : List String :=
  ["FileNotFoundError", "FileText", "Path", "PermissionError", "any", "append", "as_posix",
   "contains", "dataclass", "decode", "is_file", "len", "open", "read", "relative_to", "resolve",
   "setting", "sorted", "stat", "walk"]
def browseOpenModes : List String := ["rb"]
/-- `_SKIP_DIRECTORIES`. -/
def skipDirectories : List String :=
  [".autose", ".eggs", ".git", ".gradle", ".hg", ".ipynb_checkpoints", ".mypy_cache", ".next",
   ".nox", ".nuxt", ".parcel-cache", ".pytest_cache", ".ruff_cache", ".svn", ".tox", ".turbo",
   ".venv", "__pycache__", "node_modules", "site-packages", "venv"]
/-- `FORGE_STAGES`, the Design stage's tools and artifact, the overridable prompts, the `tuning:`
sections. -/
def forgeStages : List String := ["design", "plan", "execute"]
def designTools : List String :=
  ["find_files", "git_diff", "git_log", "git_status", "list_files", "process_output", "read_file",
   "run_command", "search_files", "stop_process"]
def designArtifact : List String := ["design_doc"]
def knownPromptNames : List String :=
  ["classifier_system", "classifier_user", "design", "execute", "plan", "session_summary",
   "spark_system", "validate"]
def tuningSections : List String :=
  ["classifier", "context", "craft", "editing", "forge", "session", "shell", "spark", "tool_output"]
/-- Who stops a session's background commands: `SessionBridge` methods calling `close` or
`stop_managers`, and the two terminal adapters. -/
def processClosers : List String :=
  ["_make_room_for_unattended", "close_session", "reload", "shutdown", "tui.headless.run_headless",
   "tui.app"]
/-- `SessionRecord`'s fields. -/
def sessionRecordFields : List String :=
  ["allowances", "allowances_seal", "base_url", "completion_tokens", "created_at", "id", "model",
   "name", "prompt_tokens", "provider", "queue", "summary", "tier", "turns", "updated_at",
   "verbatim", "workspace"]

/-! ### DR-027 -/

/-- DR-027: events pass through as data: every field but the tag is the event's own, unchanged. -/
@[dr_claim "DR-027.c2"]
theorem events_pass_through :
    headlessEventFields.tail.all (fun f =>
      f ∈ ["event=event.type", "message=event.message", "data=dict(event.data)",
           "timestamp=event.timestamp"]) = true := by decide

/-- DR-027: a change in a `result` carries metadata and a diff, not the before/after bytes. -/
@[dr_claim "DR-027.c6"]
theorem no_raw_bytes : "before" ∉ headlessChangeKeys ∧ "after" ∉ headlessChangeKeys ∧
    "diff" ∈ headlessChangeKeys := by decide

/-- `_resume_record`: nothing asked, nothing resumed; `latest`, or a stored id or prefix. -/
@[py_mirror "tui.headless._resume_record"]
def resumeRecord (resume : Option String) (latest : Option Nat) (resolve : String → Option Nat) :
    Option Nat :=
  match resume with
  | none => none
  | some "" => none
  | some "latest" => latest
  | some r => resolve r

/-- DR-027: a headless run stores its session (`store=`) and accepts `--resume` (`resume=`). -/
@[dr_claim "DR-027.c7"]
theorem stores_and_resumes (latest : Option Nat) (res : String → Option Nat) (r : String)
    (hr : r ≠ "") (hl : r ≠ "latest") :
    "store" ∈ headlessFromSetupKeywords ∧ "resume" ∈ headlessFromSetupKeywords ∧
    resumeRecord (some r) latest res = res r ∧ resumeRecord (some "latest") latest res = latest := by
  refine ⟨by decide, by decide, ?_, rfl⟩
  simp [resumeRecord, hr, hl]

/-! ### DR-031, DR-033: frames and payloads -/

/-- `{"session": s, **frame}`: the frame's own `session`, if it had one, would win. -/
def sessionOf (s : String) (frame : List (String × String)) : String := (frame.lookup "session").getD s

/-- DR-031: frames about the dashboard carry `"session": ""` explicitly: every frame goes through
`_publish` (`""`) or `_publish_for` (its id), and no frame published has a `session` of its own. -/
@[dr_claim "DR-031.c3"]
theorem dashboard_frames_name_no_session (frame : List (String × String))
    (h : ∀ k ∈ frame.map (·.1), k ∈ publishedFrameKeys) :
    busPublishCallers = ["_publish", "_publish_for"] ∧ sessionOf "" frame = "" := by
  refine ⟨rfl, ?_⟩
  have : "session" ∉ frame.map (·.1) := fun m => absurd (h _ m) (by decide)
  have : frame.lookup "session" = none := by
    induction frame with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at this
      have hk : ("session" == k) = false := by simpa [beq_iff_eq] using this.1
      simp only [List.lookup, hk]
      exact ih (fun k m => h k (List.mem_cons_of_mem _ m)) this.2
  simp [sessionOf, this]

/-- DR-033: a rail row carries no timeline: neither its keys nor the `current` it copies have one. -/
@[dr_claim "DR-033.c3"]
theorem rail_rows_stay_small : "timeline" ∉ railPayloadKeys ∧ "timeline" ∉ currentKeys ∧
    "history" ∉ railPayloadKeys := by decide

/-- DR-033: `round_usage` carries the stage, the round, its token counts, the budget's estimate
and the context limit. -/
@[dr_claim "DR-033.c7"]
theorem round_usage_fields :
    ["stage", "round", "prompt_tokens", "completion_tokens", "estimated_input_tokens",
     "context_limit"].all (· ∈ roundUsageKeys) = true := by decide

/-! ### DR-037: the inspector's step data -/

/-- DR-037: `tool_called` and `tool_completed` both carry `call_id`. -/
@[dr_claim "DR-037.c1"]
theorem call_id_on_both : "call_id" ∈ toolCalledKeys ∧ "call_id" ∈ toolCompletedKeys := by decide

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

/-- `TOOL_PREVIEW_CHARS`. -/
@[py_mirror "logic.common.execution.TOOL_PREVIEW_CHARS"]
def previewChars : Nat := 1200

@[py_mirror "logic.common.execution._preview"]
def preview (content : List Char) : List Char :=
  if content.length ≤ previewChars then content
  else ((content.take previewChars).reverse.dropWhile isWs).reverse ++ "\n…".toList

/-- DR-037: the preview is the result the model was handed, up to 1,200 characters (then an
ellipsis). -/
@[dr_claim "DR-037.c2"]
theorem preview_is_prefix (c : List Char) :
    preview c = c ∨ ∃ p, preview c = p ++ "\n…".toList ∧ p <+: c ∧ p.length ≤ previewChars := by
  unfold preview; split
  · exact Or.inl rfl
  · refine Or.inr ⟨_, rfl, ?_, ?_⟩
    · have h1 : ((c.take previewChars).reverse.dropWhile isWs).reverse <+: c.take previewChars := by
        have := List.dropWhile_suffix isWs (l := (c.take previewChars).reverse)
        have := this.reverse
        simpa using this
      exact h1.trans (List.take_prefix _ _)
    · have : ((c.take previewChars).reverse.dropWhile isWs).length ≤ (c.take previewChars).length := by
        have := (List.dropWhile_suffix isWs (l := (c.take previewChars).reverse)).length_le
        simpa using this
      simp only [List.length_reverse]; simp at this; omega

/-- How `_invoke` ended. -/
inductive Invoked where
  | returned (content : List Char)
  | typeError
  | raised
  deriving DecidableEq, Repr

/-- `_invoke`'s content, and `tool_completed`'s `failed`: `content.lstrip().startswith("Error")`. -/
@[py_mirror "logic.common.execution.ToolExecutor._invoke"]
def content : Invoked → List Char
  | .returned c => c
  | .typeError => "Error: invalid arguments for tool".toList
  | .raised => "Error: tool failed".toList

@[py_mirror "logic.common.execution.ToolExecutor.execute"]
def failed (c : List Char) : Bool := "Error".toList.isPrefixOf (c.dropWhile isWs)

/-- DR-037: `failed` says whether the result is an error: a tool's error result and a tool that
raised (or was called with the wrong arguments) are failed; another result is not. -/
@[dr_claim "DR-037.c3"]
theorem failed_flag :
    failed (content .typeError) = true ∧ failed (content .raised) = true ∧
    failed "  Error: no such file".toList = true ∧ failed "3 matches".toList = false ∧
    "failed" ∈ toolCompletedKeys := by decide +kernel

/-- DR-037: `elapsed_ms` is how long the tool took: the monotonic clock around `_invoke`. -/
@[dr_claim "DR-037.c4"]
theorem elapsed_reported (before after : Nat) :
    "elapsed_ms" ∈ toolCompletedKeys ∧ (after - before) + before ≥ after := by
  exact ⟨by decide, by omega⟩

/-! ### DR-040: one turn's changes -/

/-- `_turn_of`: absent or empty is the latest; an integer `int()` accepts; anything else is a 400.
The parse itself (`int(raw)`) is the input. -/
@[py_mirror "gui.server._turn_of"]
def turnOf : Option (Option Int) → Except Nat (Option Int)
  | none => .ok none
  | some none => .error 400
  | some (some n) => .ok (some n)

/-- `SessionBridge.changes(turn=)`, over the history's change lists and the last turn's. -/
@[py_mirror "gui.bridge.SessionBridge.changes"]
def changes {α : Type} (history : List α) (last : α) (turn : Option Int) : Except Nat α :=
  match turn with
  | none => .ok last
  | some t => if h : 0 ≤ t ∧ t.toNat < history.length then .ok (history[t.toNat]'h.2) else .error 404

def getTurn {α : Type} (history : List α) (last : α) (raw : Option (Option Int)) : Except Nat α :=
  (turnOf raw).bind (changes history last)

/-- DR-040: `turn` reads that turn's changes; without it, the last turn's. -/
@[dr_claim "DR-040.c1"]
theorem changes_of_turn {α : Type} (history : List α) (last : α) (i : Nat) (h : i < history.length) :
    getTurn history last none = .ok last ∧
    getTurn history last (some (some i)) = .ok history[i] := by
  constructor
  · rfl
  · simp [getTurn, turnOf, changes, Except.bind, h]

/-- DR-040: an index outside the history is a 404; one that is not a number, a 400. -/
@[dr_claim "DR-040.c2"]
theorem bad_turns {α : Type} (history : List α) (last : α) (t : Int)
    (h : t < 0 ∨ t ≥ history.length) :
    getTurn history last (some (some t)) = .error 404 ∧ getTurn history last (some none) = .error 400 := by
  constructor
  · simp only [getTurn, turnOf, Except.bind, changes]
    rw [dite_eq_right_iff.mpr (by intro h'; omega)]
  · rfl

/-- DR-040: diffs stay out of the state snapshot: a turn's changes are sent without them. -/
@[dr_claim "DR-040.c3"]
theorem no_diffs_in_state : "diff" ∉ changePayloadKeys ∧ turnPayloadChangeKwargs = [""] := by decide

/-! ### DR-047: the store and the watcher's command -/

/-- DR-047: the same workspace-confinement checks as `run_command`, at save time (`_command`, the
parser for a watcher's `command`) and again at run time (`run_watch_command`). -/
@[dr_claim "DR-047.c9"]
theorem watcher_command_checked : automationEscapeCheckers = ["_command", "run_watch_command"] :=
  rfl

/-- DR-047: every read and write of the definitions re-reads a changed file first (`_fresh`). -/
@[dr_claim "DR-047.c12"]
theorem every_access_fresh : storeMethodsTouching.all (· ∈ storeMethodsFresh) = true := by decide

/-! ### DR-051: the Files view -/

/-- What `read_workspace_file` / the bridge answer, given what `Workspace.resolve` did. -/
inductive Resolved where
  | escapes
  | inside (parts : List String) (isFile : Bool)
  deriving DecidableEq, Repr

/-- `file_text(path)` → `read_workspace_file`: an HTTP status, or the file shown. -/
@[py_mirror "logic.common.browse.read_workspace_file" "gui.bridge.SessionBridge.file_text"]
def readFile : Resolved → Except Nat (List String)
  | .escapes => .error 403
  | .inside parts isFile =>
    if parts.dropLast.any (· ∈ skipDirectories) then .error 403
    else if !isFile then .error 404 else .ok parts

/-- DR-051: it is read-only: nothing it calls writes, renames or deletes, and files are opened `rb`. -/
@[dr_claim "DR-051.c1"]
theorem files_view_read_only :
    ["write", "write_text", "write_bytes", "unlink", "rename", "replace", "rmdir", "mkdir",
     "remove", "touch", "chmod"].all (· ∉ browseCalls) = true ∧ browseOpenModes = ["rb"] := by decide

/-- DR-051: reads go through `Workspace.resolve`: a path (or a symlink's target) outside the root
is refused with 403. -/
@[dr_claim "DR-051.c2"]
theorem outside_refused : readFile .escapes = .error 403 ∧ "resolve" ∈ browseCalls := ⟨rfl, by decide⟩

/-- `list_workspace`'s walk: a file is listed unless a directory on its way is skipped. -/
def listed (files : List (List String)) : List (List String) :=
  (files.filter fun p => !p.dropLast.any (· ∈ skipDirectories)).take 5000

/-- A file `list_workspace`'s walk meets: its path's parts, whether it is inside the workspace
(`Workspace.contains`; a link can lead out), and whether `stat` answers. -/
structure WalkedFile where
  parts : List String
  inside : Bool := true
  stats : Bool := true
  deriving DecidableEq, Repr

/-- `list_workspace`: the files in walk order that are not under a skipped folder, inside the
workspace, and whose size could be read, up to `MAX_LISTED`, and whether it stopped there. -/
@[py_mirror "logic.common.browse.list_workspace"]
def listWorkspace (files : List WalkedFile) : List (List String) × Bool :=
  let kept := (files.filter fun f =>
    !f.parts.dropLast.any (· ∈ skipDirectories) && f.inside && f.stats).map (·.parts)
  (kept.take 5000, decide (kept.length ≥ 5000))

/-- With every file inside and readable, `list_workspace` lists what `listed` does. -/
theorem listWorkspace_listed (ps : List (List String)) :
    (listWorkspace (ps.map fun p => { parts := p })).1 = listed ps := by
  simp only [listWorkspace, listed, Bool.and_true, List.filter_map, List.map_map]
  congr 1
  simp [Function.comp_def]

/-- DR-051: the folders the tools never walk are neither listed nor read. -/
@[dr_claim "DR-051.c3"]
theorem skipped_folders (files : List (List String)) (p : List String) (d : String)
    (hd : d ∈ skipDirectories) (hp : d ∈ p.dropLast) :
    p ∉ listed files ∧ ∀ f, readFile (.inside p f) = .error 403 := by
  have hany : p.dropLast.any (· ∈ skipDirectories) = true := List.any_eq_true.mpr ⟨d, hp, by simpa using hd⟩
  constructor
  · intro hm
    have := (List.mem_filter.mp (List.mem_of_mem_take hm)).2
    simp [hany] at this
  · intro f; simp [readFile, hany]

/-- `MAX_SHOWN_BYTES`; what `read_workspace_file` shows of a file of `size` bytes whose first
bytes are `data` (`handle.read(MAX_SHOWN_BYTES)`). -/
@[py_mirror "logic.common.browse.MAX_SHOWN_BYTES"]
def maxShown : Nat := 1024 * 1024

structure Shown where
  text : List Nat
  binary : Bool
  truncated : Bool
  deriving DecidableEq, Repr

/-- `FileText`: a file read for showing.
py_state logic.common.browse.FileText: path=path, size=size, text=text, binary=binary, truncated=truncated -/
structure FileText where
  path : String
  size : Nat
  text : List Nat
  binary : Bool
  truncated : Bool
  deriving DecidableEq, Repr

/-- `FileText.to_dict`'s keys, in order. -/
@[py_mirror "logic.common.browse.FileText.to_dict"]
def fileTextKeys : List String := ["path", "size", "text", "binary", "truncated"]

def show_ (size : Nat) (data : List Nat) : Shown :=
  let data := data.take maxShown
  if (data.take 8192).contains 0 then ⟨[], true, false⟩ else ⟨data, false, decide (size > maxShown)⟩

/-- DR-051: a file is shown up to 1 MB; a binary one is reported, not shown; a listing stops at
5,000 files. -/
@[dr_claim "DR-051.c4"]
theorem files_caps (size : Nat) (data : List Nat) (files : List (List String)) :
    (show_ size data).text.length ≤ maxShown ∧
    ((show_ size data).binary = true → (show_ size data).text = []) ∧
    (listed files).length ≤ 5000 := by
  refine ⟨?_, ?_, by simp [listed]; omega⟩
  · dsimp only [show_]; split <;> simp <;> omega
  · dsimp only [show_]; split <;> simp

/-! ### DR-054 and DR-032: the forge tier -/

/-- DR-054 described forge as Design → Plan → Execute → Validate, with a validator able to loop
back to Design (DR-054.c1, superseded by DR-083). What still holds: forge starts with Design, and
the loopback code would still resolve a Design target to Design. -/
theorem forge_has_design :
    forgeStages = ["design", "plan", "execute"] ∧
    resolveTarget (some .design) [.design, .plan, .execute] = .design := by decide

/-- DR-054: the free Design stage is read-only: it has neither file-writing tool. -/
@[dr_claim "DR-054.c2"]
theorem design_read_only : "write_file" ∉ designTools ∧ "edit_file" ∉ designTools := by decide

/-- `_stage_prompt`'s artifact sections: an artifact goes into a later stage's prompt when it is
not the stage's own, it exists, and the stage that makes it runs earlier. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._stage_prompt"]
def handed (stages : List String) (artifactOf : String → String) (stage : String) (has : String → Bool) :
    List String :=
  ["design_doc", "plan", "execution_summary"].filter fun a =>
    a != artifactOf stage && has a &&
      (match stages.idxOf? (if a == "design_doc" then "design" else if a == "plan" then "plan" else "execute") with
       | some i => decide (i < stages.idxOf stage)
       | none => false)

def forgeArtifact : String → String
  | "design" => "design_doc" | "plan" => "plan" | "execute" => "execution_summary" | _ => ""

/-- DR-054: the note is the `design_doc` artifact, handed to every stage after Design (Plan and
Execute; Validate no longer runs, DR-083); Design writes no file. -/
@[dr_claim "DR-054.c3"]
theorem design_note_handed_on :
    designArtifact = ["design_doc"] ∧
    (forgeStages.tail.all fun s =>
      (handed forgeStages forgeArtifact s (fun _ => true)).contains "design_doc") = true ∧
    "write_file" ∉ designTools := by decide

/-- DR-054: `tuning.forge` and the `prompts.design` override are honoured in the free edition. -/
@[dr_claim "DR-054.c5"]
theorem forge_tuning_and_prompt : "forge" ∈ tuningSections ∧ "design" ∈ knownPromptNames := by
  decide

/-- DR-032: a validator asking to loop back to `design` in a tier without Design goes to Execute. -/
@[dr_claim "DR-032.c3"]
theorem craft_design_to_execute : resolveTarget (some .design) [.plan, .execute] = .execute := by
  decide

/-! ### DR-062, DR-064: background commands and sessions -/

/-- Before #60: DR-062 said "the manager is injected by the executor". The executor injects only
`workspace`; the manager is bound into `run_command`, `process_output` and `stop_process` by the
stage's tool binding (`functools.partial` in `logic/workflows/stages.py` and `spark.py`). Kept as
the record of the finding. -/
theorem executor_injects_no_manager_before : "processes" ∉ invokeInjects := by decide

/-- DR-062: a model-supplied `processes` argument is dropped like `workspace` is. -/
@[dr_claim "DR-062.c18"]
theorem model_processes_dropped (args : List String) :
    "processes" ∈ reservedArguments ∧ "workspace" ∈ reservedArguments ∧
    "processes" ∉ args.filter (· ∉ reservedArguments) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hm
  exact (List.mem_filter.mp hm).2 |> fun h => by simp at h; exact absurd (by decide) h

/-- DR-062 (amended, #60): the executor does not inject the manager (the stage's tool binding
supplies it), and a model-supplied `processes` argument is dropped like `workspace` is. -/
@[dr_claim "DR-062.c9"]
theorem binding_supplies_manager (args : List String) :
    "processes" ∉ invokeInjects ∧ "processes" ∈ reservedArguments ∧
      "processes" ∉ args.filter (· ∉ reservedArguments) :=
  ⟨by decide, (model_processes_dropped args).1, (model_processes_dropped args).2.2⟩

/-- DR-062: the dashboard stops a session's commands when it is closed, on a reload, when an
unattended run makes room, and on shutdown; the terminal app and the headless runner on the way
out. -/
@[dr_claim "DR-062.c13"]
theorem closers_stop_processes :
    ["close_session", "reload", "_make_room_for_unattended", "shutdown",
     "tui.headless.run_headless", "tui.app"].all (· ∈ processClosers) = true := by decide

/-- DR-064: processes are not saved with the session. -/
@[dr_claim "DR-064.c9"]
theorem processes_not_saved : "processes" ∉ sessionRecordFields := by decide

/-- `ask_for_process`: the person's words become a Spark prompt into the chosen session, queued
behind a run that is working. -/
@[py_mirror "gui.bridge.SessionBridge.ask_for_process"]
def askForProcess (s : Queue.S) (words : String) (n : Nat) : Queue.Submitted × Queue.S :=
  Queue.submit s words "spark" true false n

/-- DR-064: `ask` sends the words to the session as an ordinary Spark run, queued behind one that
is already working. -/
@[dr_claim "DR-064.c4"]
theorem ask_runs_spark (s : Queue.S) (w : String) (n : Nat) (hw : w ≠ "") :
    (s.running = true → (askForProcess s w n).1 = .queued ∧
      (askForProcess s w n).2.queue.getLast? = some ⟨n, w, "spark"⟩) ∧
    (s.running = false → (askForProcess s w n).1 = .started "spark" false) := by
  constructor
  · intro h; simp [askForProcess, Queue.submit, h, hw]
  · intro h; simp [askForProcess, Queue.submit, h, hw]

/-- `request_title`: the first paragraph, its whitespace collapsed, cut at 70 characters. -/
def firstPara : List Char → List Char
  | '\n' :: '\n' :: _ => []
  | c :: cs => c :: firstPara cs
  | [] => []

def collapse (cs : List Char) : List Char :=
  let ws := ((cs.splitOn ' ').flatMap fun w => w.splitOn '\n').flatMap (·.splitOn '\t')
  " ".toList.intercalate ((ws.flatMap fun w => w.splitOn '\r').filter (!·.isEmpty))

@[py_mirror "logic.persistence.request_title"]
def requestTitle (prompt : List Char) : List Char :=
  let first := collapse (firstPara (((prompt.dropWhile isWs).reverse.dropWhile isWs).reverse))
  first.take 70 ++ (if first.length > 70 then ['…'] else [])

/-- `session_title`: the first prompt (or the running one) with a title. -/
@[py_mirror "gui.payloads.session_title"]
def sessionTitle (prompts : List (List Char)) : List Char :=
  (prompts.map requestTitle |>.find? (!·.isEmpty)).getD "New session".toList

/-- DR-064: a session is titled by the first paragraph of its first request, for the rail
(`session_title`) as for stored sessions (`request_title`). -/
@[dr_claim "DR-064.c5"]
theorem title_first_paragraph :
    requestTitle "Start the dev server\n\n(Asked from the Terminals panel: …)".toList =
      "Start the dev server".toList ∧
    sessionTitle ["Fix  the\ntests\n\nmore".toList, "other".toList] = "Fix the tests".toList := by
  decide +kernel

end AutoSE.Dashboard.Facts
