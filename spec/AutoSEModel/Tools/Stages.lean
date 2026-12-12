/-
Stage registries and the approval set, as a fact table (`src/logic/workflows/stages.py`,
`src/logic/common/tools/__init__.py`, `src/logic/common/approval.py`), DR-008 and DR-025.

The tables are data copied from the source. `tests/model/test_differential_tools.py` recomputes
each one from the running Python (and, where it is a code shape rather than a value, from the
source text) and compares it with `autose-model tools_facts`, so a change on either side fails a
test.
-/
import AutoSEModel.Tools.Edit

namespace AutoSE.Tools.Stages

/-- `READ_ONLY_TOOL_NAMES`. -/
def readOnlyNames : List String :=
  ["read_file", "list_files", "search_files", "find_files", "git_status", "git_diff", "git_log"]

/-- `GIT_TOOL_NAMES`. -/
def gitNames : List String := ["git_status", "git_diff", "git_log"]

/-- `BACKGROUND_TOOL_NAMES`. -/
def backgroundNames : List String := ["process_output", "stop_process"]

/-- `_shell()`. -/
def shellNames : List String := "run_command" :: backgroundNames

/-- `APPROVAL_REQUIRED_TOOLS`. -/
def approvalRequired : List String := ["run_command", "web_search", "fetch_url"]

/-- `EDIT_APPROVAL_TOOLS`. -/
def editApproval : List String := ["write_file", "edit_file"]

/-- Tools whose handler can change files in the workspace: the two writers, and
`run_command`, which hands its text to a shell (`subprocess.run(command, shell=True,
cwd=<workspace>)`) after `refuse_escaping_command`, a check on paths outside the workspace
only. -/
def writesWorkspace : List String := ["write_file", "edit_file", "run_command"]

structure StageFacts where
  name : String
  tools : List String
  /-- Tool names whose handler the stage's `guard` replaces. -/
  guarded : List String
  deriving DecidableEq, Repr

/-- `STAGES`. -/
@[py_mirror "logic.workflows.stages.StageSpec" "logic.workflows.stages._read_only"]
def stages : List StageFacts :=
  [ ⟨"design", readOnlyNames ++ shellNames, []⟩,
    ⟨"plan", readOnlyNames ++ shellNames, []⟩,
    ⟨"execute", readOnlyNames ++ shellNames ++ ["write_file", "edit_file"], []⟩,
    ⟨"validate", readOnlyNames ++ shellNames ++ ["write_file"], ["write_file"]⟩ ]

def stage (n : String) : StageFacts := (stages.find? (·.name == n)).getD ⟨n, [], []⟩

/-- `StageSpec.can_write`. -/
@[py_mirror "logic.workflows.stages.StageSpec.can_write"]
def canWrite (s : StageFacts) : Bool := s.tools.any (fun t => t == "write_file" || t == "edit_file")

/-- How each assignment to `BaseAgent._tools` in `BaseAgent.__init__` builds its value: the
called function's name. -/
@[py_mirror "logic.common.agent.BaseAgent.__init__" "logic.common.tool.clone_tools"]
def registryAssignments : List String := ["clone_tools", "clone_tools"]

/-- `catalog_subset(*names)` over a catalog holding *builtin*: the names in the order asked, or
the `KeyError` naming every unknown one, their `repr`s sorted and joined (a name asked twice
is listed twice). The registry is a dict, so a name asked twice is in it once, where it was
first asked. `repr` is modelled for
names with no quote or backslash (`'name'`), the only ones the differential test draws. -/
@[py_mirror "logic.common.tools.catalog_subset"]
def catalogSubset (builtin names : List String) : Except String (List String) :=
  let missing := names.filter (fun n => !builtin.contains n)
  if missing.isEmpty then .ok names.eraseDups
  else .error ("unknown built-in tool(s): " ++
    ", ".intercalate ((missing.map fun n => "'" ++ n ++ "'").mergeSort (fun a b => decide (a ≤ b))))

/-- `StageAgent.__init__` builds the registry it passes from `catalog_subset(*spec.tool_names)`. -/
@[py_mirror "logic.workflows.stages.StageAgent.__init__"]
def stageRegistry (s : StageFacts) : List String := s.tools

/-- `ToolExecutor.execute`: a name not in the registry is answered with the unknown-tool
message and its handler is not called. -/
@[py_mirror "logic.common.execution.ToolExecutor.execute"]
def executes (registry : List String) (name : String) : Bool := registry.contains name

/-- `validate_scratch_guard`'s `guarded_write`: the resolved path, as components relative to
the workspace root (`none` when it does not resolve inside), is written only when
`.autose-scratch` is one of its parents. -/
@[py_mirror "logic.workflows.stages.validate_scratch_guard"]
def validateWriteAllowed : Option (List String) → Bool
  | some (".autose-scratch" :: _ :: _) => true
  | _ => false

/-- `write_file`'s first step: a path outside the workspace is refused. -/
inductive WriteTarget where
  | escape | directory | file
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.filesystem.write_file"]
def writeFileWrites : WriteTarget → Bool
  | .escape => false
  | .directory => false
  | .file => true

/-! ## Claims -/

/-- DR-008: every agent's registry is a clone (`clone_tools`), never the catalog itself. -/
@[dr_claim "DR-008.c1"]
theorem registries_are_clones : ∀ a ∈ registryAssignments, a = "clone_tools" := by decide

/-- DR-008: a stage's permissions are enforced by what is in its registry, which the executor
checks before any handler runs, and the validate stage's writer is a guarded handler. -/
@[dr_claim "DR-008.c2"]
theorem permissions_in_handlers :
    (∀ s ∈ stages, ∀ t, t ∉ s.tools → executes (stageRegistry s) t = false) ∧
      "write_file" ∈ (stage "validate").guarded ∧
      validateWriteAllowed (some ["src", "app.py"]) = false := by
  refine ⟨?_, by decide, by decide⟩
  intro s _ t ht
  simp [executes, stageRegistry, ht]

/-- Before #59: DR-008 confines a design stage's writes to the decision-records directory, but its
registry held `run_command`, whose handler ran any shell text that named no path outside the
workspace, so (once approved) it could write any file in the workspace. Kept as the record of the
finding: the registry still holds `run_command`; since #59 the stage's gate runs only read-only
commands (`AutoSE.Tools.ReadOnly.design_stage_writes_nothing`). -/
theorem design_stage_can_write_anywhere_before :
    "run_command" ∈ (stage "design").tools ∧ "run_command" ∈ writesWorkspace ∧
      canWrite (stage "design") = false := by decide

/-- Before #59: DR-008 makes a planning stage read-only, but its registry held `run_command`
(and `stop_process`), and DR-085's refusal list let a script that writes from inside Python
through (`AutoSE.Tools.Slips.script_gap_as_documented`). Kept as the record of the finding;
see `AutoSE.Tools.ReadOnly.planning_stage_read_only`. -/
theorem plan_stage_not_read_only_before :
    "run_command" ∈ (stage "plan").tools ∧ "run_command" ∈ writesWorkspace := by decide

/-- DR-008: the implementation stage has both writers, and each refuses a path that escapes the
workspace. -/
@[dr_claim "DR-008.c5"]
theorem execute_writes_within_workspace :
    canWrite (stage "execute") = true ∧ "edit_file" ∈ (stage "execute").tools ∧
      writeFileWrites .escape = false ∧
      (∀ cap edits, Edit.editFile .escape cap edits = .error .escape) :=
  ⟨by decide, by decide, rfl, fun _ _ => rfl⟩

/-- Before #16: DR-008 said the validation stage had no write tool in its schema at all, but its
registry holds `write_file` (guarded to `.autose-scratch/`). Kept as the record of the finding. -/
theorem validate_has_write_file :
    "write_file" ∈ (stage "validate").tools ∧ canWrite (stage "validate") = true := by decide

/-- DR-008 (amended, #16): the validation stage has no edit tool; its one write tool is guarded,
and the guard writes only a path strictly inside `.autose-scratch/`. -/
@[dr_claim "DR-008.c6"]
theorem validate_writes_only_scratch :
    "edit_file" ∉ (stage "validate").tools ∧
      (stage "validate").tools.filter (· ∈ editApproval) = ["write_file"] ∧
      "write_file" ∈ (stage "validate").guarded ∧
      ∀ p : Option (List String), validateWriteAllowed p = true →
        ∃ rest, rest ≠ [] ∧ p = some (".autose-scratch" :: rest) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro p h
  unfold validateWriteAllowed at h
  split at h
  · exact ⟨_, by simp, rfl⟩
  · exact absurd h (by decide)

/-- DR-025: the three git tools are read-only tools, in every stage's registry, and not
approval-gated under either policy. -/
@[dr_claim "DR-025.c1"]
theorem git_tools_read_only_everywhere :
    ∀ g ∈ gitNames, g ∈ readOnlyNames ∧ (∀ s ∈ stages, g ∈ s.tools) ∧
      g ∉ approvalRequired ∧ g ∉ approvalRequired ++ editApproval := by decide

end AutoSE.Tools.Stages
