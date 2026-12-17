/-
Structural facts about where the approval decisions live, as tables mirrored from the source.
`tests/model/test_differential_approval.py` recomputes every table from `src/` (with `ast`)
and compares it with the one the model exports (`autose-model`, fn `approval_facts`), so a
change in the code that breaks a fact fails a test.
-/
import AutoSEModel.Approval.Gate

namespace AutoSE.Approval.Facts

open AutoSE.Approval.Gate

/-- Modules under `src/` holding a collection literal that names all three gated tools, with
the names it holds. -/
def gatedSetSites : List (String × List String) :=
  [("logic.common.approval", ["fetch_url", "run_command", "web_search"])]

/-- Collection literals in an adapter (`gui`, `tui`) naming any gated or edit-gated tool. -/
def adapterGatedLiterals : List String := []

/-- **DR-012.c1.** The gated set is defined once, in `logic/`, and every policy reads it: no
adapter declares one, and the default policy is exactly it. -/
@[dr_claim "DR-012.c1"]
theorem gated_set_defined_once :
    gatedSetSites.length = 1 ∧ (gatedSetSites.all (·.1.startsWith "logic.")) = true ∧
    adapterGatedLiterals = [] ∧
    (∀ t, Policy.default.requires t = requiresApproval t) ∧
    (∀ t, requiresApproval t = true ↔ t ∈ ["run_command", "web_search", "fetch_url"]) := by
  refine ⟨rfl, by decide +kernel, rfl, fun t => rfl, fun t => by simp [requiresApproval, approvalRequired]⟩

/-- The adapters that answer approvals, and the names each imports from
`logic.common.allowances`. -/
def offerReaders : List (String × List String) :=
  [("gui.bridge", ["Allowance", "allowance_for_rule", "commands_confined", "offer_for", "standing_for"]),
   ("tui.approval", ["Allowance", "offer_for", "standing_for"])]

/-- Adapter modules that split or pattern commands themselves (import `shlex`, or use a private
name of `logic.common.allowances`). -/
def adapterOwnPatternCode : List String := []

/-- **DR-048.c1.** One rule, in `logic/`, read by every adapter: both adapters that answer
approvals take `offer_for` (and `standing_for`) from `logic.common.allowances`, and neither
derives a pattern of its own. -/
@[dr_claim "DR-048.c1"]
theorem one_offer_rule :
    offerReaders.map (·.1) = ["gui.bridge", "tui.approval"] ∧
    offerReaders.all (fun r => "offer_for" ∈ r.2 && "standing_for" ∈ r.2) = true ∧
    adapterOwnPatternCode = [] := by decide +kernel

/-- Every assignment to `SessionBridge._yolo`: the method, and the value (`"False"` or the
expression assigned). -/
def yoloAssignments : List (String × String) :=
  [("__init__", "False"), ("set_yolo", "bool(enabled)")]

/-- Modules under `src/` that mention `_yolo` or `"yolo"` (the state payload). -/
def yoloModules : List String := ["gui.bridge"]

/-- **DR-053.c4 (structure).** YOLO lives only in the bridge's memory: set to `False` at
construction, changed only by `set_yolo`, and named in no other module (so no store writes
it). -/
theorem yolo_only_in_memory :
    yoloAssignments.lookup "__init__" = some "False" ∧
    yoloAssignments.map (·.1) = ["__init__", "set_yolo"] ∧ yoloModules = ["gui.bridge"] := by
  decide +kernel

/-- What the terminal does with the workspace rules file: the attributes it reads on its
`AllowanceFile`, and every `AllowanceFile` method called anywhere under `src/tui`. -/
def tuiAllowanceFileUses : List String := ["for_workspace", "problems", "rules"]

/-- Whether `/tools` (`tui.commands._tools`) lists `workspace_allowed`. -/
def toolsListsWorkspace : Bool := true

/-- **DR-057.c9.** The terminal has no way to add a workspace rule (it never calls
`AllowanceFile.add` or `remove`); it honours the rules and lists them in `/tools`. -/
@[dr_claim "DR-057.c9"]
theorem terminal_reads_workspace_rules :
    "add" ∉ tuiAllowanceFileUses ∧ "remove" ∉ tuiAllowanceFileUses ∧
    "rules" ∈ tuiAllowanceFileUses ∧ toolsListsWorkspace = true := by decide +kernel

/-- Methods that change a session's own rules, and whether each hands them to the session to
save (`_keep_allowances` in the bridge, `_save` in the terminal). -/
def ruleWriters : List (String × Bool) :=
  [("gui.bridge.SessionBridge._add_workspace_allowance", true),
   ("gui.bridge.SessionBridge.add_allowance", true),
   ("gui.bridge.SessionBridge.resolve_approval", true),
   ("gui.bridge.SessionBridge.revoke_allowance", true),
   ("tui.approval.TerminalApprovalGate._decide", true),
   ("tui.approval.TerminalApprovalGate.reset", true)]

/-- Every path that changes a session's rules saves them (DR-057.c1, with `change_saved`). -/
theorem every_rule_writer_saves : ruleWriters.all (·.2) = true := by decide +kernel

end AutoSE.Approval.Facts
