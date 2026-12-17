/-
The approval gate (DR-012): `ApprovalPolicy`, `ApprovalRequest.summary`, `denial_result`
(`src/logic/common/approval.py`) and the gated path of `ToolExecutor.execute` /
`_resolve_approval` (`src/logic/common/execution.py`).

The executor is modelled as a function from a call to its result and the trace it leaves.
The trace holds the audit events it emits and one effect that is not an event: `handlerRan`,
the moment `_invoke` calls the tool's handler. The gate is an oracle that either decides or
raises; "no gate" is `none`, which the executor replaces with `DenyingApprovalGate`.
-/
import AutoSEModel.Approval.Shell

namespace AutoSE.Approval.Gate

open AutoSE.Approval (Str strip)

/-! ## Policy -/

/-- `APPROVAL_REQUIRED_TOOLS`. -/
def approvalRequired : List String := ["run_command", "web_search", "fetch_url"]

/-- `EDIT_APPROVAL_TOOLS`. -/
def editApproval : List String := ["write_file", "edit_file"]

/-- `ApprovalPolicy`: the set of gated tools. -/
structure Policy where
  tools : List String
  deriving DecidableEq, Repr

@[py_mirror "logic.common.approval.ApprovalPolicy.default"]
def Policy.default : Policy := ⟨approvalRequired⟩

@[py_mirror "logic.common.approval.ApprovalPolicy.resolve"]
def Policy.resolve (requireEditApproval : Bool) : Policy :=
  if requireEditApproval then ⟨approvalRequired ++ editApproval⟩ else Policy.default

@[py_mirror "logic.common.approval.ApprovalPolicy.requires"]
def Policy.requires (p : Policy) (tool : String) : Bool := tool ∈ p.tools

@[py_mirror "logic.common.approval.requires_approval"]
def requiresApproval (tool : String) : Bool := tool ∈ approvalRequired

/-! ## Request, summary, decision -/

/-- An argument value: a string, or anything else (shown as JSON). -/
inductive Val where
  | str (s : String)
  | other
  deriving DecidableEq, Repr

abbrev Args := List (String × Val)

def lookup (args : Args) (k : String) : Option Val := (args.find? (·.1 == k)).map (·.2)

/-- `_SUMMARY_KEYS`. -/
def summaryKeys : List String := ["command", "url", "query", "path"]

/-- The first summary key holding a non-blank string, stripped. -/
def summaryKey (args : Args) (k : String) : Option String :=
  match lookup args k with
  | some (.str s) => if strip s.toList = [] then none else some (String.ofList (strip s.toList))
  | _ => none

/-- `ApprovalRequest.summary`; `none` stands for the JSON dump of every argument. -/
@[py_mirror "logic.common.approval.ApprovalRequest.summary"]
def summary (args : Args) : Option String := summaryKeys.findSome? (summaryKey args)

structure Request where
  tool : String
  args : Args
  deriving DecidableEq, Repr

structure Decision where
  approved : Bool
  reason : String
  deriving DecidableEq, Repr, Inhabited

@[py_mirror "logic.common.approval.ApprovalDecision.deny"]
def Decision.deny (reason : String) : Decision := ⟨false, reason⟩

@[py_mirror "logic.common.approval.ApprovalDecision.allow"]
def Decision.allow (reason : String) : Decision := ⟨true, reason⟩

/-- `denial_result(request, decision)`, with the summary already rendered. -/
@[py_mirror "logic.common.approval.denial_result"]
def denialResult (tool shown : String) (d : Decision) : Str :=
  let reason := strip d.reason.toList
  let detail := if reason = [] then [] else " Reason: ".toList ++ reason ++ ".".toList
  ("Denied: the user did not approve this '" ++ tool ++ "' call (" ++ shown ++ ").").toList ++
    detail ++
    (" The call was not executed. Do not retry it unchanged — proceed another way, or explain " ++
      "what you need approved and why.").toList

/-! ## The executor -/

/-- What a gate does with one request. -/
inductive GateAnswer where
  | decides (d : Decision)
  | raises (message : String)

abbrev Gate := Request → GateAnswer

/-- `DenyingApprovalGate._REASON`. -/
def noGateReason : String :=
  "no approval interface is attached to this run; approval-required tools are refused by default"

/-- The audit events, plus the handler call as an effect. -/
inductive Ev where
  | approvalRequested (tool : String) (args : Args)
  | approvalResolved (tool : String) (approved : Bool) (reason : String)
  | toolCalled (tool : String) (args : Args)
  | handlerRan (tool : String) (args : Args)
  | toolCompleted (tool : String)
  deriving DecidableEq, Repr

structure Call where
  name : String
  args : Args
  parseError : Bool := false
  deriving DecidableEq, Repr

structure Result where
  executed : Bool
  approved : Bool
  /-- The content when the executor itself answered (unknown tool, bad JSON, denial, an argument
  the schema does not offer). The unknown-tool and bad-JSON texts are the placeholders `unknown`
  and `parse` here (partly pinned by `tests/test_tool_executor.py`), and a denial's summary is
  `{…}` when this model cannot render it; the refusal text is exact. -/
  denial : Option Str
  deriving DecidableEq, Repr

/-- `_RESERVED_ARGUMENT_NAMES`. -/
def reserved : List String := ["workspace", "processes"]

/-- The executor's gate (`approval_gate or DenyingApprovalGate()`) answering `r`; a gate that
raises denies. -/
def decisionOf (gate : Option Gate) (r : Request) : Decision :=
  match gate with
  | none => Decision.deny noGateReason
  | some g => match g r with
    | .decides d => d
    | .raises m => Decision.deny ("approval gate failed: " ++ m)

/-- `_resolve_approval`: emit the request, ask, emit the answer. -/
@[py_mirror "logic.common.execution.ToolExecutor._resolve_approval"]
def resolveApproval (gate : Option Gate) (r : Request) : Decision × List Ev :=
  let d := decisionOf gate r
  (d, [.approvalRequested r.tool r.args, .approvalResolved r.tool d.approved d.reason])

/-- The arguments after the dict comprehension that drops reserved names. -/
def filtered (args : Args) : Args := args.filter (fun kv => !reserved.contains kv.1)

/-- What running the handler leaves: `tool_called`, the call itself, `tool_completed`. -/
def runEvents (name : String) (args : Args) : List Ev :=
  [.toolCalled name args, .handlerRan name args, .toolCompleted name]

/-- `_unexpected_arguments`: the refusal of a call naming arguments (`names`, sorted) the schema
(`offered`, in its order) does not offer. -/
def unexpectedText (tool : String) (offered names : List String) : Str :=
  let listed := ", ".intercalate (names.map fun n => "'" ++ n ++ "'")
  let off := if offered = [] then "none" else ", ".intercalate offered
  ("Error: invalid arguments for tool '" ++ tool ++ "': it takes no argument " ++ listed ++
    ". Its arguments are: " ++ off ++ ". Nothing was run; call it again without " ++ listed ++
    ".").toList

/-- `ToolExecutor.execute` for a registry `tools`, a policy and a gate (`None` = no gate). With
`schema = some offered`, a call naming an argument (after the reserved ones are dropped) that
`offered` does not hold is refused before the gate as a precheck refuses (#200, `tool_called` and
`tool_completed` around the refusal, the handler not run; GHSA-r238-5fvh-pr53); `none` leaves the
schema out, as for a call whose arguments all fit it. -/
@[py_mirror "logic.common.execution.ToolExecutor.execute"
  "logic.common.execution.ToolExecutor.__init__"]
def execute (tools : List String) (policy : Policy) (gate : Option Gate) (call : Call)
    (schema : Option (List String) := none) : Result × List Ev :=
  if !tools.contains call.name then (⟨false, true, some "unknown".toList⟩, [])
  else if call.parseError then (⟨false, true, some "parse".toList⟩, [])
  else
    let args := filtered call.args
    let unexpected : List String := match schema with
      | some offered => (args.map (fun kv : String × Val => kv.1)).filter (fun n => !offered.contains n)
      | none => []
    if !unexpected.isEmpty then
      -- Answered as a precheck's refusal is (#200): no approval, the handler not run.
      let offered := schema.getD []
      (⟨true, true, some (unexpectedText call.name offered
        (unexpected.mergeSort fun a b => decide (a ≤ b)))⟩,
        [.toolCalled call.name args, .toolCompleted call.name])
    else if policy.requires call.name then
      let r : Request := ⟨call.name, args⟩
      let d := decisionOf gate r
      let evs := (resolveApproval gate r).2
      if d.approved then (⟨true, true, none⟩, evs ++ runEvents call.name args)
      else (⟨false, false, some (denialResult call.name ((summary args).getD "{…}") d)⟩, evs)
    else (⟨true, true, none⟩, runEvents call.name args)

end AutoSE.Approval.Gate
