/-
The dashboard's approval paths (`src/gui/bridge.py`, DR-044, DR-048, DR-050, DR-053, DR-057):
`_ask`, `resolve_approval`, `interrupt`/`_deny_pending`, `set_yolo`, `_review_plan`,
`add_allowance`, `_add_workspace_allowance`, `revoke_allowance`, `_rules_for`, `close_session`.

The bridge is a state value and every method a function on it. Threads are made explicit:
`_ask` is split into its decision (`askDecide`), parking a call (`park`) and the waiter waking
(`wake`), so an HTTP request that lands between two of those steps is an ordinary sequence of
operations. The workspace's rules are the value `AllowanceFile.rules()` returns at that moment
(already re-checked). `kept` logs every `_keep_allowances` call: the session id and the rules
handed to `Session.keep_allowances`. Allowance labels in reasons are abstracted to "standing".
-/
import AutoSEModel.Approval.Offer
import AutoSEModel.Approval.Gate

namespace AutoSE.Approval.Bridge

open AutoSE.Approval
open AutoSE.Approval.Gate (Decision)

structure Pending where
  id : Nat
  req : Req
  decision : Option Decision
  deriving DecidableEq, Repr, Inhabited

/-- A plan waiting for review: `some true` once approved, `some false` once stopped. -/
structure PlanPending where
  decision : Option Bool
  deriving DecidableEq, Repr, Inhabited

structure Live where
  id : Nat
  unattended : Bool := false
  /-- `session.stop_requested`. -/
  stopped : Bool := false
  running : Bool := true
  /-- `_Live.allowances`, a dict by key in insertion order. -/
  allowances : List Allow := []
  pending : List Pending := []
  plan : Option PlanPending := none
  deriving DecidableEq, Repr, Inhabited

structure Bridge where
  yolo : Bool := false
  lives : List Live := []
  /-- The workspace's rules as `AllowanceFile.rules()` reads them now. -/
  ws : List Allow := []
  /-- Every `_keep_allowances(live)`: the session and the rules it was handed. -/
  kept : List (Nat × List Allow) := []
  deriving DecidableEq, Repr, Inhabited

def stopReason : String := "the user stopped this run before the call was made"
def yoloReason : String := "YOLO mode: the user lets every call run without asking"
def unattendedReason : String := "unattended run: a call needs a person"
def timeoutReason : String := "nobody answered in the dashboard in time, so the call was refused"

/-! ## Dict helpers -/

/-- `d[a.key] = a`: replace in place, or append. -/
def putA (l : List Allow) (a : Allow) : List Allow :=
  if l.any (·.key == a.key) then l.map (fun x => if x.key == a.key then a else x) else l ++ [a]

/-- `d.pop(key, None)`. -/
def popA (l : List Allow) (key : String) : List Allow := l.filter (·.key != key)

def findLive (b : Bridge) (lid : Nat) : Option Live := b.lives.find? (·.id == lid)

def updLive (b : Bridge) (lid : Nat) (f : Live → Live) : Bridge :=
  { b with lives := b.lives.map (fun l => if l.id == lid then f l else l) }

/-! ## Rules and `_ask` -/

/-- `_rules_for(live, workspace)`: its own rules and the workspace's; none at all when nobody
watches the run (GHSA-v5qj-6p4g-8jr9). -/
@[py_mirror "gui.bridge.SessionBridge._rules_for"]
def rulesFor (b : Bridge) (live : Live) (ws : Option (List Allow) := none) : List Allow :=
  if live.unattended then [] else live.allowances ++ ws.getD b.ws

/-- The decision `_ask` reaches before parking, or `none` when it parks the call. -/
@[py_mirror "gui.bridge.SessionBridge._ask"]
def askDecide (url : Url) (b : Bridge) (live : Live) (r : Req) : Option Decision :=
  if live.stopped then some (Decision.deny stopReason)
  else if b.yolo && !live.unattended then some (Decision.allow yoloReason)
  else if live.unattended then some (Decision.deny unattendedReason)
  else match standingFor url r (rulesFor b live) with
    | some _ => some (Decision.allow "standing")
    | none => none

/-- `_ask` parks the call: `live.pending[pending.id] = pending`. -/
def park (b : Bridge) (lid pid : Nat) (r : Req) : Bridge :=
  updLive b lid (fun l => { l with pending := l.pending ++ [⟨pid, r, none⟩] })

/-- The waiter wakes: pops the call and reads its decision (none = timed out). A yes read in
a run the person asked to stop is a refusal (GHSA-v5qj-6p4g-8jr9). -/
def wake (b : Bridge) (lid pid : Nat) : Decision × Bridge :=
  let d := ((findLive b lid).bind (fun l => l.pending.find? (·.id == pid))).bind (·.decision)
  let d := d.getD (Decision.deny timeoutReason)
  let stopped := ((findLive b lid).map (·.stopped)).getD false
  (if d.approved && stopped then Decision.deny stopReason else d,
   updLive b lid (fun l => { l with pending := l.pending.filter (·.id != pid) }))

/-- `wake` before the fix: the decision as written. -/
def wakeBefore (b : Bridge) (lid pid : Nat) : Decision × Bridge :=
  let d := ((findLive b lid).bind (fun l => l.pending.find? (·.id == pid))).bind (·.decision)
  (d.getD (Decision.deny timeoutReason),
   updLive b lid (fun l => { l with pending := l.pending.filter (·.id != pid) }))

/-- `_review_plan` before parking: YOLO approves at once, unless nobody is watching. -/
@[py_mirror "gui.bridge.SessionBridge._review_plan"]
def reviewDecide (b : Bridge) (live : Live) : Option Bool :=
  if b.yolo && !live.unattended then some true else none

/-! ## Answering -/

def answerIf (p : Pending → Bool) (d : Decision) (ps : List Pending) : List Pending :=
  ps.map (fun q => if p q then { q with decision := some d } else q)

def keep (b : Bridge) (lid : Nat) : Bridge :=
  match findLive b lid with
  | some l => { b with kept := b.kept ++ [(lid, l.allowances)] }
  | none => b

/-- The session holding the waiting call `pid`. -/
def holderOf (b : Bridge) (pid : Nat) : Option Live := b.lives.find? (·.pending.any (·.id == pid))

def stripS (s : String) : String := String.ofList (strip s.toList)

/-- `resolve_approval(approval_id, approved, reason, scope)`. -/
@[py_mirror "gui.bridge.SessionBridge.resolve_approval"]
def resolveApproval (url : Url) (b : Bridge) (pid : Nat) (approved : Bool) (reason : String)
    (scope : String) : Except String Bridge :=
  if scope != "once" && scope != "session" then .error "bad scope"
  else match holderOf b pid with
    | none => .error "that approval is no longer waiting for an answer"
    | some holder =>
      -- The first answer stands: a stop's refusal, a timeout or another tab (GHSA-v5qj).
      if ((holder.pending.find? (·.id == pid)).bind (·.decision)).isSome then
        .error "that approval is no longer waiting for an answer"
      else if approved && holder.stopped then .error "this run was stopped, so the call is refused"
      else
      let standing : Except String (Option (List Allow)) :=
        if approved && scope == "session" then
          match offerFor url ((holder.pending.find? (·.id == pid)).map (·.req) |>.getD default) with
          | .error _ => .error "this call can only be allowed once"
          | .ok every => .ok (some every)
        else .ok none
      match standing with
      | .error e => .error e
      | .ok std =>
        let b1 := match std with
          | some every =>
            keep (updLive b holder.id (fun l =>
              { l with allowances := every.foldl putA l.allowances })) holder.id
          | none => b
        let d := if approved then
            Decision.allow (if stripS reason = "" then "the user approved this call" else stripS reason)
          else
            Decision.deny (if stripS reason = "" then "the user declined this call in the dashboard"
              else stripS reason)
        -- `pending.decision = …`: only while it is still unanswered.
        let b2 := updLive b1 holder.id (fun l =>
          { l with pending := answerIf (·.id == pid) d l.pending })
        match std with
        | none => .ok b2
        | some _ =>
          match findLive b2 holder.id with
          | none => .ok b2
          | some h2 =>
            let rules := rulesFor b2 h2
            let covered (q : Pending) : Bool :=
              q.id != pid && q.decision == none && (standingFor url q.req rules).isSome
            .ok (updLive b2 holder.id (fun l =>
              { l with pending := answerIf covered (Decision.allow "standing") l.pending }))

/-- `resolve_approval` before GHSA-v5qj-6p4g-8jr9: it wrote the decision whatever it held. -/
def resolveApprovalBefore (url : Url) (b : Bridge) (pid : Nat) (approved : Bool) (reason : String)
    (scope : String) : Except String Bridge :=
  if scope != "once" && scope != "session" then .error "bad scope"
  else match holderOf b pid with
    | none => .error "that approval is no longer waiting for an answer"
    | some holder =>
      let standing : Except String (Option (List Allow)) :=
        if approved && scope == "session" then
          match offerFor url ((holder.pending.find? (·.id == pid)).map (·.req) |>.getD default) with
          | .error _ => .error "this call can only be allowed once"
          | .ok every => .ok (some every)
        else .ok none
      match standing with
      | .error e => .error e
      | .ok std =>
        let b1 := match std with
          | some every =>
            keep (updLive b holder.id (fun l =>
              { l with allowances := every.foldl putA l.allowances })) holder.id
          | none => b
        let d := if approved then
            Decision.allow (if stripS reason = "" then "the user approved this call" else stripS reason)
          else
            Decision.deny (if stripS reason = "" then "the user declined this call in the dashboard"
              else stripS reason)
        -- `pending.decision = …`: written whatever it held before.
        let b2 := updLive b1 holder.id (fun l =>
          { l with pending := answerIf (·.id == pid) d l.pending })
        match std with
        | none => .ok b2
        | some _ =>
          match findLive b2 holder.id with
          | none => .ok b2
          | some h2 =>
            let rules := rulesFor b2 h2
            let covered (q : Pending) : Bool :=
              q.id != pid && q.decision == none && (standingFor url q.req rules).isSome
            .ok (updLive b2 holder.id (fun l =>
              { l with pending := answerIf covered (Decision.allow "standing") l.pending }))

/-- `_deny_pending(live, reason)`: every call still waiting is refused. -/
def denyPending (b : Bridge) (lid : Nat) (reason : String) : Bridge :=
  updLive b lid (fun l => { l with
    pending := answerIf (·.decision == none) (Decision.deny reason) l.pending,
    plan := l.plan.map (fun p => if p.decision == none then ⟨some false⟩ else p) })

/-- `interrupt(session_id)`: ask the run to stop, then refuse what is waiting. -/
@[py_mirror "gui.bridge.SessionBridge.interrupt"]
def interrupt (b : Bridge) (lid : Nat) : Except String Bridge :=
  match findLive b lid with
  | none => .error "not open"
  | some l =>
    if !l.running then .error "nothing is running in this session"
    else .ok (denyPending (updLive b lid (fun l => { l with stopped := true })) lid stopReason)

/-- `set_yolo(enabled)`. -/
@[py_mirror "gui.bridge.SessionBridge.set_yolo"]
def setYolo (b : Bridge) (enabled : Bool) : Bridge :=
  if !enabled then { b with yolo := false }
  else { b with yolo := true, lives := b.lives.map (fun l =>
    if l.unattended then l else
    { l with pending := answerIf (·.decision == none) (Decision.allow yoloReason) l.pending,
             plan := l.plan.map (fun p => if p.decision == none then ⟨some true⟩ else p) }) }

/-- `SessionBridge.__init__`: YOLO starts off whatever was configured. -/
@[py_mirror "gui.bridge.SessionBridge.__init__"]
def init (lives : List Live) (ws : List Allow) : Bridge := { yolo := false, lives, ws, kept := [] }

/-- `_require_scope`. -/
@[py_mirror "gui.bridge._require_scope"]
def requireScope (scope : String) : Bool := scope == "session" || scope == "workspace"

/-- `_add_workspace_allowance(standing, session_id)`: the file gains the rule (re-checked
first; a rule that would not come back as written is refused), the asking session's own copy
moves out, and every waiting call it covers in any session is answered. -/
@[py_mirror "gui.bridge.SessionBridge._add_workspace_allowance"]
def addWorkspace (url : Url) (b : Bridge) (asking : Option Nat) (rule : Allow) :
    Except String Bridge :=
  match recheckRule url rule.tool rule.pattern with
  | .error _ => .error "refused"
  | .ok _ =>
    let ws' := b.ws.filter (·.key != rule.key) ++ [rule]
    let b1 := { b with ws := ws' }
    let b2 := match asking.bind (findLive b1) with
      | some l => if l.allowances.any (·.key == rule.key) then
          keep (updLive b1 l.id (fun l => { l with allowances := popA l.allowances rule.key })) l.id
        else b1
      | none => b1
    let answerOne (one : Live) : Live :=
      let covered (q : Pending) : Bool :=
        q.decision == none && (standingFor url q.req (rulesFor b2 one (some ws'))).isSome
      { one with pending := answerIf covered (Decision.allow "standing") one.pending }
    .ok { b2 with lives := b2.lives.map answerOne }

/-- `add_allowance(tool, pattern, session_id, scope)`. -/
@[py_mirror "gui.bridge.SessionBridge.add_allowance"]
def addAllowance (url : Url) (b : Bridge) (lid : Nat) (tool pattern scope : String) :
    Except String Bridge :=
  if !requireScope scope then .error "bad scope"
  else match allowanceForRule url tool pattern with
    | .error _ => .error "refused"
    | .ok rule =>
      if scope == "workspace" then addWorkspace url b (some lid) rule
      else match findLive b lid with
        | none => .error "not open"
        | some l0 =>
          -- GHSA-v5qj-6p4g-8jr9: a rule is not consent for a scheduled or watched run.
          if l0.unattended && l0.running then .error "unattended" else
          let b1 := keep (updLive b lid (fun l => { l with allowances := putA l.allowances rule })) lid
          match findLive b1 lid with
          | none => .ok b1
          | some l1 =>
            let rules := rulesFor b1 l1
            let covered (q : Pending) : Bool :=
              q.decision == none && (standingFor url q.req rules).isSome
            .ok (updLive b1 lid (fun l =>
              { l with pending := answerIf covered (Decision.allow "standing") l.pending }))

/-- **DR-047.c21.** The dashboard refuses to add a session rule to a scheduled or watched
run while it runs (409); once it has finished, the person's own next prompt is attended and a
rule may be added again. -/
@[dr_claim "DR-047.c21"]
theorem no_rule_for_an_unattended_run (url : Url) (b : Bridge) (lid : Nat) (tool pattern : String)
    (l : Live) (hl : findLive b lid = some l) (hu : l.unattended = true) (hr : l.running = true) :
    ∃ e, addAllowance url b lid tool pattern "session" = .error e := by
  unfold addAllowance
  by_cases hs : requireScope "session" = true
  · simp only [hs, Bool.not_true, Bool.false_eq_true, if_false]
    cases allowanceForRule url tool pattern with
    | error _ => exact ⟨_, rfl⟩
    | ok rule => simp [hl, hu, hr]
  · simp [hs]

/-- `revoke_allowance(allowance_id, session_id, scope)`. -/
@[py_mirror "gui.bridge.SessionBridge.revoke_allowance"]
def revokeAllowance (b : Bridge) (lid : Nat) (key scope : String) : Except String Bridge :=
  if !requireScope scope then .error "bad scope"
  else if scope == "workspace" then
    if b.ws.any (·.key == key) then .ok { b with ws := popA b.ws key } else .error "not allowed"
  else match findLive b lid with
    | none => .error "not open"
    | some l =>
      if !l.allowances.any (·.key == key) then .error "not allowed in this session"
      else .ok (keep (updLive b lid (fun l => { l with allowances := popA l.allowances key })) lid)

end AutoSE.Approval.Bridge
