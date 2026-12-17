/-
The terminal's approval gate (`src/tui/approval.py`, `TerminalApprovalGate`): `request` and
`_decide`. The prompt is an oracle: the line typed, or `none` for EOF / ctrl-c. The workspace's
rules are what `AllowanceFile.rules()` returns at this question.
-/
import AutoSEModel.Approval.Rules
import AutoSEModel.Approval.Gate
import AutoSEModel.Approval.Bridge

namespace AutoSE.Approval.Tui

open AutoSE.Approval
open AutoSE.Approval.Gate (Decision)

def allowOnce : List String := ["y", "yes", "ok", "okay", "sure", "run", "allow"]
def allowAlways : List String := ["a", "always", "all"]
def denyWords : List String := ["n", "no", "nope", "deny", "skip", "cancel", "stop"]

/-- `reply.lower().rstrip(".!,")` (ASCII lower case). -/
def keywordOf (reply : String) : String :=
  String.ofList ((reply.toLower.toList.reverse.dropWhile (fun c => c == '.' || c == '!' || c == ',')).reverse)

structure TuiGate where
  /-- `_always_allow`, by key in insertion order. -/
  always : List Allow := []
  /-- How many times `_save` handed the rules to the session. -/
  saves : Nat := 0
  deriving DecidableEq, Repr

/-- What `_decide` printed besides the decision: a once-only note, with why. -/
inductive Said where
  | nothing | onceNote (why : Once) | willRunUnasked | sentToModel
  deriving DecidableEq, Repr

/-- `_decide(request, answer)`. An empty line refuses (GHSA-v5qj-6p4g-8jr9). -/
@[py_mirror "tui.approval.TerminalApprovalGate._decide"]
def decide (url : Url) (g : TuiGate) (r : Req) (answer : String) : Decision × TuiGate × Said :=
  let reply := String.ofList (strip answer.toList)
  let keyword := keywordOf reply
  if reply = "" then (Decision.deny "the user pressed Enter without answering", g, .nothing)
  else if keyword ∈ allowOnce then (Decision.allow "the user approved this call", g, .nothing)
  else if keyword ∈ allowAlways then
    match offerFor url r with
    | .error why => (Decision.allow "the user approved this call", g, .onceNote why)
    | .ok every =>
      (Decision.allow "the user allowed calls like this for the rest of this session",
       { always := every.foldl Bridge.putA g.always, saves := g.saves + 1 }, .willRunUnasked)
  else if keyword ∈ denyWords then (Decision.deny "the user declined this call", g, .nothing)
  else (Decision.deny ("the user declined this call and said: " ++ reply), g, .sentToModel)

/-- `request(request)`: a stop refuses; standing rules (the session's, then the workspace's as
read now) answer; else the person is asked (`none` = EOF or ctrl-c). `stopNow` is the stop flag
read again once the prompt returns: a stop asked while it was up refuses too
(GHSA-j6r3-9hgm-fmq4). -/
@[py_mirror "tui.approval.TerminalApprovalGate.request"
  "tui.approval.TerminalApprovalGate._workspace"
  "tui.approval.TerminalApprovalGate._refuse_stopped"]
def request (url : Url) (g : TuiGate) (stopped : Bool) (wsNow : List Allow) (r : Req)
    (answer : Option String) (stopNow : Bool := false) : Decision × TuiGate × Bool :=
  if stopped then (Decision.deny "the user stopped this run before the call was made", g, false)
  else match standingFor url r (g.always ++ wsNow) with
    | some _ => (Decision.allow "standing", g, false)
    | none => match answer with
      | none => (Decision.deny "the user interrupted the approval prompt", g, true)
      | some a =>
        if stopNow then (Decision.deny "the user stopped this run before the call was made", g, true)
        else let (d, g', _) := decide url g r a; (d, g', true)

/-- `request` before GHSA-j6r3-9hgm-fmq4: the stop flag was read only before the prompt. -/
def requestBefore (url : Url) (g : TuiGate) (stopped : Bool) (wsNow : List Allow) (r : Req)
    (answer : Option String) : Decision × TuiGate × Bool :=
  if stopped then (Decision.deny "the user stopped this run before the call was made", g, false)
  else match standingFor url r (g.always ++ wsNow) with
    | some _ => (Decision.allow "standing", g, false)
    | none => match answer with
      | none => (Decision.deny "the user interrupted the approval prompt", g, true)
      | some a => let (d, g', _) := decide url g r a; (d, g', true)

/-- **DR-048.c9.** In the terminal, `a` on a call with no offer runs it once, adds nothing,
and says why the next one will still ask. -/
@[dr_claim "DR-048.c9"]
theorem always_without_offer_runs_once (url : Url) (g : TuiGate) (r : Req) (why : Once)
    (h : offerFor url r = .error why) :
    decide url g r "a" = (Decision.allow "the user approved this call", g, .onceNote why) := by
  have h1 : String.ofList (strip "a".toList) = "a" := by decide +kernel
  have h2 : keywordOf "a" = "a" := by decide +kernel
  simp only [decide, h1, h2]
  simp [allowOnce, allowAlways, h]

/-- **DR-057.c6 (terminal).** The terminal gate asks nothing when the session's rules plus the
workspace's rules, as read at this question, cover the call. -/
theorem terminal_uses_both (url : Url) (g : TuiGate) (wsNow : List Allow) (r : Req) (a : Allow)
    (h : standingFor url r (g.always ++ wsNow) = some a) (ans : Option String) :
    request url g false wsNow r ans = (Decision.allow "standing", g, false) := by
  simp [request, h]

theorem terminal_uses_both_example :
    (request noUrl { always := [⟨"run_command", "pip install x"⟩] } false
      [⟨"run_command", "pytest"⟩] ⟨"run_command", some "pytest", none, none⟩ none).2.2 = false ∧
    (request noUrl { always := [⟨"run_command", "pip install x"⟩] } false
      [⟨"run_command", "pytest"⟩] ⟨"run_command", some "pip install x && pytest", none, none⟩ none).2.2
      = true := by decide +kernel

/-- `_decide` before GHSA-v5qj-6p4g-8jr9: only its first line differs, an empty reply approving. -/
def decideBeforeApproves (answer : String) : Bool :=
  let reply := String.ofList (strip answer.toList)
  reply = "" || keywordOf reply ∈ allowOnce

/-- G1, before the fix: an empty line (a bare Enter, or a newline typed ahead before the panel
appeared) was a yes; the prompt's default was "y". -/
theorem empty_enter_approves_before :
    decideBeforeApproves "" = true ∧ decideBeforeApproves "  " = true := by decide +kernel

/-- **DR-012.c12.** In the terminal, an empty answer refuses the call: a bare Enter, or a
newline typed ahead, never approves it, and adds no allowance. -/
@[dr_claim "DR-012.c12"]
theorem empty_line_refuses (url : Url) (g : TuiGate) (r : Req) (answer : String)
    (h : String.ofList (strip answer.toList) = "") :
    (decide url g r answer).1.approved = false ∧ (decide url g r answer).2.1 = g := by
  simp [decide, h, Decision.deny]

/-! ### ctrl-c while the prompt is up -/

/-- A key the person gives while `Prompt.ask` waits: ctrl-c, or a line ended with Enter. -/
inductive Key where
  | ctrlC
  | line (s : String)
  deriving DecidableEq, Repr

/-- `Prompt.ask(..., default="y")` inside the app's `stop_on_interrupt` (`tui/app.py`): the
first ctrl-c only asks the run to stop (the handler returns, the prompt keeps reading); a second
raises `KeyboardInterrupt` (`none`); an empty line is the default, `"y"`. Returns the stop flag
once the prompt returns, and the answer. Not tagged: `Session.Limits.presses` mirrors the
handler. -/
def promptUnderStop (stopped asked : Bool) : List Key → Bool × Option String
  | [] => (stopped, none)
  | .ctrlC :: ks => if asked then (stopped, none) else promptUnderStop true true ks
  | .line s :: _ => (stopped, some (if String.ofList (strip s.toList) = "" then "y" else s))

/-- ctrl-c at the prompt, then Enter, on `run_command`, before the fix: `requestBefore` read the
stop flag (false) before it showed the prompt; the prompt returned `"y"` with the stop flag now
true, and the call was approved. -/
def ctrlCThenEnterBefore : Bool :=
  let r : Req := ⟨"run_command", some "touch made.txt", none, none⟩
  let (stoppedAfter, ans) := promptUnderStop false false [.ctrlC, .line ""]
  let (d, _, asked) := requestBefore noUrl {} false [] r ans
  asked && stoppedAfter && d.approved

/-- What GHSA-j6r3-9hgm-fmq4 found: a stop asked while the prompt was up, then a bare Enter,
approved the call, and the executor ran it. -/
theorem ctrl_c_then_enter_runs_before : ctrlCThenEnterBefore = true := by decide +kernel

/-- **DR-044.c8.** In the terminal, a stop asked while the approval prompt is up refuses the
call, whatever is typed after it: whenever the person was asked and the stop flag is set when
the prompt returns, `request` does not approve, for every answer. -/
@[dr_claim "DR-044.c8" "DR-044.c6"]
theorem stop_at_the_prompt_refuses (url : Url) (g : TuiGate) (stopped : Bool)
    (wsNow : List Allow) (r : Req) (ans : Option String)
    (asked : (request url g stopped wsNow r ans true).2.2 = true) :
    (request url g stopped wsNow r ans true).1.approved = false := by
  unfold request
  by_cases hst : stopped = true
  · simp [hst, Decision.deny]
  · simp only [hst, Bool.false_eq_true, if_false]
    split
    · simp [request, hst, *] at asked
    · cases ans <;> simp [Decision.deny]

/-- The advisory's keys, now: ctrl-c, then Enter (or `y`), and the call is refused. -/
example :
    let r : Req := ⟨"run_command", some "touch made.txt", none, none⟩
    (List.all [[Key.ctrlC, .line ""], [.ctrlC, .line "y"], [.ctrlC, .line "a"]] fun keys =>
      let (stoppedAfter, ans) := promptUnderStop false false keys
      !(request noUrl {} false [] r ans stoppedAfter).1.approved) = true := by decide +kernel

end AutoSE.Approval.Tui
