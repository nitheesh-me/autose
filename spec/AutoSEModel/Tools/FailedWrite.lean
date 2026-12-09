/-
The failed-write guard and the no-progress guard of `BaseAgent._iterate`
(`src/logic/common/agent.py`, DR-070).

A call is abstracted to its kind (read-only, `write_file`/`edit_file`, or anything else), its
repeat key (`_repeat_key`, an oracle: `none` when the arguments cannot be serialised) and its
result text, which is the executor's answer and so an oracle input. `executed` records whether
the executor actually ran the handler (`ToolResult.executed`); the loop never reads it, which
is the point of DR-070.c5's refutation below.
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.FailedWrite

abbrev Key := String × String

inductive Kind where
  /-- A name in `READ_ONLY_TOOL_NAMES` (the file readers and the git tools). -/
  | readOnly
  /-- `write_file` or `edit_file`. -/
  | write
  /-- Anything else: `run_command`, the background and network tools, an unknown name. -/
  | other
  deriving DecidableEq, Repr

structure Call where
  kind : Kind
  tool : String
  key : Option Key
  /-- The tool result the loop is handed. -/
  result : String
  /-- Whether the executor ran the handler (false for a denial or an unknown tool). -/
  executed : Bool := true
  /-- A non-write call refused by the read-only repeat guard (`_check_repeated_call`). -/
  refusedRepeat : Bool := false
  deriving DecidableEq, Repr

/-- `_is_error_result`: the result, left-stripped, first 40 characters, lowercased, starts
with `error`, `refused` or `not run`. Lowercasing and whitespace are ASCII here. -/
@[py_mirror "logic.common.agent._is_error_result"]
def isErrorResult (content : String) : Bool :=
  let head := ((content.toList.dropWhile Char.isWhitespace).take 40).map Char.toLower
  "error".toList.isPrefixOf head || "refused".toList.isPrefixOf head ||
    "not run".toList.isPrefixOf head

/-- `_MAX_SENDS_OF_A_FAILED_WRITE`. -/
def maxSends : Nat := 3

abbrev Record := List (Key × Nat)

def lookup (r : Record) (k : Key) : Nat := ((r.find? (·.1 == k)).map (·.2)).getD 0

def set (r : Record) (k : Key) (n : Nat) : Record := (k, n) :: r.filter (·.1 != k)

/-- What the loop does with one call: the record after it, whether the handler was invoked,
and whether this call ends the stage after the round. -/
structure After where
  record : Record
  ran : Bool
  stop : Bool
  deriving DecidableEq, Repr

/-- The failed-write part of the `for call in completion.tool_calls` body. -/
@[py_mirror "logic.common.agent.BaseAgent._iterate"]
def onCall (r : Record) (c : Call) : After :=
  match c.kind with
  | .readOnly => ⟨r, !c.refusedRepeat, false⟩
  | .other => if c.refusedRepeat then ⟨r, false, false⟩ else ⟨[], true, false⟩
  | .write =>
    let sends := match c.key with | some k => lookup r k | none => 0
    match c.key with
    | some k =>
      if sends != 0 then ⟨set r k (sends + 1), false, decide (sends + 1 ≥ maxSends)⟩
      else if isErrorResult c.result then ⟨set r k 1, true, false⟩
      else ⟨[], true, false⟩
    | none => if isErrorResult c.result then ⟨r, true, false⟩ else ⟨[], true, false⟩

/-- The read-only repeat guard's tally, keyed by the same `_repeat_key`. -/
@[py_mirror "logic.common.agent.BaseAgent._check_repeated_call"
  "logic.common.agent.BaseAgent._repeat_key"]
def repeatTally (counts : Record) (c : Call) : Record :=
  match c.key with
  | some k => set counts k (lookup counts k + 1)
  | none => counts

/-- One round: the record carried through, and whether any call ended the stage. -/
def onRound (r : Record) : List Call → Record × Bool
  | [] => (r, false)
  | c :: cs =>
    let a := onCall r c
    let rest := onRound a.record cs
    (rest.1, a.stop || rest.2)

/-! ## The six-round guard -/

/-- `_ANY_NUMBER.sub("<n>", …)`: every run of (ASCII) digits becomes `<n>`. -/
def subDigitsIn : Bool → List Char → List Char
  | _, [] => []
  | inRun, c :: cs =>
    if c.isDigit then
      if inRun then subDigitsIn true cs else '<' :: 'n' :: '>' :: subDigitsIn true cs
    else c :: subDigitsIn false cs

def subDigits (cs : List Char) : List Char := subDigitsIn false cs

/-- What `_is_new_evidence` digests for a result (DR-084): an error result with its numbers
replaced, anything else as it is. Elapsed times and copy names, replaced before this, are
outside the model (the contents here have none). -/
def evidenceText (content : String) : String :=
  if isErrorResult content then String.ofList (subDigits content.toList) else content

/-- `_is_new_evidence`: the (tool, digested result) pair was not seen before. -/
@[py_mirror "logic.common.agent.BaseAgent._is_new_evidence"]
def newEvidence (seen : List (String × String)) (c : Call) : Bool :=
  !seen.contains (c.tool, evidenceText c.result)

/-- `_MAX_STALLED_ROUNDS`. -/
def maxStalled : Nat := 6

inductive RoundEnd where
  | goOn (stalled : Nat)
  /-- Ended as stalled: one request for the answer with tools removed. -/
  | answerWithoutTools
  deriving DecidableEq, Repr

/-- The end of a round: a failed write's last send, or six rounds without progress, ends it. -/
@[py_mirror "logic.common.agent.BaseAgent._answer_without_tools"]
def endRound (stalled : Nat) (progressed writeStop : Bool) : RoundEnd :=
  if writeStop then .answerWithoutTools
  else if progressed then .goOn 0
  else if stalled + 1 < maxStalled then .goOn (stalled + 1)
  else .answerWithoutTools

/-! ## Claims -/

def failing (k : Key) : Call :=
  { kind := .write, tool := "edit_file", key := some k, result := "Error: not found" }

/-- DR-070: a failed write is recorded under its `_repeat_key`, the key the read-only guard
tallies under. -/
@[dr_claim "DR-070.c1"]
theorem recorded_under_repeat_key (r : Record) (c : Call) (k : Key) (hw : c.kind = .write)
    (hk : c.key = some k) (hfresh : lookup r k = 0) (herr : isErrorResult c.result = true) :
    lookup (onCall r c).record k = 1 ∧ lookup (repeatTally [] c) k = 1 := by
  simp only [onCall, hw, hk, hfresh, herr]
  simp [lookup, set, repeatTally, hk]

/-- DR-070: the first send runs. -/
@[dr_claim "DR-070.c2"]
theorem first_send_runs (r : Record) (c : Call) (k : Key) (hw : c.kind = .write)
    (hk : c.key = some k) (hfresh : lookup r k = 0) : (onCall r c).ran = true := by
  simp only [onCall, hw, hk, hfresh]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  split <;> rfl

/-- DR-070: the second send (the record holds one failed send) is not run. -/
@[dr_claim "DR-070.c3"]
theorem second_send_refused (r : Record) (c : Call) (k : Key) (hw : c.kind = .write)
    (hk : c.key = some k) (h1 : lookup r k = 1) :
    (onCall r c).ran = false ∧ lookup (onCall r c).record k = 2 := by
  simp only [onCall, hw, hk, h1]
  simp [lookup, set]

theorem onRound_stop (r : Record) : ∀ (cs : List Call) (pre : List Call) (c : Call)
    (post : List Call), cs = pre ++ c :: post →
    (onCall (onRound r pre).1 c).stop = true → (onRound r cs).2 = true
  | _, [], c, post, rfl, h => by simp [onRound, onRound] at *; simp [h]
  | _, p :: pre, c, post, rfl, h => by
    simp only [List.cons_append, onRound] at *
    rw [onRound_stop _ _ pre c post rfl h]; simp

/-- DR-070: the third send is refused too, and a round that contains it ends the stage the way
a stall does, with one request for the answer and the tools removed. -/
@[dr_claim "DR-070.c4"]
theorem third_send_ends (r : Record) (pre post : List Call) (c : Call) (k : Key)
    (hw : c.kind = .write) (hk : c.key = some k) (h2 : lookup (onRound r pre).1 k = 2)
    (stalled : Nat) (progressed : Bool) :
    (onCall (onRound r pre).1 c).ran = false ∧
      endRound stalled progressed (onRound r (pre ++ c :: post)).2 = .answerWithoutTools := by
  have hstop : (onCall (onRound r pre).1 c).stop = true := by
    simp only [onCall, hw, hk, h2]; simp [maxSends]
  refine ⟨by simp only [onCall, hw, hk, h2]; rfl, ?_⟩
  rw [onRound_stop r _ pre c post rfl hstop]; rfl

/-- DR-070 lists what clears the record: a write that succeeds, and a shell command that runs.
The loop clears it for every call that is neither read-only nor a write and is not refused as a
repeat, whether or not anything ran: here a `run_command` the user denied (not executed) clears
it, and the same failing edit sent again runs a second time. -/
@[dr_refutes "DR-070.c5" 58]
theorem denied_command_clears_record :
    let k : Key := ("edit_file", "{\"edits\": [], \"path\": \"t.py\"}")
    let denied : Call := { kind := .other, tool := "run_command", key := some ("run_command", "x"),
                           result := "Denied: the user did not approve this 'run_command' call",
                           executed := false }
    let r1 := (onCall [] (failing k)).record
    let r2 := (onCall r1 denied).record
    lookup r1 k = 1 ∧ denied.executed = false ∧ (onCall r2 (failing k)).ran = true := by
  decide +kernel

/-- DR-070: a write the user denies is never recorded: `denial_result` starts with `Denied:`,
which `_is_error_result` does not count as an error. -/
@[dr_claim "DR-070.c6"]
theorem denial_not_recorded (r : Record) (c : Call) (k : Key) (rest : String)
    (hw : c.kind = .write) (hk : c.key = some k) (hfresh : lookup r k = 0)
    (hd : c.result = "Denied: the user did not approve this '" ++ rest) :
    isErrorResult c.result = false ∧ lookup (onCall r c).record k = 0 := by
  have he : isErrorResult c.result = false := by
    rw [hd]; simp [isErrorResult, String.toList_append, List.isPrefixOf]
  refine ⟨he, ?_⟩
  simp only [onCall, hw, hk, hfresh, he]
  simp [lookup]

/-- DR-070: a failing write resent with a different argument runs (it is a different key) and,
when it fails the same way, teaches nothing new; six such rounds end the stage. -/
@[dr_claim "DR-070.c7"]
theorem varied_write_caught_by_stall_guard (r : Record) (c : Call) (k : Key)
    (seen : List (String × String)) (hw : c.kind = .write) (hk : c.key = some k)
    (hfresh : lookup r k = 0) (hseen : (c.tool, evidenceText c.result) ∈ seen) :
    (onCall r c).ran = true ∧ newEvidence seen c = false ∧
      (endRound 5 false false = .answerWithoutTools ∧
        ∀ s < 5, endRound s false false = .goOn (s + 1)) := by
  refine ⟨first_send_runs r c k hw hk hfresh, by simp [newEvidence, hseen], rfl, ?_⟩
  intro s hs
  have h6 : s + 1 < 6 := by omega
  simp [endRound, maxStalled, h6]

/-! ## Review findings (#111–#114) -/

/-- Whether the loop counts a write call that it handed to the executor as a change
(`changes_made += 1`, on the revert path and the success path): any result `_is_error_result`
does not call an error. The loop never reads `executed`. -/
@[py_mirror "logic.common.agent.BaseAgent._iterate"]
def countsAsChange (c : Call) : Bool := c.kind == .write && !isErrorResult c.result

/-- `requires_changes` says finishing "without one successful write_file/edit_file" is a failure
to do the job. With edits gated, a write the user denies is handed to the executor, which runs
nothing (`executed = false`) and answers `Denied: …`. That is not an error result, so the loop
counts it as a change and the stage is never told it changed no file. -/
@[dr_refutes "CODE.requires-changes" 119]
theorem denied_write_counts_as_change :
    let denied : Call := { kind := .write, tool := "write_file",
                           key := some ("write_file", "{\"content\": \"x = 1\\n\", \"path\": \"a.py\"}"),
                           result := "Denied: the user did not approve this 'write_file' call",
                           executed := false }
    denied.executed = false ∧ (onCall [] denied).ran = true ∧ countsAsChange denied = true := by
  decide +kernel

/-- DR-070: the refusal says "No file has changed since". The loop's only evidence is the calls
it sees; a background command (DR-062) started earlier keeps running between calls and can
rewrite the file with no call reaching the loop. Here the edit fails while the file is at
version 0; the background command takes it to version 1; the same edit, which would now
succeed, is refused as if nothing changed, and its third send ends the stage. -/
@[dr_refutes "DR-070.c8" 120]
theorem background_change_unseen :
    let k : Key := ("edit_file", "{\"edits\": [{\"new_str\": \"a = 2\", \"old_str\": \"a = 1\"}], \"path\": \"t.py\"}")
    let failedAt : Nat := 0
    let now : Nat := failedAt + 1  -- the background command rewrote t.py; no call says so
    let r1 := (onCall [] (failing k)).record
    let second := onCall r1 (failing k)
    second.ran = false ∧ failedAt ≠ now ∧ (onCall second.record (failing k)).stop = true := by
  decide +kernel

/-- DR-070 clears the record "whenever a shell command runs". A `run_command` that its own
checks refuse (a missing `cwd`, a path outside the workspace) runs no shell command: the handler
returns `Error: …` before starting one. The record is cleared anyway, and the same failing edit
runs a second time. (`executed` is true: the executor did call the handler.) -/
@[dr_refutes "DR-070.c5" 121]
theorem refused_command_clears_record :
    let k : Key := ("edit_file", "{\"edits\": [], \"path\": \"t.py\"}")
    let refused : Call := { kind := .other, tool := "run_command",
                            key := some ("run_command", "{\"command\": \"echo hi\", \"cwd\": \"nope\"}"),
                            result := "Error: working directory not found: nope" }
    let r1 := (onCall [] (failing k)).record
    let r2 := (onCall r1 refused).record
    lookup r1 k = 1 ∧ isErrorResult refused.result = true ∧ (onCall r2 (failing k)).ran = true := by
  decide +kernel

end AutoSE.Tools.FailedWrite
