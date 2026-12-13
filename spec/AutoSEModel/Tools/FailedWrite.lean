/-
The failed-write guard and the no-progress guard of `BaseAgent._iterate`
(`src/logic/common/agent.py`, DR-070).

A call is abstracted to its kind (read-only, `write_file`/`edit_file`, or anything else), its
repeat key (`_repeat_key`, an oracle: `none` when the arguments cannot be serialised) and its
result text, which is the executor's answer and so an oracle input. `executed` records whether
the executor actually ran the handler (`ToolResult.executed`). Before #58 the loop never read
it, which is what DR-070.c5's old witness (`onCallBefore` below) shows.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude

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
  /-- Whether the handler started anything (`ToolResult.started`): false when it returned
  `NothingStarted`, as `run_command` does for its own refusals (#121). -/
  started : Bool := true
  /-- A non-write call refused by the read-only repeat guard (`_check_repeated_call`). -/
  refusedRepeat : Bool := false
  /-- For a write: whether its target file still holds what it held when a write under the
  same key failed (`_file_state` compared with `failed_on`, #120). An oracle: a command left
  running in the background (DR-062) can change the file with no call reaching the loop. -/
  fileSame : Bool := true
  deriving DecidableEq, Repr

/-- `_is_error_result`: the result, left-stripped, first 40 characters, lowercased, starts
with `error`, `refused` or `not run`. Whitespace is Python's (`Py.Str.isSpaceChar`);
lowercasing is ASCII, which decides the same prefixes (no other character lowercases to one of
their letters). -/
@[py_mirror "logic.common.agent._is_error_result"]
def isErrorResult (content : String) : Bool :=
  let head := ((content.toList.dropWhile Py.Str.isSpaceChar).take 40).map Char.toLower
  "error".toList.isPrefixOf head || "refused".toList.isPrefixOf head ||
    "not run".toList.isPrefixOf head

/-- `_MAX_SENDS_OF_A_FAILED_WRITE`. -/
def maxSends : Nat := 3

abbrev Record := List (Key × Nat)

/-- `BACKGROUND_TOOL_NAMES`. -/
def backgroundToolNames : List String := ["process_output", "stop_process"]

/-- `NO_BACKGROUND_PROCESSES`: what `process_output` says when no background command was
started. -/
def noBackgroundProcesses : String :=
  "No command has been started in the background in this session."

/-- `_may_have_changed_files` (#58, #121): a call that is neither a read nor a write may have
changed files when it ran, started something, and is `run_command`, or is a background tool whose result is neither an
error nor the empty listing. -/
@[py_mirror "logic.common.agent._may_have_changed_files"]
def mayHaveChangedFiles (c : Call) : Bool :=
  c.executed && c.started && (c.tool == "run_command" ||
    (backgroundToolNames.contains c.tool && !isErrorResult c.result &&
      c.result != noBackgroundProcesses))

def lookup (r : Record) (k : Key) : Nat := ((r.find? (·.1 == k)).map (·.2)).getD 0

def set (r : Record) (k : Key) (n : Nat) : Record := (k, n) :: r.filter (·.1 != k)

theorem lookup_filter_self (r : Record) (k : Key) : lookup (r.filter (·.1 != k)) k = 0 := by
  unfold lookup
  have h : (r.filter (·.1 != k)).find? (·.1 == k) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
    simp [hx.2]
  simp [h]

/-- What the loop does with one call: the record after it, whether the handler was invoked,
and whether this call ends the stage after the round. -/
structure After where
  record : Record
  ran : Bool
  stop : Bool
  deriving DecidableEq, Repr

/-- A recorded write's entry, dropped when its file no longer holds what it held at the failure
(#120): the send is then a first send again. `fileSame` is read only for a recorded key. -/
def forget (r : Record) (c : Call) : Record :=
  match c.key with
  | some k => if lookup r k != 0 && !c.fileSame then r.filter (·.1 != k) else r
  | none => r

/-- The failed-write part of the `for call in completion.tool_calls` body. Since #58 a call
clears the record only when it may have changed files: a write that ran and did not fail, or a
call `mayHaveChangedFiles` accepts. Since #120 a write whose file changed since its failure
runs again. -/
@[py_mirror "logic.common.agent.BaseAgent._iterate" "logic.common.agent.BaseAgent._file_state"]
def onCall (r : Record) (c : Call) : After :=
  match c.kind with
  | .readOnly => ⟨r, !c.refusedRepeat, false⟩
  | .other =>
    if c.refusedRepeat then ⟨r, false, false⟩
    else if mayHaveChangedFiles c then ⟨[], true, false⟩
    else ⟨r, true, false⟩
  | .write =>
    let r := forget r c
    let sends := match c.key with | some k => lookup r k | none => 0
    let cleared := if c.executed then [] else r
    match c.key with
    | some k =>
      if sends != 0 then ⟨set r k (sends + 1), false, decide (sends + 1 ≥ maxSends)⟩
      else if isErrorResult c.result then ⟨set r k 1, true, false⟩
      else ⟨cleared, true, false⟩
    | none => if isErrorResult c.result then ⟨r, true, false⟩ else ⟨cleared, true, false⟩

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

theorem forget_fresh (r : Record) (c : Call) (h : ∀ k, c.key = some k → lookup r k = 0) :
    forget r c = r := by
  unfold forget
  cases hk : c.key with
  | none => rfl
  | some k => simp [h k hk]

theorem forget_same (r : Record) (c : Call) (hs : c.fileSame = true) : forget r c = r := by
  unfold forget; cases c.key <;> simp [hs]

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
  have hf := forget_fresh r c (fun k' h => by rw [hk] at h; cases h; exact hfresh)
  simp only [onCall, hw, hk, hf, hfresh, herr]
  simp [lookup, set, repeatTally, hk]

/-- DR-070: the first send runs. -/
@[dr_claim "DR-070.c2"]
theorem first_send_runs (r : Record) (c : Call) (k : Key) (hw : c.kind = .write)
    (hk : c.key = some k) (hfresh : lookup r k = 0) : (onCall r c).ran = true := by
  have hf := forget_fresh r c (fun k' h => by rw [hk] at h; cases h; exact hfresh)
  simp only [onCall, hw, hk, hf, hfresh]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  split <;> rfl

/-- DR-070: the second send (the record holds one failed send) is not run, while its file holds
what it held when the first send failed (amended for #120). -/
@[dr_claim "DR-070.c3"]
theorem second_send_refused (r : Record) (c : Call) (k : Key) (hw : c.kind = .write)
    (hk : c.key = some k) (hs : c.fileSame = true) (h1 : lookup r k = 1) :
    (onCall r c).ran = false ∧ lookup (onCall r c).record k = 2 := by
  simp only [onCall, hw, hk, forget_same r c hs, h1]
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
    (hw : c.kind = .write) (hk : c.key = some k) (hs : c.fileSame = true)
    (h2 : lookup (onRound r pre).1 k = 2) (stalled : Nat) (progressed : Bool) :
    (onCall (onRound r pre).1 c).ran = false ∧
      endRound stalled progressed (onRound r (pre ++ c :: post)).2 = .answerWithoutTools := by
  have hf := forget_same (onRound r pre).1 c hs
  have hstop : (onCall (onRound r pre).1 c).stop = true := by
    simp only [onCall, hw, hk, hf, h2]; simp [maxSends]
  refine ⟨by simp only [onCall, hw, hk, hf, h2]; rfl, ?_⟩
  rw [onRound_stop r _ pre c post rfl hstop]; rfl

/-- DR-070: the record is cleared by a write that ran and succeeded, and by a call that may
have changed files (a shell command that started, or a background command read or stopped); a read,
a git query, a write the person denied, and any other call (one the person denied, an unknown
tool name, a web call, a background call that found no process) leave it as it was. -/
@[dr_claim "DR-070.c5"]
theorem record_cleared_only_by_what_can_change_files (r : Record) (c : Call) :
    (c.kind = .write → c.executed = true → isErrorResult c.result = false →
      (∀ k, c.key = some k → lookup r k = 0) → (onCall r c).record = []) ∧
    (c.kind = .write → c.executed = false → isErrorResult c.result = false →
      (∀ k, c.key = some k → lookup r k = 0) → (onCall r c).record = r) ∧
    (c.kind = .other → c.refusedRepeat = false → mayHaveChangedFiles c = true →
      (onCall r c).record = []) ∧
    (c.kind = .other → mayHaveChangedFiles c = false → (onCall r c).record = r) ∧
    (c.kind = .readOnly → (onCall r c).record = r) ∧
    (c.executed = false ∨ c.started = false → mayHaveChangedFiles c = false) ∧
    (c.tool = "run_command" → c.executed = true → c.started = true →
      mayHaveChangedFiles c = true) ∧
    (c.tool ∉ "run_command" :: backgroundToolNames → mayHaveChangedFiles c = false) := by
  refine ⟨fun hw hx he hk => ?_, fun hw hx he hk => ?_, fun ho hr hm => ?_, fun ho hm => ?_,
    fun hr => ?_, fun hx => ?_, fun ht hx hs => ?_, fun ht => ?_⟩
  · have hf := forget_fresh r c hk
    cases hc : c.key with
    | none => simp [onCall, hw, hc, hf, he, hx]
    | some k => simp [onCall, hw, hc, hf, he, hk k hc, hx]
  · have hf := forget_fresh r c hk
    cases hc : c.key with
    | none => simp [onCall, hw, hc, hf, he, hx]
    | some k => simp [onCall, hw, hc, hf, he, hk k hc, hx]
  · simp [onCall, ho, hr, hm]
  · simp only [onCall, ho]
    split <;> simp [hm]
  · simp [onCall, hr]
  · rcases hx with hx | hx <;> simp [mayHaveChangedFiles, hx]
  · simp [mayHaveChangedFiles, hx, hs, ht]
  · simp only [List.mem_cons, not_or] at ht
    simp [mayHaveChangedFiles, backgroundToolNames, ht.1]
    intro h; simp_all [backgroundToolNames]

/-- The loop as it was before #58: every call that is neither read-only nor a write and is not
refused as a repeat cleared the record, and so did every write whose result was not an error,
whether or not anything ran. -/
def onCallBefore (r : Record) (c : Call) : After :=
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

/-- The witness #58 was filed with. Before the fix, a `run_command` the user denied (not
executed) cleared the record, and the same failing edit sent again ran a second time.
DR-070.c5 named only a write that succeeds and a shell command that runs. -/
theorem denied_command_clears_record :
    let k : Key := ("edit_file", "{\"edits\": [], \"path\": \"t.py\"}")
    let denied : Call := { kind := .other, tool := "run_command", key := some ("run_command", "x"),
                           result := "Denied: the user did not approve this 'run_command' call",
                           executed := false }
    let r1 := (onCallBefore [] (failing k)).record
    let r2 := (onCallBefore r1 denied).record
    lookup r1 k = 1 ∧ denied.executed = false ∧ (onCallBefore r2 (failing k)).ran = true := by
  decide +kernel

/-- The same input now: the denied command leaves the record, and the second send of the
failing edit is refused without running. So is it after an unknown tool name, a `fetch_url`
that ran, a `process_output` that found no background command, and a write the person
denied. -/
example :
    let k : Key := ("edit_file", "{\"edits\": [], \"path\": \"t.py\"}")
    let denied : Call := { kind := .other, tool := "run_command", key := some ("run_command", "x"),
                           result := "Denied: the user did not approve this 'run_command' call",
                           executed := false }
    let unknown : Call := { kind := .other, tool := "delete_file", key := some ("delete_file", "y"),
                            result := "Error: unknown tool 'delete_file'", executed := false }
    let fetched : Call := { kind := .other, tool := "fetch_url", key := some ("fetch_url", "z"),
                            result := "Error: refusing to fetch a loopback address" }
    let waited : Call := { kind := .other, tool := "process_output", key := none,
                           result := noBackgroundProcesses }
    let deniedWrite : Call := { kind := .write, tool := "write_file",
                                key := some ("write_file", "o"),
                                result := "Denied: the user did not approve this 'write_file' call",
                                executed := false }
    let r1 := (onCall [] (failing k)).record
    (onCall (onCall r1 denied).record (failing k)).ran = false ∧
      (onCall (onCall r1 unknown).record (failing k)).ran = false ∧
      (onCall (onCall r1 fetched).record (failing k)).ran = false ∧
      (onCall (onCall r1 waited).record (failing k)).ran = false ∧
      (onCall (onCall r1 deniedWrite).record (failing k)).ran = false := by
  decide +kernel

/-- DR-070: a write the user denies is never recorded: `denial_result` starts with `Denied:`,
which `_is_error_result` does not count as an error. -/
@[dr_claim "DR-070.c6"]
theorem denial_not_recorded (r : Record) (c : Call) (k : Key) (rest : String)
    (hw : c.kind = .write) (hk : c.key = some k) (hfresh : lookup r k = 0)
    (hd : c.result = "Denied: the user did not approve this '" ++ rest) :
    isErrorResult c.result = false ∧ lookup (onCall r c).record k = 0 := by
  have he : isErrorResult c.result = false := by
    rw [hd]; simp [isErrorResult, String.toList_append, List.isPrefixOf, Py.Str.isSpaceChar]
  refine ⟨he, ?_⟩
  have hf := forget_fresh r c (fun k' h => by rw [hk] at h; cases h; exact hfresh)
  simp only [onCall, hw, hk, hf, hfresh, he]
  cases c.executed <;> simp_all [lookup]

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

/-- Whether the loop counted a write call that it handed to the executor as a change before #119
(`changes_made += 1`, on the revert path and the success path): any result `_is_error_result`
does not call an error. The loop never read `executed`. -/
def countsAsChangeBefore (c : Call) : Bool := c.kind == .write && !isErrorResult c.result

/-- Whether the loop counts a write call that it handed to the executor as a change: since #119
only one the executor ran (`result.executed`) whose result is not an error. A call that did not
run also skips the revert check and leaves the read tallies as they were. -/
@[py_mirror "logic.common.agent.BaseAgent._iterate"]
def countsAsChange (c : Call) : Bool := c.kind == .write && c.executed && !isErrorResult c.result

/-- The witness #119 was filed with. `requires_changes` says finishing "without one successful
write_file/edit_file" is a failure to do the job. With edits gated, a write the user denies is
handed to the executor, which runs nothing (`executed = false`) and answers `Denied: …`. That is
not an error result, so the loop counted it as a change and the stage was never told it changed
no file. -/
theorem denied_write_counts_as_change :
    let denied : Call := { kind := .write, tool := "write_file",
                           key := some ("write_file", "{\"content\": \"x = 1\\n\", \"path\": \"a.py\"}"),
                           result := "Denied: the user did not approve this 'write_file' call",
                           executed := false }
    denied.executed = false ∧ (onCall [] denied).ran = true ∧ countsAsChangeBefore denied = true := by
  decide +kernel

/-- `requires_changes`: a write counts as a change only when the executor ran it and its result
is not an error. A denied write (the witness above) no longer counts. -/
@[dr_claim "CODE.requires-changes"]
theorem change_needs_a_write_that_ran (c : Call) :
    countsAsChange c = true ↔
      c.kind = .write ∧ c.executed = true ∧ isErrorResult c.result = false := by
  unfold countsAsChange
  cases hk : c.kind <;> cases hx : c.executed <;> cases he : isErrorResult c.result <;> simp

example :
    let denied : Call := { kind := .write, tool := "write_file",
                           key := some ("write_file", "{\"content\": \"x = 1\\n\", \"path\": \"a.py\"}"),
                           result := "Denied: the user did not approve this 'write_file' call",
                           executed := false }
    countsAsChange denied = false := by
  decide +kernel

/-- The loop before #120: it never compared the file, so every resend was treated as if the file
still held what it held at the failure. -/
def onCallBefore120 (r : Record) (c : Call) : After := onCall r { c with fileSame := true }

/-- The witness #120 was filed with. The refusal says "No file has changed since". Before the
fix the loop's only evidence was the calls it saw; a background command (DR-062) started earlier
keeps running between calls and can rewrite the file with no call reaching the loop. Here the
edit fails while the file is at version 0; the background command takes it to version 1; the
same edit, which would now succeed, was refused as if nothing changed, and its third send ended
the stage. -/
theorem background_change_unseen :
    let k : Key := ("edit_file", "{\"edits\": [{\"new_str\": \"a = 2\", \"old_str\": \"a = 1\"}], \"path\": \"t.py\"}")
    let failedAt : Nat := 0
    let now : Nat := failedAt + 1  -- the background command rewrote t.py; no call says so
    let r1 := (onCallBefore120 [] (failing k)).record
    let second := onCallBefore120 r1 (failing k)
    second.ran = false ∧ failedAt ≠ now ∧ (onCallBefore120 second.record (failing k)).stop = true := by
  decide +kernel

/-- The same input now: the file no longer holds what it held at the failure, so the second send
runs. Had it failed again, the third send would be a second send against the new content, and
refused, not the end of the stage. -/
example :
    let k : Key := ("edit_file", "{\"edits\": [{\"new_str\": \"a = 2\", \"old_str\": \"a = 1\"}], \"path\": \"t.py\"}")
    let r1 := (onCall [] (failing k)).record
    let second := onCall r1 { failing k with fileSame := false }
    let third := onCall second.record (failing k)
    second.ran = true ∧ lookup second.record k = 1 ∧ third.ran = false ∧ third.stop = false := by
  decide +kernel

/-- DR-070 as amended for #120: a send of a recorded write is refused exactly while its file
still holds what it held when the write failed. -/
@[dr_claim "DR-070.c9"]
theorem resend_refused_only_while_file_same (r : Record) (c : Call) (k : Key)
    (hw : c.kind = .write) (hk : c.key = some k) (hr : lookup r k ≠ 0) :
    (onCall r c).ran = !c.fileSame := by
  cases hs : c.fileSame
  · have hf : forget r c = r.filter (·.1 != k) := by
      simp [forget, hk, hs, hr]
    simp only [onCall, hw, hk, hf, lookup_filter_self]
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    split <;> rfl
  · have hf := forget_same r c hs
    simp only [onCall, hw, hk, hf]
    simp [hr]

/-- DR-070.c8: a write is refused only on facts the loop checked: the same call failed before
(its record is not empty) and its file still holds what it held then. "No file has changed"
is read as the write's own file (`fileSame`). Outside the model: a `write_file` that failed on a
folder above the file (a file where a folder should be, a folder it may not write) and that a
background command then fixes is still refused, since `_file_state` looks at the file only. -/
@[dr_claim "DR-070.c8"]
theorem refusal_states_checked_facts (r : Record) (c : Call) (k : Key) (hw : c.kind = .write)
    (hk : c.key = some k) (hn : (onCall r c).ran = false) :
    lookup r k ≠ 0 ∧ c.fileSame = true := by
  by_cases h0 : lookup r k = 0
  · rw [first_send_runs r c k hw hk h0] at hn; cases hn
  · refine ⟨h0, ?_⟩
    rw [resend_refused_only_while_file_same r c k hw hk h0] at hn
    simpa using hn

/-- The loop of this PR without the `started` flag, that is, with #58 fixed and #121 not: it
could not tell a `run_command` its own checks refused from one that started, and treated every
one the handler returned from as started. (On the witness below it agrees with `onCallBefore`,
the loop on `verified-se` before both fixes.) -/
def onCallBefore121 (r : Record) (c : Call) : After := onCall r { c with started := true }

/-- The witness #121 was filed with. Before the fix, a `run_command` its own checks refused (a
missing `cwd`, a path outside the workspace) ran no shell command, yet cleared the record, and
the same failing edit ran a second time. (`executed` is true: the executor did call the
handler.) DR-070.c5 is now proved by `record_cleared_only_by_what_can_change_files`. -/
theorem refused_command_clears_record :
    let k : Key := ("edit_file", "{\"edits\": [], \"path\": \"t.py\"}")
    let refused : Call := { kind := .other, tool := "run_command",
                            key := some ("run_command", "{\"command\": \"echo hi\", \"cwd\": \"nope\"}"),
                            result := "Error: working directory not found: nope",
                            started := false }
    let r1 := (onCallBefore121 [] (failing k)).record
    let r2 := (onCallBefore121 r1 refused).record
    lookup r1 k = 1 ∧ isErrorResult refused.result = true ∧
      (onCallBefore121 r2 (failing k)).ran = true := by
  decide +kernel

/-- The same input now: the refused command leaves the record and the repeat is refused. A
command that started and timed out still clears it. -/
example :
    let k : Key := ("edit_file", "{\"edits\": [], \"path\": \"t.py\"}")
    let refused : Call := { kind := .other, tool := "run_command",
                            key := some ("run_command", "{\"command\": \"echo hi\", \"cwd\": \"nope\"}"),
                            result := "Error: working directory not found: nope",
                            started := false }
    let timedOut : Call := { kind := .other, tool := "run_command",
                             key := some ("run_command", "{\"command\": \"sleep 9\"}"),
                             result := "Error: command timed out after 1 seconds and was stopped." }
    let r1 := (onCall [] (failing k)).record
    (onCall (onCall r1 refused).record (failing k)).ran = false ∧
      (onCall (onCall r1 timedOut).record (failing k)).ran = true := by
  decide +kernel

end AutoSE.Tools.FailedWrite
