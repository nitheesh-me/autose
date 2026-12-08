/-
The non-interactive JSON adapter (`src/tui/headless.py`, DR-027), at the level of its control
flow: which lines it writes and the exit code it returns, for each way a run can end. How the turn
ended is the oracle; `systemExit` is the `SystemExit` that `exit_cleanly_on_termination` raises on
SIGTERM/SIGHUP (DR-062), and `otherException` any other exception (since #34 the turn's `except`
catches `BaseException`). `none` as the exit code means the exception propagates out of
`run_headless`; since #34 it is raised again after the `error` line is written.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Headless

inductive Line where
  | started | event | warning | error | result
  deriving DecidableEq, Repr

def Line.terminal : Line → Bool
  | .error | .result => true
  | _ => false

inductive RunEnd where
  | turn (succeeded : Bool)
  | autoseError
  | keyboardInterrupt
  | systemExit
  | otherException
  deriving DecidableEq, Repr

structure World where
  promptEmpty : Bool := false
  configError : Bool := false
  ready : Bool := true
  resumeMissing : Bool := false
  sessionFails : Bool := false
  /-- What setting up raised after the `started` line, if anything: a ctrl-c, a SIGTERM or SIGHUP
  (an ordinary exit there too since #34), or an exception from discovery or `Session.from_setup`
  (`.turn _` is read as nothing raised). -/
  setupRaised : Option RunEnd := none
  /-- Events the turn emitted (each one `event` line). -/
  events : Nat := 0
  ending : RunEnd := .turn true
  /-- What `session.close()` raised, if anything: a second ctrl-c, a SIGTERM or SIGHUP while
  background commands are stopped, or an error (`.turn _` is read as nothing raised). -/
  closeEnding : Option RunEnd := none
  /-- Building or writing the `result` line raised an exception that is not AutoSE's (since #34:
  reported, then raised again). `_result` raises nothing else in practice. -/
  resultFails : Bool := false
  deriving Repr

/-- The exit status a failure gives; `none` when the exception is raised again (`_failure`). -/
def endCode : RunEnd → Option Nat
  | .turn s => some (if s then 0 else 1)
  | .autoseError | .keyboardInterrupt => some 1
  | .systemExit | .otherException => none

/-- An exception, not a finished turn. -/
def RunEnd.raised : RunEnd → Bool
  | .turn _ => false
  | _ => true

/-- The last line and the exit, from how the turn ended and what `close()` raised. The first
failure names the error line; any exception that is raised again (`none`) still is. -/
def finish (e : RunEnd) (late : Option RunEnd) (resultFails : Bool) : Line × Option Nat :=
  let late := late.filter RunEnd.raised
  match e, late with
  | .turn _, some l => (.error, endCode l)
  | .turn s, none => if resultFails then (.error, none) else (.result, some (if s then 0 else 1))
  | e, late =>
    (.error, if (endCode e).isNone || (late.bind endCode).isNone && late.isSome then none
             else endCode e)

/-- `run_headless`: the lines written, and the exit code. -/
@[py_mirror "tui.headless.run_headless"]
def run (w : World) : List Line × Option Nat :=
  if w.promptEmpty then ([.error], some 2)
  else if w.configError then ([.error], some 2)
  else if !w.ready then ([.started, .error], some 1)
  else if w.resumeMissing then ([.started, .error], some 2)
  else if w.sessionFails then ([.started, .error], some 2)
  else match w.setupRaised.filter RunEnd.raised with
  | some e => ([.started, .error], if e = .autoseError then some 2 else endCode e)
  | none =>
    let r := finish w.ending w.closeEnding w.resultFails
    (.started :: List.replicate w.events .event ++ [r.1], r.2)

def terminals (ls : List Line) : Nat := (ls.filter Line.terminal).length

theorem finish_terminal (e : RunEnd) (late : Option RunEnd) (rf : Bool) :
    (finish e late rf).1.terminal = true := by
  unfold finish
  dsimp only
  split
  · rfl
  · split <;> rfl
  · rfl

theorem getLast?_cons_concat (a b : Line) (l : List Line) : (a :: (l ++ [b])).getLast? = some b := by
  rw [← List.cons_append, List.getLast?_concat]

/-- DR-027: "exactly one terminal `result` or `error`". Fixed by nitheesh-me/autose#34: for every
ending the model has (before the turn, anything raised while setting up, the turn's result or any
exception from it, anything `close()` raises afterwards, and the result line failing), the stream
has exactly one terminal line, and it is the last line. Not modelled: a signal before the `started`
line (nothing has been written yet), a ctrl-c, SIGTERM or SIGHUP in the instant between setting up
and installing the turn's ctrl-c handler (the exit is still ordinary, so `atexit` stops what is
left), a SIGTERM or SIGHUP while the last line itself is being written, which can leave that line
cut short, and the writer itself: a ctrl-c in the middle of a line defers the
`stop_requested` event it causes until that line is whole, and drops it after the last. -/
@[dr_claim "DR-027.c1"]
theorem one_terminal_line (w : World) :
    terminals (run w).1 = 1 ∧ ((run w).1.getLast?.map Line.terminal) = some true := by
  unfold run terminals
  repeat' split
  all_goals first
    | (simp [List.filter_append, List.filter_cons, Line.terminal, getLast?_cons_concat]; done)
    | skip
  have ht := finish_terminal w.ending w.closeEnding w.resultFails
  generalize finish w.ending w.closeEnding w.resultFails = r at *
  obtain ⟨l, c⟩ := r
  cases l <;> simp_all [List.filter_append, List.filter_cons, Line.terminal, getLast?_cons_concat]

/-- A second SIGTERM while `close()` stops background commands, after a turn that finished: the
stream still ends with an `error` line, and the exit propagates. -/
theorem kill_during_close_ends_with_error :
    run { events := 2, closeEnding := some .systemExit } = ([.started, .event, .event, .error], none) := by
  decide

/-- A SIGTERM while setting up (discovery, a resumed session), after the `started` line: the stream
still ends with an `error` line, and the exit propagates. -/
theorem kill_while_setting_up_ends_with_error :
    run { setupRaised := some .systemExit } = ([.started, .error], none) := by
  decide

/-- The #34 witness, now: a SIGTERM during the turn ends the stream with its `error` line, and the
exit propagates (`none`), so the shell still sees the signal's status. -/
theorem sigterm_ends_with_error :
    run { ending := .systemExit, events := 3 } = ([.started, .event, .event, .event, .error], none) := by
  decide

/-- DR-027: `0` when the turn completed, `1` when it did not (a bound, a stage, no runtime), `2`
when AutoSE could not be configured or started. -/
@[dr_claim "DR-027.c3"]
theorem exit_codes (w : World) :
    (w.promptEmpty = false → w.configError = false → w.ready = true → w.resumeMissing = false →
      w.sessionFails = false → w.setupRaised = none → w.closeEnding = none →
      w.resultFails = false → ∀ s, w.ending = .turn s → (run w).2 = some (if s then 0 else 1)) ∧
    (w.promptEmpty = false → w.configError = false → w.ready = false → (run w).2 = some 1) ∧
    (w.promptEmpty = false → w.configError = false → w.ready = true → w.resumeMissing = false →
      w.sessionFails = false → w.setupRaised = none → w.closeEnding = none →
      w.ending = .autoseError → (run w).2 = some 1) ∧
    (w.configError = true → (run w).2 = some 2) ∧
    (w.promptEmpty = false → w.configError = false → w.ready = true → w.resumeMissing = false →
      w.sessionFails = true → (run w).2 = some 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [run, finish, endCode]

/-! ### The approval gate an unattended run gets -/

inductive Gate where
  | denying
  | auto (authorizedBy : String)
  | explicit
  deriving DecidableEq, Repr

/-- `Session.from_setup`'s choice: the gate given, else `AutoApproveGate` when the config says so,
else (in `Session.__init__`) `DenyingApprovalGate`. -/
@[py_mirror "logic.session.Session.from_setup"]
def gateFor (given : Option Gate) (autoApprove : Bool) (by_ : String) : Gate :=
  match given with
  | some g => g
  | none => if autoApprove then .auto by_ else .denying

@[py_mirror "logic.common.approval.DenyingApprovalGate.request" "logic.common.approval.AutoApproveGate.request"]
def decide? : Gate → Bool × String
  | .denying => (false, "no approval interface is attached to this run; approval-required tools are refused by default")
  | .auto b => (true, "auto-approved for this run by " ++ b)
  | .explicit => (false, "")

/-- DR-027: the headless session is built with no gate, so DR-012's `DenyingApprovalGate` applies
and every approval-required call is refused. -/
@[dr_claim "DR-027.c4"]
theorem headless_denies (by_ : String) : (decide? (gateFor none false by_)).1 = false := rfl

/-- `run_headless`'s attribution: the config's, else the invoking user, else `--json --yes`. -/
def headlessBy (configBy cliBy : String) : String :=
  if configBy != "" then configBy else if cliBy != "" then cliBy else "--json --yes"

/-- The terminal app's (`tui.app`): the config's, else the invoking user. -/
def interactiveBy (configBy user : String) : String := if configBy != "" then configBy else user

/-- DR-027: `--yes` is attributed, recorded as it is interactively: a configured identity is used
by both adapters unchanged, the identity is never empty, and it is in every auto-approval. -/
@[dr_claim "DR-027.c5"]
theorem yes_is_attributed (configBy cliBy user : String) :
    (configBy ≠ "" → headlessBy configBy cliBy = configBy ∧ interactiveBy configBy user = configBy) ∧
    headlessBy configBy cliBy ≠ "" ∧
    (decide? (gateFor none true (headlessBy configBy cliBy))).2 =
      "auto-approved for this run by " ++ headlessBy configBy cliBy := by
  refine ⟨fun h => by simp [headlessBy, interactiveBy, h], ?_, rfl⟩
  unfold headlessBy
  split
  · rename_i h; simpa using h
  · split
    · rename_i h; simpa using h
    · decide

/-! ### The writer -/

inductive Serialised where
  | ok (line : String)
  /-- `json.dumps` (or an object's own `__str__` through `default=str`) raised anything. -/
  | raised
  deriving DecidableEq, Repr

structure Writer where
  out : List String := []
  finished : Bool := false
  deriving DecidableEq, Repr

def warningLine : String := "{\"type\": \"warning\", \"message\": \"an event could not be serialised\"}"

/-- `_writer`'s `write(payload, last=)`. -/
@[py_mirror "tui.headless._writer"]
def write (w : Writer) (s : Serialised) (last : Bool) : Writer :=
  let line := match s with | .ok l => l | .raised => warningLine
  if w.finished then w else { out := w.out ++ [line], finished := last }

/-- DR-027: the writer catches everything when serialising: whatever an object raises, a line is
still written (a warning), and the stream goes on. -/
@[dr_claim "DR-027.c8"]
theorem writer_survives (w : Writer) (s : Serialised) (h : w.finished = false) :
    (write w s false).out.length = w.out.length + 1 ∧ (write w s false).finished = false ∧
    (s = .raised → (write w s false).out.getLast? = some warningLine) := by
  refine ⟨?_, ?_, ?_⟩ <;> cases s <;> simp [write, h]

end AutoSE.Dashboard.Headless
