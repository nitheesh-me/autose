/-
The non-interactive JSON adapter (`src/tui/headless.py`, DR-027), at the level of its control
flow: which lines it writes and the exit code it returns, for each way a run can end. How the turn
ended is the oracle; `systemExit` is the `SystemExit` that `exit_cleanly_on_termination` raises on
SIGTERM/SIGHUP (DR-062), and `otherException` any exception that is neither an `AutoSEError` nor a
`KeyboardInterrupt`. `none` as the exit code means the exception propagates out of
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
  /-- Events the turn emitted (each one `event` line). -/
  events : Nat := 0
  ending : RunEnd := .turn true
  deriving Repr

/-- `run_headless`: the lines written, and the exit code. -/
@[py_mirror "tui.headless.run_headless"]
def run (w : World) : List Line × Option Nat :=
  if w.promptEmpty then ([.error], some 2)
  else if w.configError then ([.error], some 2)
  else if !w.ready then ([.started, .error], some 1)
  else if w.resumeMissing then ([.started, .error], some 2)
  else if w.sessionFails then ([.started, .error], some 2)
  else
    let body := .started :: List.replicate w.events .event
    match w.ending with
    | .turn s => (body ++ [.result], some (if s then 0 else 1))
    | .autoseError | .keyboardInterrupt => (body ++ [.error], some 1)
    | .systemExit | .otherException => (body ++ [.error], none)

def terminals (ls : List Line) : Nat := (ls.filter Line.terminal).length

theorem getLast?_cons_concat (a b : Line) (l : List Line) : (a :: (l ++ [b])).getLast? = some b := by
  rw [← List.cons_append, List.getLast?_concat]

/-- DR-027: "exactly one terminal `result` or `error`". Fixed by nitheesh-me/autose#34: however
the run ends (a result, an `AutoSEError`, ctrl-c, a SIGTERM or SIGHUP, any other exception, or
before the turn starts), the stream has exactly one terminal line, and it is the last line. -/
@[dr_claim "DR-027.c1"]
theorem one_terminal_line (w : World) :
    terminals (run w).1 = 1 ∧ ((run w).1.getLast?.map Line.terminal) = some true := by
  unfold run terminals
  repeat' split
  all_goals simp [List.filter_append, List.filter_cons, Line.terminal, List.filter_replicate,
    getLast?_cons_concat]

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
      w.sessionFails = false → ∀ s, w.ending = .turn s → (run w).2 = some (if s then 0 else 1)) ∧
    (w.promptEmpty = false → w.configError = false → w.ready = false → (run w).2 = some 1) ∧
    (w.promptEmpty = false → w.configError = false → w.ready = true → w.resumeMissing = false →
      w.sessionFails = false → w.ending = .autoseError → (run w).2 = some 1) ∧
    (w.configError = true → (run w).2 = some 2) ∧
    (w.promptEmpty = false → w.configError = false → w.ready = true → w.resumeMissing = false →
      w.sessionFails = true → (run w).2 = some 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [run]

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
