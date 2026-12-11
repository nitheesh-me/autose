/-
What a turn's end leaves behind:

* the run's stop reason and `succeeded` (`WorkflowOutcome`, `Turn` in `src/logic`);
* the dashboard's queue decision after a turn (`SessionBridge._work`'s `finally`,
  `src/gui/bridge.py`);
* whether the turn, and so its undo journal, is recorded at all (`Session._run`);
* listing stored sessions (`FileSessionStore.list` / `_read`, `src/logic/persistence.py`).
-/
import AutoSEModel.Trace

namespace AutoSE.Outcome

inductive StopReason where
  | completed | cancelled | attemptsExhausted | timeBudgetExhausted | stageFailed
  | stalled | contextThrashing | roundCap | emptyAnswer | outputBudgetExhausted | noResult
  | inferenceFailed | error
  deriving DecidableEq, Repr

def succeeded (r : StopReason) : Bool := r == .completed

/-- How a turn ended, as the bridge sees it: a `Turn` with a stop reason, or an exception. -/
inductive TurnEnd where
  | turn (r : StopReason)
  | raised
  deriving DecidableEq, Repr

/-- `ended_cleanly = turn is not None and turn.succeeded` (since #12). -/
def endedCleanly : TurnEnd → Bool
  | .turn r => succeeded r
  | .raised => false

/-- The card's mark: `"failed"` when the last turn did not succeed and was not cancelled. -/
def markedFailed : TurnEnd → Bool
  | .turn r => !succeeded r && r != .cancelled
  | .raised => false

/-- Whether the next queued prompt starts (queue non-empty, not already held). -/
@[py_mirror "gui.bridge.SessionBridge._work"]
def advances (e : TurnEnd) (held : Bool) : Bool := endedCleanly e && !held

/-- DR-042: a stopped turn holds the queue. -/
theorem stop_holds (h : Bool) : advances (.turn .cancelled) h = false := by
  cases h <;> rfl

/-- DR-042: "After a turn the user stopped, or one that failed, the queue is **held**". Fixed by
nitheesh-me/autose#12: the queue advances only after a turn that succeeded, so a turn the user
stopped, one marked failed on its card, and one that raised all hold it. -/
@[dr_claim "DR-042.c5"]
theorem stopped_or_failed_turn_holds (e : TurnEnd) (h : Bool)
    (hs : e = .turn .cancelled ∨ markedFailed e = true ∨ e = .raised) :
    advances e h = false := by
  rcases hs with rfl | hf | rfl
  · rfl
  · cases e with
    | turn r => cases r <;> simp_all [advances, endedCleanly, markedFailed, succeeded]
    | raised => rfl
  · rfl

/-- And only a succeeded turn advances it. -/
theorem advances_only_after_success (e : TurnEnd) (h : Bool) (ha : advances e h = true) :
    e = .turn .completed := by
  cases e with
  | turn r => cases r <;> simp_all [advances, endedCleanly, succeeded]
  | raised => simp [advances, endedCleanly] at ha

/-- The #12 witness, now held: a turn that hit the loopback cap, or stalled. -/
theorem failed_turn_holds :
    markedFailed (.turn .attemptsExhausted) = true ∧
    advances (.turn .attemptsExhausted) false = false ∧
    advances (.turn .stalled) false = false := by decide

/-! ### Recording the turn (and its undo journal) -/

/-- How the workflow generator ended inside `Session._run`. -/
inductive RunEnd where
  | outcome (r : StopReason)
  /-- `InferenceError` and subclasses (`MalformedToolCallError` after its retries,
  `ProviderContextLengthError`, every network failure per DR-082): not caught by the
  workflows, so they reach `Session._run`. -/
  | inferenceError
  /-- Any other `Exception`. -/
  | otherError
  /-- A `BaseException` that is not an `Exception`: `KeyboardInterrupt` (a second ctrl-c in
  the TUI, a second SIGINT headless) or the generator being closed. -/
  | aborted
  deriving DecidableEq, Repr

/-- `Session._run`: since #9 a `Turn` (holding the journal's changes) is recorded for an
outcome and for any `Exception`, which is then raised again. An abort is not recorded. -/
@[py_mirror "logic.session.Session._run"]
def recordsTurn : RunEnd → Bool
  | .outcome _ | .inferenceError | .otherError => true
  | .aborted => false

/-- The stop reason the recorded turn carries (`failure_stop_reason` for an exception);
`none` when no turn is recorded. -/
@[py_mirror "logic.session.failure_stop_reason"]
def recordedStop : RunEnd → Option StopReason
  | .outcome r => some r
  | .inferenceError => some .inferenceFailed
  | .otherError => some .error
  | .aborted => none

/-- DR-024.c14: a run that raised is recorded (with its journal), as `inference_failed` for a
model call and `error` for anything else, and neither is a success. -/
@[dr_claim "DR-024.c14"]
theorem raised_run_recorded_as_failure :
    recordsTurn .inferenceError = true ∧ recordsTurn .otherError = true ∧
    recordedStop .inferenceError = some .inferenceFailed ∧
    recordedStop .otherError = some .error ∧
    succeeded .inferenceFailed = false ∧ succeeded .error = false := by decide

/-- Where a second ctrl-c lands in a run the TUI started. -/
inductive AbortAt where
  /-- In the run itself: `Session._run` records no turn (`recordsTurn .aborted`). -/
  | inRun
  /-- In the history summary `Session._record` asks for after it appended the turn (#129). -/
  | inSummary
  deriving DecidableEq, Repr

/-- Whether the turn is in `Session._turns` (so `/undo` reaches it) after the abort. -/
def abortRecords : AbortAt → Bool
  | .inRun => recordsTurn .aborted
  | .inSummary => true

/-- `abort_note`: the terminal's line after a second ctrl-c; `App._turn` passes whether
`session.history` grew during the run. -/
@[py_mirror "tui.app.abort_note"]
def abortNote (kept : Bool) : String :=
  if kept then "  aborted — this turn was kept, so /undo can revert what it changed"
  else "  aborted — this turn was not recorded, so /undo cannot reach anything it changed"

/-- DR-024 (amended for #129): an abort in the run records no turn and the terminal says so; an
abort in the history summary comes after the turn was recorded, so it is kept and the terminal
says `/undo` can revert it. -/
@[dr_claim "DR-024.c17"]
theorem abort_note_says_whether_kept :
    abortRecords .inRun = false ∧
    abortNote (abortRecords .inRun) =
      "  aborted — this turn was not recorded, so /undo cannot reach anything it changed" ∧
    abortRecords .inSummary = true ∧
    abortNote (abortRecords .inSummary) =
      "  aborted — this turn was kept, so /undo can revert what it changed" := by
  decide

/-- One run: whether it wrote anything, and how it ended. -/
structure Run where
  wrote : Bool
  ending : RunEnd
  deriving DecidableEq, Repr

/-- The turns a sequence of runs leaves in `Session._turns`. -/
def recorded (runs : List Run) : List Run :=
  runs.filter (fun r => recordsTurn r.ending)

/-- The most recent recorded turn that wrote, which `/undo` reverted before #102. Not a mirror
any more: since #102 `_turn_to_undo` passes over a turn whose changes can never be put back,
and that choice, with DR-024.c11, is modelled and proved in `Session.Journal.turnToUndo`. This
abstraction keeps what #9 is about: which runs become turns at all. -/
def lastChanging (turns : List Run) : Option Run :=
  turns.reverse.find? (·.wrote)

/-- #9: every run that was not aborted is a turn, however else it ended, so in a session with
no abort the most recent turn that wrote is the most recent *run* that wrote. (Until #102 this
was the proof of DR-024.c11; that claim is now proved in `Session.Journal`.) -/
theorem undo_targets_most_recent_writer (runs : List Run)
    (h : ∀ r ∈ runs, r.ending ≠ .aborted) :
    lastChanging (recorded runs) = runs.reverse.find? (·.wrote) := by
  have hr : recorded runs = runs := by
    unfold recorded
    refine List.filter_eq_self.mpr (fun r hm => ?_)
    have := h r hm
    cases hc : r.ending with
    | aborted => exact absurd hc this
    | _ => rfl
  rw [hr]; rfl

/-- The #9 scenario: run 1 wrote and completed, run 2 wrote and then a model call failed.
`/undo` reverts run 2, not run 1. -/
theorem failed_run_is_the_undo_target :
    lastChanging (recorded [⟨true, .outcome .completed⟩, ⟨true, .inferenceError⟩]) =
      some ⟨true, .inferenceError⟩ := by decide

/-- What #9 leaves open: an aborted run (a second ctrl-c) is still not recorded, so `/undo`
after it reverts the run before. The TUI says so when it happens. -/
theorem aborted_run_is_skipped :
    lastChanging (recorded [⟨true, .outcome .completed⟩, ⟨true, .aborted⟩]) =
      some ⟨true, .outcome .completed⟩ := by decide

/-! ### Listing stored sessions -/

/-- A stored file, as far as `_read` can tell. -/
inductive Stored where
  | good
  | unreadableJson        -- `json.JSONDecodeError`
  | notText               -- not UTF-8: `UnicodeDecodeError`, a `ValueError` (found with #11)
  | tooDeep               -- JSON nested past the recursion limit: `RecursionError` (found with #11)
  | tooLong               -- a number over 4300 digits: `ValueError` from `json` (found with #11)
  | loneSurrogate         -- `"\udfff"`: decodes, but cannot be written out (found with #11)
  | notAnObject           -- `isinstance(document, dict)` fails
  | badField              -- `SessionStoreError` from `from_dict`
  | wrongShape            -- e.g. `"turns": [1]`: `AttributeError`/`TypeError` inside `from_dict`
  deriving DecidableEq, Repr

/-- `_read`: `some true` = a record, `some false` = skipped with a note, `none` = raised.
Since #11 every kind of bad file is skipped with a note; nothing raises. -/
def readOne : Stored → Option Bool
  | .good => some true
  | _ => some false

/-- `list()`: every file is read; one exception would escape and fail the whole listing. -/
@[py_mirror "logic.persistence.FileSessionStore.list" "logic.persistence.FileSessionStore._read"]
def listAll (files : List Stored) : Option Nat :=
  (files.mapM readOne).map (fun rs => (rs.filter id).length)

/-- DR-026.c2: "a corrupt or unreadable session costs that session and nothing else — the
listing skips it … rather than failing wholesale". Whatever the files hold, the listing
succeeds and holds exactly the good ones (#11). -/
@[dr_claim "DR-026.c2"]
theorem corruption_costs_one (fs : List Stored) :
    listAll fs = some (fs.filter (· == .good)).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [listAll, List.mapM_cons] at ih ⊢
    cases h : List.mapM readOne fs with
    | none => simp [h] at ih
    | some rs =>
      simp only [h, Option.map_some] at ih
      cases f <;> simp_all [readOne]

/-- The #11 witness, now read: two good files and one of the wrong shape list as two. -/
theorem one_bad_file_costs_only_itself :
    listAll [.good, .good, .wrongShape] = some 2 := rfl

end AutoSE.Outcome
