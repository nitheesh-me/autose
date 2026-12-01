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
  | stalled | contextThrashing | roundCap | emptyAnswer | noResult
  deriving DecidableEq, Repr

def succeeded (r : StopReason) : Bool := r == .completed

/-- How a turn ended, as the bridge sees it: a `Turn` with a stop reason, or an exception. -/
inductive TurnEnd where
  | turn (r : StopReason)
  | raised
  deriving DecidableEq, Repr

/-- `ended_cleanly = turn is not None and turn.stop_reason != "cancelled"`. -/
def endedCleanly : TurnEnd → Bool
  | .turn r => r != .cancelled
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

/-- DR-042: "After a turn the user stopped, or one that failed, the queue is **held**". A turn
that hit the loopback cap is marked failed on its card and yet the next prompt starts. -/
@[dr_refutes "DR-042.c5" 12]
theorem failed_turn_advances :
    markedFailed (.turn .attemptsExhausted) = true ∧
    advances (.turn .attemptsExhausted) false = true ∧
    advances (.turn .stalled) false = true := by decide

/-! ### Recording the turn (and its undo journal) -/

/-- How the workflow generator ended inside `Session._run`. -/
inductive RunEnd where
  | outcome (r : StopReason)
  /-- `InferenceError` and subclasses (`MalformedToolCallError` after its retries,
  `ProviderContextLengthError`) are not caught by the staged runner. -/
  | inferenceError
  deriving DecidableEq, Repr

/-- `Session._run`: a `Turn` (holding the journal's changes) is recorded only after the
generator returns an outcome. -/
@[py_mirror "logic.session.Session._run"]
def recordsTurn : RunEnd → Bool
  | .outcome _ => true
  | .inferenceError => false

/-- DR-024: every file a turn writes is journalled and can be undone; DR-009: every
stage-failure path is a typed outcome. A connection lost during Validate, after Execute wrote
files, records no turn, so `undo_last_change` cannot see those writes. -/
@[dr_refutes "DR-024.c11" "DR-009.c4" 9]
theorem inference_error_loses_journal : recordsTurn .inferenceError = false := rfl

/-! ### Listing stored sessions -/

/-- A stored file, as far as `_read` can tell. -/
inductive Stored where
  | good
  | unreadableJson        -- caught: `json.JSONDecodeError`
  | notAnObject           -- caught: `isinstance(document, dict)` fails
  | badField              -- caught: `SessionStoreError` from `from_dict`
  | wrongShape            -- not caught: e.g. `"turns": [1]` → `AttributeError`
  deriving DecidableEq, Repr

/-- `_read`: `some true` = a record, `some false` = skipped with a note, `none` = raised. -/
def readOne : Stored → Option Bool
  | .good => some true
  | .unreadableJson | .notAnObject | .badField => some false
  | .wrongShape => none

/-- `list()`: every file is read; one exception escapes and the whole listing fails. -/
@[py_mirror "logic.persistence.FileSessionStore.list" "logic.persistence.FileSessionStore._read"]
def listAll (files : List Stored) : Option Nat :=
  (files.mapM readOne).map (fun rs => (rs.filter id).length)

/-- DR-026: "a corrupt or unreadable session costs that session and nothing else". -/
theorem caught_corruption_costs_one (fs : List Stored) (h : .wrongShape ∉ fs) :
    (listAll fs).isSome := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    simp only [listAll, List.mapM_cons] at this ⊢
    cases f <;> simp_all [readOne] <;>
      (obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
       simp_all)

@[dr_refutes "DR-026.c2" 11]
theorem one_bad_file_breaks_listing : listAll [.good, .good, .wrongShape] = none := rfl

end AutoSE.Outcome
