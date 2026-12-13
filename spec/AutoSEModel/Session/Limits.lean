/-
"Unlimited by default, and the user holds the stop" (DR-030):

* `is_unlimited`, `count_limit`, `duration_limit`, `counted`, `describe_limit`
  (`src/logic/limits.py`);
* the defaults in `src/logic/tuning.py` (fact tables, checked against the source);
* the cancel token's lifecycle in `Session` and `CancelToken` (`src/logic/session.py`,
  `src/logic/common/cancel.py`);
* the two-press ctrl-c of `stop_on_interrupt` and the result line of `run_headless`
  (`src/tui/interrupt.py`, `src/tui/headless.py`).

Abstractions. Configured values are integers (a float cap behaves the same way at every
branch `limits.py` takes; `-0.0`, which `describe_limit` prints as `-0`, is not modelled).
`counted`'s endless iterator is modelled by its first `k` items for every `k`.
-/
import AutoSEModel.Trace

namespace AutoSE.Session.Limits

/-- `is_unlimited`: `None` or any negative. -/
@[py_mirror "logic.limits.is_unlimited"]
def isUnlimited : Option Int → Bool
  | none => true
  | some v => v < 0

/-- `count_limit(value, minimum=1)`. -/
@[py_mirror "logic.limits.count_limit"]
def countLimit (v : Option Int) (minimum : Int := 1) : Option Int :=
  match v with
  | none => none
  | some x => if x < 0 then none else some (max minimum x)

/-- `duration_limit`: unlimited, or zero, is `None`. -/
@[py_mirror "logic.limits.duration_limit"]
def durationLimit (v : Option Int) : Option Int :=
  if isUnlimited v then none
  else match v with
    | some 0 | none => none
    | some x => some x

/-- DR-030.c1: `-1`, and any negative, normalise to `None` for both kinds of cap; `None` is
`None`. -/
@[dr_claim "DR-030.c1"]
theorem negative_is_none (x : Int) (h : x < 0) (m : Int) :
    countLimit (some x) m = none ∧ durationLimit (some x) = none ∧ isUnlimited (some x) ∧
    countLimit none m = none ∧ durationLimit none = none := by
  simp [countLimit, durationLimit, isUnlimited, h]

/-- DR-030.c4: zero is unlimited for a duration and clamped up to the minimum for a count;
any other non-negative value is kept (a count raised to the minimum). -/
@[dr_claim "DR-030.c4"]
theorem zero_duration_unlimited_zero_count_clamped (m : Int) (hm : m ≥ 0) (x : Int)
    (hx : x > 0) :
    durationLimit (some 0) = none ∧ countLimit (some 0) m = some m ∧
    durationLimit (some x) = some x ∧ countLimit (some x) m = some (max m x) := by
  have h1 : ¬ x < 0 := by omega
  have h2 : x ≠ 0 := by omega
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [countLimit]; omega
  · simp [durationLimit, isUnlimited, h1]
  · simp [countLimit, h1]

/-- `counted(limit)`: `islice(count(1), limit)`, its first `k` items. -/
@[py_mirror "logic.limits.counted"]
def counted (limit : Option Nat) (k : Nat) : List Nat :=
  match limit with
  | none => (List.range k).map (· + 1)
  | some n => (List.range (min k n)).map (· + 1)

/-- DR-030.c2: with a limit the loop runs exactly `limit` times (1, 2, …, limit) and then
stops; without one, it never stops: there is always a next attempt. -/
@[dr_claim "DR-030.c2"]
theorem counted_stops_or_never (n k : Nat) :
    counted (some n) (n + k) = (List.range n).map (· + 1) ∧
    (counted none k).length = k := by
  simp [counted]

/-- What a person reads for a cap. -/
inductive Shown where
  | unlimited
  /-- `f"{value:g}"` of a non-negative integer: its decimal digits. -/
  | number (digits : String)
  deriving DecidableEq, Repr

/-- `describe_limit`. -/
@[py_mirror "logic.limits.describe_limit"]
def describeLimit (v : Option Int) : Shown :=
  if isUnlimited v then .unlimited
  else match v with
    | some x => .number (toString x.toNat)
    | none => .unlimited

/-- DR-030.c3: a cap reads as "unlimited" or as a number, and never with a minus sign, so
`-1` is never printed. -/
@[dr_claim "DR-030.c3"]
theorem describe_never_minus_one (v : Option Int) :
    describeLimit v = .unlimited ∨
      ∃ x : Nat, describeLimit v = .number (toString x) ∧ '-' ∉ (toString x).toList := by
  unfold describeLimit
  split
  · left; rfl
  · split
    · rename_i x _
      right; refine ⟨x.toNat, rfl, ?_⟩
      intro h
      rw [Nat.toString_eq_repr, Nat.toList_repr] at h
      have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
      revert this; decide
    · left; rfl

/-! ### The defaults (fact tables, checked against `src/logic/tuning.py`) -/

/-- `Tuning().<tier>` for each tier: `(max_tool_rounds, max_validation_iterations,
max_format_retries, time_budget_seconds)`. -/
@[py_mirror "logic.tuning.TierBounds"]
def tierBoundDefaults : List (String × Int × Int × Int × Int) :=
  [("spark", -1, -1, -1, -1), ("craft", -1, -1, -1, -1), ("forge", -1, -1, -1, -1)]

/-- `_bounds_from_tuning`: the tier's four fields, copied as they are. -/
@[py_mirror "logic.workflows.staged._bounds_from_tuning"]
def boundsFromTuning (b : Int × Int × Int × Int) : Int × Int × Int × Int := b

/-- DR-030.c5: all four are `-1` for every tier, so the runner sees no bound at all. -/
@[dr_claim "DR-030.c5"]
theorem tiers_unlimited_by_default :
    ∀ row ∈ tierBoundDefaults, boundsFromTuning row.2 = (-1, -1, -1, -1) ∧
      countLimit (some row.2.1) = none ∧ countLimit (some row.2.2.1) = none ∧
      countLimit (some row.2.2.2.1) = none ∧ durationLimit (some row.2.2.2.2) = none := by
  decide +kernel

/-- `EditingTuning().max_edits_per_call`, `ClassifierTuning().max_output_tokens`; each is
read through `count_limit` where it is enforced.
py_state logic.tuning.EditingTuning: max_edits_per_call=-(its default is the first row; `edit_file` reads it through `count_limit`, Tools/Edit)
py_state logic.tuning.ClassifierTuning: max_output_tokens=-(its default is the second row; read through `count_limit`), reasoning_effort=-(sent with the classification call, AgentLoop's DR-020 model), max_history_messages=-(how much history the classifier sees, a prompt-size knob no rule decides on) -/
@[py_mirror "logic.tuning.EditingTuning" "logic.tuning.ClassifierTuning"]
def refusingCapDefaults : List (String × Int) :=
  [("max_edits_per_call", 20), ("max_output_tokens", 200)]

/-- DR-030.c6: both keep small defaults and both accept `-1` as "no cap". -/
@[dr_claim "DR-030.c6"]
theorem refusing_caps_small_but_liftable :
    ∀ row ∈ refusingCapDefaults, 0 < row.2 ∧ row.2 ≤ 200 ∧
      countLimit (some row.2) = some row.2 ∧ countLimit (some (-1)) = none := by
  decide +kernel

/-- `ContextTuning.usable_floor`: the floor a turn is refused below, `0` when it is off (#180).
py_state logic.tuning.ContextTuning: min_usable_context_tokens=minUsable, safety_factor=-(the budget's margin, Context/Budget), reserved_output_fraction=-(the output reserve, Context/Budget), reserved_output_min=-(the output reserve, Context/Budget), reserved_output_max=-(the output reserve, Context/Budget), max_history_rounds=-(rounds kept with no known window, Context/Budget) -/
@[py_mirror "logic.tuning.ContextTuning.usable_floor"]
def usableFloor (minUsable : Int) : Int := (countLimit (some minUsable)).getD 0

/-! ### The stop: one token per session, cleared per turn (DR-030.c8) -/

/-- `CancelToken`: `(requested, reason)`. -/
structure Token where
  requested : Bool := false
  reason : String := ""
  deriving DecidableEq, Repr

/-- `CancelToken.request`: whether this call was the first, and the new state. -/
@[py_mirror "logic.common.cancel.CancelToken.request"]
def Token.request (t : Token) (why : String) : Bool × Token :=
  if t.requested then (false, t) else (true, ⟨true, why⟩)

/-- `CancelToken.clear`. -/
@[py_mirror "logic.common.cancel.CancelToken.clear"]
def Token.clear (_ : Token) : Token := {}

/-- What happens to a session's token. -/
inductive SessionOp where
  /-- `request_stop`, from a signal handler or the dashboard, at any time. -/
  | stop (why : String)
  /-- `clear_stop()`: an Adapter clearing the token for a turn, before it installs its stop
  handler (#96). -/
  | clearStop
  /-- `stream()` starting a turn. Its first statement is `self._cancel.clear()`, unless
  `stop_armed` says the Adapter already cleared it (`armed`). -/
  | startTurn (armed : Bool := false)
  deriving DecidableEq, Repr

@[py_mirror "logic.session.Session.stream" "logic.session.Session.clear_stop"]
def step (t : Token) : SessionOp → Token
  | .stop why => (t.request why).2
  | .clearStop => t.clear
  | .startTurn armed => if armed then t else t.clear

/-- Number of places `self._cancel` is assigned in `session.py` (only `__init__`). -/
def cancelAssignments : Nat := 1

/-- DR-030.c8: the session owns one token (assigned once), and whatever was asked before a
turn starts — a stray ctrl-c while idle — is cleared when it starts, by the turn itself or by
the Adapter just before it; a stop asked during the turn stands. -/
@[dr_claim "DR-030.c8"]
theorem cleared_at_every_turn (ops : List SessionOp) (t : Token) (why : String) :
    cancelAssignments = 1 ∧ step (ops.foldl step t) (.startTurn false) = {} ∧
    step (ops.foldl step t) .clearStop = {} ∧
    (step (step (ops.foldl step t) (.startTurn false)) (.stop why)).requested = true := by
  simp [cancelAssignments, step, Token.clear, Token.request]

/-- #96: an Adapter that clears the token before installing its handler, then starts the turn
armed, keeps a stop asked in between, with its reason. -/
theorem stop_before_the_turn_starts_stands (ops : List SessionOp) (t : Token) (why : String) :
    step (step (step (ops.foldl step t) .clearStop) (.stop why)) (.startTurn true) =
      ⟨true, why⟩ := by
  simp [step, Token.clear, Token.request]

/-- #96, before: the same stop, once the handler was installed, was wiped by the turn's own
clear (the terminal had already said it was stopping). Kept untagged as the record. -/
theorem stop_before_the_turn_starts_wiped_before (ops : List SessionOp) (t : Token) (why : String) :
    (step (step (ops.foldl step t) (.stop why)) (.startTurn false)).requested = false := by
  simp [step, Token.clear]

/-! ### ctrl-c (DR-030.c12, c13) -/

/-- What one ctrl-c did inside `stop_on_interrupt`. -/
inductive Press where
  /-- Called `request_stop()`, which said whether it was the first request. -/
  | askedToStop
  /-- Restored the previous handler and raised `KeyboardInterrupt`. -/
  | aborted
  deriving DecidableEq, Repr

/-- `stop_on_interrupt`'s handler over successive presses (`asked` is its closure flag). -/
@[py_mirror "tui.interrupt.stop_on_interrupt"]
def presses : Bool → Nat → List Press
  | _, 0 => []
  | false, n + 1 => .askedToStop :: presses true n
  | true, _ + 1 => [.aborted]

/-- What the handler `stop_on_interrupt` installs does on one ctrl-c, step by step. -/
inductive PressStep where
  /-- `request_stop()` was called. -/
  | requested
  /-- `announce(first)` was called with `request_stop()`'s answer. -/
  | announced (first : Bool)
  /-- The previous handler was put back. -/
  | restored
  /-- `KeyboardInterrupt` was raised. -/
  | raised
  deriving DecidableEq, Repr

/-- The handler's steps over *n* presses: the first asks to stop (and announces, when there is
an `announce`), the second restores the previous handler and raises, which ends the block. -/
def pressSteps (announce : Bool) (first : Bool) : Bool → Nat → List PressStep
  | _, 0 => []
  | false, n + 1 => .requested :: (if announce then [.announced first] else []) ++
      pressSteps announce first true n
  | true, _ + 1 => [.restored, .raised]

/-- `stop_on_interrupt(request_stop, announce=…)` around a block in which ctrl-c is pressed *n*
times: whether a handler is installed (only on the main thread), its steps, and whether the
previous handler is back once the block is left. *first* is what `request_stop()` answers. -/
@[py_mirror "tui.interrupt.stop_on_interrupt"]
def stopOnInterrupt (mainThread announce first : Bool) (n : Nat) :
    Bool × List PressStep × Bool :=
  if mainThread then (true, pressSteps announce first false n, true) else (false, [], true)

/-- The steps, read as `presses` reads them. -/
theorem pressSteps_presses (announce first : Bool) (n : Nat) :
    ((pressSteps announce first false n).filter
      (fun s => s == .requested || s == .raised)).map
        (fun s => if s == .requested then Press.askedToStop else Press.aborted) =
      presses false n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> cases announce <;> simp [pressSteps, presses]

/-- DR-030.c12: the first ctrl-c asks the session to stop; the second aborts (and nothing is
handled after it, the default handler being back). -/
@[dr_claim "DR-030.c12"]
theorem first_asks_second_aborts (n : Nat) :
    presses false (n + 2) = [.askedToStop, .aborted] := by
  simp [presses]

/-- How `session.run` came back inside `run_headless`. -/
inductive RunEnd where
  | turn (stopReason : String) (succeeded : Bool)
  | autoseError
  | keyboardInterrupt
  deriving DecidableEq, Repr

/-- `run_headless` after the run: the last line's `type`, and the exit code. -/
@[py_mirror "tui.headless.run_headless"]
def headlessEnd : RunEnd → String × Nat
  | .turn _ ok => ("result", if ok then 0 else 1)
  | .autoseError | .keyboardInterrupt => ("error", 1)

/-- DR-030.c13: a single SIGINT only asks the turn to stop (it raises nothing), so the turn
returns, stopped, and the last line is a `result` a script can read, with a non-zero exit. -/
@[dr_claim "DR-030.c13"]
theorem sigint_still_emits_result :
    presses false 1 = [.askedToStop] ∧
    headlessEnd (.turn "cancelled" false) = ("result", 1) := by decide

/-- The history the classifier sends: `TaskClassifier.__init__` normalises the setting with
`count_limit(value, minimum=0)`, and `classify` sends all of it when unlimited, none for `0`,
else the last `n`. -/
@[py_mirror "logic.classifier.TaskClassifier.classify"]
def classifierHistory {α : Type} (setting : Int) (history : List α) : List α :=
  match countLimit (some setting) 0 with
  | none => history
  | some n => if n = 0 then [] else history.drop (history.length - n.toNat)

/-- DR-030.c17: `0` sends no history, `-1` (any negative) sends all of it, and a positive `n`
sends the last `min n (length)` messages. -/
@[dr_claim "DR-030.c17"]
theorem classifier_history_follows_setting {α : Type} (history : List α) (n : Int) :
    classifierHistory 0 history = [] ∧
    (n < 0 → classifierHistory n history = history) ∧
    (n > 0 → classifierHistory n history = history.drop (history.length - n.toNat)) := by
  refine ⟨by simp [classifierHistory, countLimit], fun h => ?_, fun h => ?_⟩
  · simp [classifierHistory, countLimit, h]
  · have h1 : ¬ n < 0 := by omega
    have h2 : n ≠ 0 := by omega
    have h3 : max 0 n = n := by omega
    simp [classifierHistory, countLimit, h1, h2, h3]

end AutoSE.Session.Limits
