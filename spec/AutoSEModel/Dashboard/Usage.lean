/-
The dashboard's Usage tab and context meter (DR-041, amended by DR-055): `usagePanelMarkup` in
`src/gui/static/inspector.js` and the meter update in `finishRun` (`src/gui/static/app.js`),
checked against the scripts run in node by `tests/model/test_differential_usage.py`, which also
scans every page script for an inline style.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Usage

/-- A round's usage as the page records it: `prompt_tokens`, and the budget's estimate. -/
structure Round where
  prompt : Nat
  estimated : Nat
  deriving DecidableEq, Repr

/-- The meter once a turn ends (`finishRun`): the last round's prompt size, else its estimate,
else what it showed; with no round seen, the turn's summed `prompt_tokens`, else what it showed. -/
def meterAfterTurn (rounds : List Round) (turnPrompt prev : Nat) : Nat :=
  match rounds.getLast? with
  | some r => if r.prompt ≠ 0 then r.prompt else if r.estimated ≠ 0 then r.estimated else prev
  | none => if turnPrompt ≠ 0 then turnPrompt else prev

/-- Does the Usage tab show a run's per-stage table and per-round bars? There is a run, it is
not a stored one still being read, and it has rounds. -/
def showsRunDetail (present stored loaded : Bool) (rounds : Nat) : Bool :=
  present && !(stored && !loaded) && decide (rounds > 0)

/-- How many turns get a bar: those with a total. -/
def turnBars (totals : List Nat) : Nat := (totals.filter (· ≠ 0)).length

/-- The page scripts that write an inline `style="…"` attribute: none. -/
def inlineStyleScripts : List String := []

/-! ## DR-041 -/

/-- DR-041.c1 as written: a stored turn contributes only its totals; per-round and per-stage
detail exists only for runs the page saw. -/
def detailOnlyForRunsSeenAsWritten : Prop := ∀ rounds, showsRunDetail true true true rounds = false

/-- DR-041.c1 as amended by DR-055 (a turn keeps its steps and rounds, read back through
`GET /api/steps`): every turn with a total contributes its bar; a run's detail is shown when it
has rounds, for a stored run once they are read, and never while they are being read. -/
@[dr_claim "DR-041.c1"]
theorem stored_turns_contribute_totals :
    (∀ totals : List Nat, turnBars totals = (totals.filter (· ≠ 0)).length) ∧
    (∀ rounds, showsRunDetail true true false rounds = false) ∧
    (∀ stored rounds, rounds > 0 → showsRunDetail true stored true rounds = true) ∧
    (∀ stored loaded, showsRunDetail true stored loaded 0 = false) := by
  refine ⟨fun _ => rfl, fun _ => by simp [showsRunDetail], fun s r h => ?_, fun s l => ?_⟩
  · cases s <;> simp [showsRunDetail, h]
  · cases s <;> cases l <;> simp [showsRunDetail]

/-- The rule as written and DR-055's cannot both hold: a stored run read back with its rounds
shows them. -/
theorem detail_amended_by_DR_055 : ¬ detailOnlyForRunsSeenAsWritten := by
  intro h; have := h 1; simp [showsRunDetail] at this

/-- DR-041.c2: at the end of a turn the meter keeps the last round's prompt size (or the
estimate where none was reported); the turn's summed `prompt_tokens` counts only when no round
was seen. -/
@[dr_claim "DR-041.c2"]
theorem meter_shows_last_round (rs : List Round) (r : Round) (turnPrompt prev : Nat) :
    (r.prompt ≠ 0 → meterAfterTurn (rs ++ [r]) turnPrompt prev = r.prompt) ∧
    (r.prompt = 0 → r.estimated ≠ 0 → meterAfterTurn (rs ++ [r]) turnPrompt prev = r.estimated) ∧
    (turnPrompt ≠ 0 → meterAfterTurn [] turnPrompt prev = turnPrompt) := by
  refine ⟨fun h => ?_, fun h0 h => ?_, fun h => ?_⟩ <;> simp [meterAfterTurn, *]

/-- DR-041.c3: no page script writes an inline style (the CSP drops it). -/
@[dr_claim "DR-041.c3"]
theorem no_inline_styles : inlineStyleScripts = [] := rfl

end AutoSE.Dashboard.Usage
