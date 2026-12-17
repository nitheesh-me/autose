/-
DR-010: Calibrate Local Context Estimates with a Safety Margin.

Every rule of the DR as a named `Prop` over the context-budget model
(`AutoSEModel.Context.Budget`), each quoting the sentence it states, and the headline `spec`.

Not about code (registered out of scope in `spec/claims/DR-010.toml`): the Context; deferring
exact tokenizers (a decision to revisit, which the code meets by having none); the consequences
stated as trade-offs ("inherently a heuristic", "Still not exact").
-/
import AutoSEModel.Context.Budget

namespace AutoSE.DR.DR_010
open AutoSE.Context.Budget
open AutoSE.Context (est)

/-- "Context budgeting will treat the local token estimate as approximate and apply a calibrated
safety margin before comparing it against a model's context limit": whatever is sent, its
estimate plus the tool schemas, times the safety factor, fits the window left after the output
reserve. -/
def marginBeforeLimit : Prop :=
  ∀ ms out req l reserved sfNum sfDen tools,
    prepare ms req (some l) reserved sfNum sfDen tools = .sent out →
    (est out + tools) * sfNum ≤ (l - reserved) * sfDen ∧ reserved < l

/-- "will reserve capacity for the model's expected output *before* computing how much input
budget remains, rather than only checking input size in isolation." -/
def outputReservedFirst : Prop :=
  ∀ ms out req l reserved sfNum sfDen tools, 0 < reserved →
    prepare ms req (some l) reserved sfNum sfDen tools = .sent out →
    maxOutputTokens (some l) reserved = some reserved ∧
    (est out + tools) * sfNum + reserved * sfDen ≤ l * sfDen

/-- `DEFAULT_SAFETY_FACTOR = 1.10`, as the rational `110/100`. -/
@[py_mirror "logic.common.context.DEFAULT_SAFETY_FACTOR"]
def defaultSafety : Nat × Nat := (110, 100)

/-- `ContextBudget.__init__`'s check: a factor below 1 is refused ("safety_factor must be >= 1.0
to provide headroom"). -/
def acceptsFactor (num den : Nat) : Bool := den ≤ num

/-- "Use the raw local estimate with no safety margin … Rejected.": by default the estimate is
raised by a margin (the factor is above 1), and no factor below 1 is accepted. -/
def noRawEstimate : Prop :=
  defaultSafety.2 < defaultSafety.1 ∧ ∀ n d, acceptsFactor n d = true → d ≤ n

/-- DR-010 decides that a request is budgeted from a margin-raised estimate against the window
left after the output reserve, never from the raw estimate against the whole window. -/
def spec : Prop := marginBeforeLimit ∧ outputReservedFirst ∧ noRawEstimate

theorem no_raw_estimate : noRawEstimate := ⟨by decide, fun _ _ h => by simpa [acceptsFactor] using h⟩

/-- **DR-010.c3.** The default factor is above 1, and none below 1 is accepted. -/
@[dr_claim "DR-010.c3"]
theorem no_raw_estimate_claim : noRawEstimate := no_raw_estimate

/-- **DR-010**, the headline. -/
@[dr_claim "DR-010"]
theorem holds : spec :=
  ⟨prepare_sound, fun ms out req l reserved sfNum sfDen tools hr h =>
    output_reserved_first ms out req l reserved sfNum sfDen tools hr h, no_raw_estimate⟩

end AutoSE.DR.DR_010
