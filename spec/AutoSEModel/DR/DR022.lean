/-
DR-022: Budget Against the Window the Runtime Actually Serves.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Context.Advice
import AutoSEModel.Context.Budget
import AutoSEModel.Context.Window

namespace AutoSE.DR.DR_022

/-- "The model's architectural maximum moves to a separate `max_context_length` field, which is diagnostic only and must never be used as a budget." (DR-022.c1) -/
def c1 : Prop := type_of% @AutoSE.Context.Window.maximum_not_a_budget

/-- "`/api/ps`, when the model is loaded — the measured, authoritative value." (DR-022.c2) -/
def c2 : Prop := type_of% @AutoSE.Context.Advice.served_from_ps

/-- "Otherwise `min(OLLAMA_DEFAULT_SERVED_CONTEXT, max_context_length)`, where the constant is Ollama's own documented default of 4096." (DR-022.c3) -/
def c3 : Prop := type_of% @AutoSE.Context.Advice.served_default

/-- "When the window in use is too small for AutoSE (a `warning` or `blocking` verdict from DR-034), session setup warns and says how to raise it: the CTX panel or `inference.context_limit` (DR-035), or the runtime's own setting for a runtime that does not serve the window it is asked for. A window capped on purpose below the model's maximum gets no warning when it clears that bar." (DR-022.c4) -/
def c4 : Prop := type_of% @AutoSE.Context.Advice.too_small_window_warns

/-- "Below `TRUNCATION_WARNING_RATIO` (0.5) of the estimate, it emits `context_truncated_by_runtime` once per call." (DR-022.c5) -/
def c5 : Prop := type_of% @AutoSE.Context.Budget.truncation_once_per_call

/-- "the local estimator deliberately runs high (three characters per token against a real ~four)" (DR-022.c6) -/
def c6 : Prop := type_of% @AutoSE.Context.Budget.estimate_runs_high

/-- DR-022 decides: the context budget is the window the runtime serves: measured from `/api/ps`
when the model is loaded, else Ollama's documented default capped by the model's maximum, which
is kept apart and never used as a budget; a window too small for AutoSE warns how to raise it,
a runtime that truncates the prompt is flagged once per call, and the local estimate runs high. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6

/-- **DR-022**, the headline. -/
@[dr_claim "DR-022"]
theorem holds : spec :=
  ⟨@AutoSE.Context.Window.maximum_not_a_budget, @AutoSE.Context.Advice.served_from_ps, @AutoSE.Context.Advice.served_default, @AutoSE.Context.Advice.too_small_window_warns, @AutoSE.Context.Budget.truncation_once_per_call, @AutoSE.Context.Budget.estimate_runs_high⟩

end AutoSE.DR.DR_022

