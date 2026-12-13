/-
DR-035: AutoSE Chooses the Context Window Where the Runtime Allows It, and the User Can Change It.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-035.toml`, with their reasons:
* DR-035.c17: Refined by the #197/#198 amendment (DR-035.c19): with the floor off, the suggested window is offered too, so a model whose maximum is below 8,192 has that maximum offered below the default minimum. The rest of c17 still holds and is proved with c19 (`Facts.floor_off_panel`).
-/
import AutoSEModel.Context.Advice
import AutoSEModel.Context.Facts
import AutoSEModel.Context.Window

namespace AutoSE.DR.DR_035

/-- "Every request carries `options.num_ctx` equal to the `context_limit` AutoSE budgets against (DR-010), so the window budgeted for and the window served are the same number by construction." (DR-035.c1) -/
def c1 : Prop := type_of% @AutoSE.Context.Window.num_ctx_is_budget

/-- "`reasoning_effort: "none"` (DR-020) becomes `think: false`." (DR-035.c2) -/
def c2 : Prop := type_of% @AutoSE.Context.Window.none_effort_is_think_false

/-- "Code that needs to know asks the registry (`serves_requested_window()`), never compares a provider name" (DR-035.c3) -/
def c3 : Prop := type_of% @AutoSE.Context.Facts.asks_the_registry

/-- "`adopt_context_window()` decides a session's window when it starts. Later, `Session.match_loaded_window` may adopt the window the runtime already has the model loaded at, when nobody chose one (DR-059)." (DR-035.c4) -/
def c4 : Prop := type_of% @AutoSE.Context.Facts.window_decided_in_two_named_places

/-- "a configured `inference.context_limit` wins;" (DR-035.c5) -/
def c5 : Prop := type_of% @AutoSE.Context.Window.configured_wins

/-- "else the window the runtime reports, when that is at least 32k (`COMFORTABLE_CONTEXT_TOKENS`, DR-034);" (DR-035.c6) -/
def c6 : Prop := type_of% @AutoSE.Context.Window.reported_when_comfortable

/-- "always capped at the model's maximum." (DR-035.c7) -/
def c7 : Prop := type_of% @AutoSE.Context.Window.capped_at_maximum

/-- "A GPU share measured at a different window is dropped: it says nothing about the new one." (DR-035.c8) -/
def c8 : Prop := type_of% @AutoSE.Context.Window.gpu_share_dropped

/-- "For any other runtime the old rule stands: the configured limit, else the reported window." (DR-035.c9) -/
def c9 : Prop := type_of% @AutoSE.Context.Window.other_runtime_old_rule

/-- "It refuses a runtime that cannot honour it (rather than pretending, DR-022), a size below `min_usable_context_tokens`, and a size above the model's maximum. It emits `context_window_changed`." (DR-035.c10) -/
def c10 : Prop := type_of% @AutoSE.Context.Window.set_window_refusals

/-- "`window_choices()` offers the powers of two from AutoSE's minimum to the model's maximum" (DR-035.c11) -/
def c11 : Prop := type_of% @AutoSE.Context.Advice.choices_are_the_powers_of_two

/-- "It is refused while that session is running a turn." (DR-035.c12) -/
def c12 : Prop := type_of% @AutoSE.Context.Window.set_window_refused_while_running

/-- "Where AutoSE chooses the window, DR-034's remedy is AutoSE's own setting, as a YAML snippet for `.autose/config.yaml`, never a server restart that would change nothing AutoSE sends." (DR-035.c13) -/
def c13 : Prop := type_of% @AutoSE.Context.Advice.adjustable_remedy_is_yaml

/-- "each with a note about what it means here: the minimum, tight, room for every stage, or more room at a cost that depends on whether the model already spills to the CPU." (DR-035.c14) -/
def c14 : Prop := type_of% @AutoSE.Context.Advice.notes_say_what_the_window_means

/-- "The window in use is offered even when it is below AutoSE's minimum, and is then noted as below it. "AutoSE's minimum" is never the note of a window below the minimum." (DR-035.c15) -/
def c15 : Prop := type_of% @AutoSE.Context.Advice.below_minimum_offered_and_noted

/-- "`window_choices()` offers every power of two from the floor up to the model's maximum, plus the floor itself and the suggested window when they are not one, so whenever the model publishes a maximum at or above the floor, the window the panel marks as suggested is one of its rows." (DR-035.c16) -/
def c16 : Prop := type_of% @AutoSE.Context.Advice.suggested_is_always_a_row

/-- "The floor's own row (with the floor off, the default minimum's) is noted as AutoSE's minimum, whatever its size; a window above it is tight, room for every stage, or more room, against the comfortable 32k." (DR-035.c18) -/
def c18 : Prop := type_of% @AutoSE.Context.Advice.floor_row_is_the_minimum

/-- "With the floor off, the choices start at the default minimum as before, and the suggested window is offered too: for a model whose maximum is below 8,192, that maximum, noted as below the default minimum." (DR-035.c19) -/
def c19 : Prop := type_of% @AutoSE.Context.Facts.floor_off_panel

open AutoSE.Context.Window in
/-- "`Provider.serves_requested_window` is `True` for Ollama and `False` elsewhere." (DR-035.c20) -/
@[dr_claim "DR-035.c20"]
theorem only_ollama_serves_requested :
    serves "ollama" = true ∧ ∀ p, p ≠ "ollama" → serves p = false := by
  refine ⟨rfl, fun p hp => ?_⟩
  have h0 : (p == "ollama") = false := by simpa using hp
  simp only [serves, registry, List.lookup, h0]
  repeat' split
  all_goals rfl

def c20 : Prop := type_of% @only_ollama_serves_requested

open AutoSE.Context.Advice in
/-- "A floor of 65,536 is the minimum, not "more room for long runs"." (DR-035.c21): with the floor
at 65,536, its row is noted as AutoSE's minimum. -/
@[dr_claim "DR-035.c21"]
theorem high_floor_is_the_minimum :
    ((windowChoices { served := some 65536, maximum := some 131072 } 65536).find?
      (·.tokens == 65536)).map (·.note) = some .minimum := by decide +kernel

def c21 : Prop := type_of% @high_floor_is_the_minimum

/-- DR-035 decides: on a runtime that serves the window it is asked for (Ollama, found by asking
the registry, never by name), every request carries `num_ctx` equal to the window AutoSE budgets
against, and `reasoning_effort: none` becomes `think: false`; AutoSE chooses that window when a
session starts (a configured limit, else the reported window when at least 32k, else 32k, capped
at the model maximum, a GPU share measured at another window dropped), other runtimes keep the
configured-or-reported rule; the dashboard can change it per session, refused for a runtime that
cannot honour it, outside the floor and the maximum, or while the session runs, choosing from
powers of two plus the floor, the suggested window and the one in use, each with a note; and the
DR-034 remedy is then a config snippet, never a server restart. -/
def spec : Prop := (c3 ∧ c1 ∧ c2) ∧ (c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9) ∧ (c10 ∧ c12 ∧ c11 ∧ c14 ∧ c15 ∧ c16 ∧ c18 ∧ c19) ∧ c13 ∧ c20 ∧ c21

/-- **DR-035**, the headline. -/
@[dr_claim "DR-035"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Context.Facts.asks_the_registry, @AutoSE.Context.Window.num_ctx_is_budget, @AutoSE.Context.Window.none_effort_is_think_false⟩, ⟨@AutoSE.Context.Facts.window_decided_in_two_named_places, @AutoSE.Context.Window.configured_wins, @AutoSE.Context.Window.reported_when_comfortable, @AutoSE.Context.Window.capped_at_maximum, @AutoSE.Context.Window.gpu_share_dropped, @AutoSE.Context.Window.other_runtime_old_rule⟩, ⟨@AutoSE.Context.Window.set_window_refusals, @AutoSE.Context.Window.set_window_refused_while_running, @AutoSE.Context.Advice.choices_are_the_powers_of_two, @AutoSE.Context.Advice.notes_say_what_the_window_means, @AutoSE.Context.Advice.below_minimum_offered_and_noted, @AutoSE.Context.Advice.suggested_is_always_a_row, @AutoSE.Context.Advice.floor_row_is_the_minimum, @AutoSE.Context.Facts.floor_off_panel⟩, @AutoSE.Context.Advice.adjustable_remedy_is_yaml, only_ollama_serves_requested, high_floor_is_the_minimum⟩

end AutoSE.DR.DR_035

