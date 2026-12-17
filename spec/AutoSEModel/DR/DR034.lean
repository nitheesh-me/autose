/-
DR-034: A Served Context Window Gets a Verdict and a Computed Remedy, Not a Fixed Warning.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-034.toml`, with their reasons:
* DR-034.c10: Dashboard UI presentation.

Amended by #29: a `blocking` verdict never recommends less than `min_usable` (c11). The table's
row as written is `blockingRowAsWritten`; `blocking_row_superseded` proves the conflict.
-/
import AutoSEModel.Context.Advice
import AutoSEModel.Context.Facts

namespace AutoSE.DR.DR_034

/-- "served < `min_usable`" (DR-034.c1) -/
def c1 : Prop := type_of% @AutoSE.Context.Advice.blocking_row

/-- "served < 32k, and the model supports more" (DR-034.c2) -/
def c2 : Prop := type_of% @AutoSE.Context.Advice.warning_row

/-- "served ≥ 32k but < model max, model partly on CPU" (DR-034.c3) -/
def c3 : Prop := type_of% @AutoSE.Context.Advice.info_partly_on_cpu

/-- "served ≥ 32k but < model max, model fully on GPU" (DR-034.c4) -/
def c4 : Prop := type_of% @AutoSE.Context.Advice.info_fully_on_gpu

/-- "It does no I/O, so the terminal, `--doctor` and the dashboard show the same verdict" (DR-034.c5) -/
def c5 : Prop := type_of% @AutoSE.Context.Facts.one_pure_verdict

/-- "The remedy is computed, and never the value already in use" (DR-034.c6) -/
def c6 : Prop := type_of% @AutoSE.Context.Advice.remedy_never_current

/-- "A runtime with no template gets the target size and no command, rather than an Ollama variable on a server that is not Ollama." (DR-034.c7) -/
def c7 : Prop := type_of% @AutoSE.Context.Advice.no_template_no_command

/-- "`_capability_warnings` and `--doctor`'s advisories now report a window only at `warning` or `blocking`." (DR-034.c8) -/
def c8 : Prop := type_of% @AutoSE.Context.Advice.only_attention_is_reported

/-- "`size_vram / size` from `/api/ps`, for a loaded Ollama model; `None` for a cold model or a runtime that does not report it." (DR-034.c9) -/
def c9 : Prop := type_of% @AutoSE.Context.Advice.gpu_fraction_source

/-- "A `blocking` verdict recommends `max(min_usable, min(32k, model max))`, not `min(32k, model max)` as the table above says: never less than the floor the run is refused at, so never the window already in use." (DR-034.c11) -/
def c11 : Prop := type_of% @AutoSE.Context.Advice.blocking_target_clears_floor

/-- "When the model's maximum is below `min_usable`, no window it supports is enough, so there is no recommendation and no remedy, and the advice says to pick a model with a larger window." (DR-034.c12) -/
def c12 : Prop := type_of% @AutoSE.Context.Advice.blocking_unreachable_no_remedy

open AutoSE.Context.Advice in
/-- The `blocking` row of DR-034's table as written: "served < `min_usable`" recommends
"`min(32k, model max)`". -/
def blockingRowAsWritten : Prop :=
  ∀ (i : MInfo) (served : Nat) (p : String) (mu : Nat) (adj : Bool), i.served = some served →
    served < mu →
    (advise i p mu comfortableTokens adj).recommended =
      some (min comfortableTokens (orNat i.maximum comfortableTokens))

open AutoSE.Context.Advice in
/-- The table's row as written and the #29 amendment (DR-034.c11) cannot both hold: with a floor
of 40,000 above 32k, the table would recommend 32,768, below the floor the run is refused at. -/
theorem blocking_row_superseded : ¬ (blockingRowAsWritten ∧ c11) := by
  rintro ⟨h, h11⟩
  let i : MInfo := { served := some 1000, maximum := some 65536 }
  have hr := h i 1000 "ollama" 40000 false rfl (by decide)
  have := (h11 i 1000 _ "ollama" 40000 false rfl (by decide) hr).2.1
  revert this; decide

/-- DR-034 decides: one pure function gives a served context window a verdict: blocking below
`min_usable`, a warning below 32k when the model allows more, info at 32k or more short of the
model's maximum (keep it when the model spills to the CPU, double it when fully on the GPU), with
the GPU share read from `/api/ps`; a blocking verdict recommends at least `min_usable` and nothing
when the model cannot reach it; the remedy is computed from the recommendation and the runtime's
template, never the value in use and no command for a runtime without one; and only a warning or a
blocking verdict is reported as a standing advisory. -/
def spec : Prop := (c1 ∧ c2 ∧ c3 ∧ c4 ∧ c9 ∧ c5) ∧ (c11 ∧ c12) ∧ (c6 ∧ c7) ∧ c8

/-- **DR-034**, the headline. -/
@[dr_claim "DR-034"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Context.Advice.blocking_row, @AutoSE.Context.Advice.warning_row, @AutoSE.Context.Advice.info_partly_on_cpu, @AutoSE.Context.Advice.info_fully_on_gpu, @AutoSE.Context.Advice.gpu_fraction_source, @AutoSE.Context.Facts.one_pure_verdict⟩, ⟨@AutoSE.Context.Advice.blocking_target_clears_floor, @AutoSE.Context.Advice.blocking_unreachable_no_remedy⟩, ⟨@AutoSE.Context.Advice.remedy_never_current, @AutoSE.Context.Advice.no_template_no_command⟩, @AutoSE.Context.Advice.only_attention_is_reported⟩

end AutoSE.DR.DR_034

