/-
DR-027: A Non-Interactive JSON Adapter, and What It Proves About DR-002.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Headless
import AutoSEModel.DR.DR027Py

namespace AutoSE.DR.DR_027

/-- "exactly one terminal `result` or `error`." (DR-027.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Headless.one_terminal_line

/-- "Events pass through as data rather than being interpreted." (DR-027.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Facts.events_pass_through

/-- "`0` when the turn completed, `1` when it did not — a bound was hit, a stage failed, no runtime answered — and `2` when AutoSE could not be configured or started." (DR-027.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Headless.exit_codes

/-- "The session is constructed with **no approval gate**, so DR-012's `DenyingApprovalGate` applies: a shell or network call in an unattended run is refused" (DR-027.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Headless.headless_denies

/-- "`--yes` remains the deliberate opt-out, and it is attributed — the authorising identity is recorded exactly as it is interactively" (DR-027.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Headless.yes_is_attributed

/-- "It does **not** carry the raw before/after bytes DR-024 keeps for undo." (DR-027.c6) -/
def c6 : Prop := type_of% @AutoSE.Dashboard.Facts.no_raw_bytes

/-- "A headless run stores its session (DR-026) and accepts `--resume`" (DR-027.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Facts.stores_and_resumes

/-- "The writer catches **everything** when serialising, not just `TypeError`/`ValueError`" (DR-027.c8) -/
def c8 : Prop := type_of% @AutoSE.Dashboard.Headless.writer_survives

/-- DR-027 decides: the JSON adapter runs one turn unattended and prints its events as data and
exactly one result or error, with exit codes for completed, not completed and misconfigured; with
no approval gate every gated call is denied unless `--yes` is given, and that is attributed;
the session is stored and resumable, and output never fails on a value it cannot serialise. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8

/-- **DR-027**, the headline. -/
@[dr_claim "DR-027"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Headless.one_terminal_line, @AutoSE.Dashboard.Facts.events_pass_through, @AutoSE.Dashboard.Headless.exit_codes, @AutoSE.Dashboard.Headless.headless_denies, @AutoSE.Dashboard.Headless.yes_is_attributed, @AutoSE.Dashboard.Facts.no_raw_bytes, @AutoSE.Dashboard.Facts.stores_and_resumes, @AutoSE.Dashboard.Headless.writer_survives⟩

end AutoSE.DR.DR_027

