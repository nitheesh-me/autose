/-
DR-038: Each Turn Keeps Its Final Requirements Ledger, and the Dashboard Shows the Ledger as a Board.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-038.toml`, with their reasons:
* DR-038.c5: Dashboard Requirements-tab rendering in gui/static.
-/
import AutoSEModel.Pipeline.Facts

namespace AutoSE.DR.DR_038

/-- "`WorkflowOutcome` carries `requirements`: the ledger as it stood when the run ended, as plain data (`id`, `status`, `description`, `evidence`), on every outcome — completed, stopped, or bound-exhausted." (DR-038.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Facts.every_outcome_carries_ledger

/-- "`as_payload()` is the one place the ledger becomes plain data; `stage_finished` uses it too." (DR-038.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Facts.one_payload_site

/-- "`Turn` keeps it, the session file stores it (DR-026), and the turn payload sends it to the dashboard." (DR-038.c3) -/
def c3 : Prop := type_of% @AutoSE.Pipeline.Facts.ledger_travels

/-- "The field is optional on read: a session written before it existed has none, which is not a format change and needs no version bump." (DR-038.c4) -/
def c4 : Prop := type_of% @AutoSE.Pipeline.Facts.ledger_optional_on_read

/-- DR-038 decides: every outcome, however the run ended, carries its final requirements ledger as
plain data, made in one place (`as_payload`), which the turn and the session file keep and the
turn payload sends; a session written before has none, and that is no format change. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4

/-- **DR-038**, the headline. -/
@[dr_claim "DR-038"]
theorem holds : spec :=
  ⟨@AutoSE.Pipeline.Facts.every_outcome_carries_ledger, @AutoSE.Pipeline.Facts.one_payload_site, @AutoSE.Pipeline.Facts.ledger_travels, @AutoSE.Pipeline.Facts.ledger_optional_on_read⟩

end AutoSE.DR.DR_038

