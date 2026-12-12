/-
DR-005: Canonical Requirements Ledger and Fail-Closed Validation.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Ledger
import AutoSEModel.Pipeline.Runner
import AutoSEModel.Verdict

namespace AutoSE.DR.DR_005

/-- "must echo back **exactly the same IDs** — never inventing, dropping, splitting, or renaming them" (DR-005.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Ledger.same_ids_iff

/-- "`src/logic/` parses this section with deterministic code (no additional LLM call) into immutable requirement records" (DR-005.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Facts.parse_is_deterministic

/-- "The runner independently parses the verification stage's ledger and overrides a claimed pass into a loopback (with the specific unmet requirement IDs surfaced as feedback) if any requirement is missing, unverified, or marked failed." (DR-005.c3) -/
def c3 : Prop := type_of% @AutoSE.unmet_feedback_names_ids

/-- "A structurally invalid ledger (bad IDs, wrong format) is itself treated as a stage failure, not silently ignored, and blocks that stage's output from becoming canonical state." (DR-005.c4) -/
def c4 : Prop := type_of% @AutoSE.Pipeline.Runner.invalid_ledger_never_canonical

/-- "updating only the status value and, for the implementation stage, attaching evidence (files/tests touched) per requirement." (DR-005.c5) -/
def c5 : Prop := type_of% @AutoSE.Pipeline.Ledger.downstream_updates_status_only

/-- "A downstream ledger that gives a requirement other text does not change it: the run keeps the text the plan wrote and takes only the stage's status and evidence. The difference is noted in that stage's feedback ("requirement text is fixed by the plan"); the stage is not refused over it." (DR-005.c6) -/
def c6 : Prop := type_of% @AutoSE.Pipeline.Ledger.downstream_updates_status_only

/-- DR-005 decides: Canonical Requirements Ledger and Fail-Closed Validation. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6

/-- **DR-005**, the headline. -/
@[dr_claim "DR-005"]
theorem holds : spec :=
  ⟨@AutoSE.Pipeline.Ledger.same_ids_iff, @AutoSE.Pipeline.Facts.parse_is_deterministic, @AutoSE.unmet_feedback_names_ids, @AutoSE.Pipeline.Runner.invalid_ledger_never_canonical, @AutoSE.Pipeline.Ledger.downstream_updates_status_only, @AutoSE.Pipeline.Ledger.downstream_updates_status_only⟩

end AutoSE.DR.DR_005

