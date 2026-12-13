/-
DR-005: Canonical Requirements Ledger and Fail-Closed Validation.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`.

DR-083 stopped running Validate in `craft` and `forge`, so the rule about the verifying stage's
ledger (c3) is dormant, not false: it describes what the runner does whenever a Validate stage
runs, and that code is left in place (DR-083.c8). `compatible_with_DR_083` shows the headline
holds beside DR-083's stage lists.

-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Ledger
import AutoSEModel.Pipeline.Runner
import AutoSEModel.Verdict
import AutoSEModel.DR.DR005Py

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

open AutoSE.Pipeline.Ledger in
/-- "A difference in whitespace alone is not other text." (DR-005.c7): a later stage's
requirement whose words are the plan's is not noted as other text, whatever whitespace lies
between them. -/
@[dr_claim "DR-005.c7"]
theorem whitespace_alone_not_other_text (planned : List LReq) (a p : LReq)
    (hp : plannedFor planned a.id = some p) (hw : words p.description = words a.description) :
    textDiffers planned a = false := by
  simp [textDiffers, hp, hw]

def c7 : Prop := type_of% @whitespace_alone_not_other_text

/-- DR-005 decides: the plan's requirements ledger is the canonical record of the work, parsed by
code and refused when malformed; later stages echo exactly its IDs and change only status and
evidence, never the text, a difference in whitespace alone not counting as other text; and a claimed pass with anything not verified is overridden into a
loopback naming what is unmet. -/
def spec : Prop := (c2 ∧ c4) ∧ (c1 ∧ c5 ∧ c6 ∧ c7) ∧ c3

/-- **DR-005**, the headline. -/
@[dr_claim "DR-005"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Pipeline.Facts.parse_is_deterministic,
     @AutoSE.Pipeline.Runner.invalid_ledger_never_canonical⟩,
   ⟨@AutoSE.Pipeline.Ledger.same_ids_iff, @AutoSE.Pipeline.Ledger.downstream_updates_status_only,
     @AutoSE.Pipeline.Ledger.downstream_updates_status_only, whitespace_alone_not_other_text⟩,
   @AutoSE.unmet_feedback_names_ids⟩

/-- DR-005 and DR-083 hold together: no tier runs Validate now, and what DR-005 says of a
verifying stage still holds of the code that runs one. -/
theorem compatible_with_DR_083 :
    spec ∧ Pipeline.Facts.craftStages = ["plan", "execute"] ∧
      Pipeline.Facts.forgeStages = ["design", "plan", "execute"] :=
  ⟨holds, Pipeline.Facts.no_validate_stage.1, Pipeline.Facts.no_validate_stage.2.1⟩

end AutoSE.DR.DR_005

