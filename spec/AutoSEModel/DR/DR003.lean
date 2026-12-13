/-
DR-003: Classify Prompts into Complexity Tiers and Ratchet Upward Within a Session.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-003.toml`, with their reasons:
* DR-003.c5: Stage list superseded by DR-083: craft and forge no longer run Validate. Stated as
  written (`craftValidates`) and refuted (`craft_stages_superseded`).
-/
import AutoSEModel.Pipeline.Classifier
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Review
import AutoSEModel.Pipeline.SparkGate
import AutoSEModel.Tier

namespace AutoSE.DR.DR_003

/-- "will define an ordered list of complexity tiers (e.g. `spark`, `craft`, `forge`) as a single source of truth, that all routing, CLI options, and session-state code derive from rather than re-hardcoding." (DR-003.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Facts.tiers_single_source

/-- "with a deterministic text-scan fallback if the model's structured response is unparsable, defaulting to the mid tier on total failure." (DR-003.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Classifier.fallback_scan_then_mid

/-- "When a new prompt classifies to a lower tier than the session's current tier, the session's existing (higher) tier is used instead — the ratchet only moves up, never down, for the lifetime of the session." (DR-003.c3) -/
def c3 : Prop := type_of% @AutoSE.classified_never_lowers

/-- "No planning stage, no requirements ledger, no multi-stage flow — the tier stays no-write or near-no-write by design." (DR-003.c4) -/
def c4 : Prop := type_of% @AutoSE.Pipeline.Facts.spark_changes_at_most_one_file

/-- "`craft`'s pipeline with one stage added in front: **Design**" (DR-003.c6) -/
def c6 : Prop := type_of% @AutoSE.Pipeline.Facts.forge_shape

/-- "A pass/fail verdict from Validate may loop back to Design (`forge` only), Plan, or Execute with targeted feedback instead of restarting from scratch, bounded by an attempt cap and a time budget when they are set; both are off by default (DR-030)." (DR-003.c7) -/
def c7 : Prop := type_of% @AutoSE.Pipeline.Runner.loopbacks_bounded_when_set

/-- "No planning stage, no requirements ledger, no multi-stage flow" (DR-003.c8) -/
def c8 : Prop := type_of% @AutoSE.Pipeline.Facts.spark_has_no_pipeline

/-- "One spark turn changes at most one file." (DR-003.c9) -/
def c9 : Prop := type_of% @AutoSE.Pipeline.Facts.spark_changes_at_most_one_file

/-- "The refusal comes before the approval gate: with `approval.require_edit_approval: true`, an edit to a second file is refused without asking the person, since no answer would let it run." (DR-003.c10) -/
def c10 : Prop := type_of% @AutoSE.Pipeline.SparkGate.second_file_refused_before_the_gate

/-- "**Plan** … → **Execute** … → **Validate** (independently check the result against the
ledger and issue a fail-closed verdict)." (DR-003.c5, as written; superseded by DR-083): craft
runs Plan, Execute and Validate. -/
def craftValidates : Prop := Pipeline.Facts.craftStages = ["plan", "execute", "validate"]

/-- DR-003.c5 as written and DR-083's stage list cannot both hold. -/
theorem craft_stages_superseded : ¬ craftValidates := by
  unfold craftValidates; rw [Pipeline.Facts.no_validate_stage.1]; decide

/-- DR-003 decides: each request is classified into one of an ordered list of tiers (spark,
craft, forge), with a text-scan fallback and the mid tier on total failure; within a session the
tier only ratchets upward; spark is one no-plan turn that changes at most one file, and craft
and forge are staged pipelines with Design in front for forge. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10

/-- **DR-003**, the headline. -/
@[dr_claim "DR-003"]
theorem holds : spec :=
  ⟨@AutoSE.Pipeline.Facts.tiers_single_source, @AutoSE.Pipeline.Classifier.fallback_scan_then_mid, @AutoSE.classified_never_lowers, @AutoSE.Pipeline.Facts.spark_changes_at_most_one_file, @AutoSE.Pipeline.Facts.forge_shape, @AutoSE.Pipeline.Runner.loopbacks_bounded_when_set, @AutoSE.Pipeline.Facts.spark_has_no_pipeline, @AutoSE.Pipeline.Facts.spark_changes_at_most_one_file, @AutoSE.Pipeline.SparkGate.second_file_refused_before_the_gate⟩

end AutoSE.DR.DR_003

