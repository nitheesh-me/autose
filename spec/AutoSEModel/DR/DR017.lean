/-
DR-017: The Ledger Tolerates Presentation Variance, and the Verdict Is Derived, Not Asked For.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Amended by #3: a missing loopback stage goes to Execute (c12). The rule before it, the earliest
stage that exists, is `earliestStageBefore`, and `earliest_stage_superseded` proves the conflict.

-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Ledger
import AutoSEModel.Verdict
import AutoSEModel.DR.DR017Py

namespace AutoSE.DR.DR_017

/-- "an em dash, en dash, or hyphen as the separator;" (DR-017.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Ledger.separator_is_presentation

/-- "any capitalisation of a status name, normalised to its canonical spelling;" (DR-017.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Ledger.status_case_normalised

/-- "prose after the ledger — the section ends at the first line that is not a ledger item, once at least one item has been read." (DR-017.c3) -/
def c3 : Prop := type_of% @AutoSE.Pipeline.Ledger.prose_ends_ledger

/-- "a duplicate requirement ID;" (DR-017.c4) -/
def c4 : Prop := type_of% @AutoSE.Pipeline.Ledger.parsed_ids_distinct

/-- "a status belonging to a different stage's vocabulary — `Implemented` must never be readable as `Verified`;" (DR-017.c5) -/
def c5 : Prop := type_of% @AutoSE.Pipeline.Ledger.status_in_vocabulary

/-- "a malformed line before any valid item, which means the format is wrong rather than merely finished." (DR-017.c6) -/
def c6 : Prop := type_of% @AutoSE.Pipeline.Ledger.malformed_first_line_rejected

/-- "`require_same_ids` compares the parsed IDs against the canonical ledger, so a requirement lost to a malformed line downstream surfaces as "dropped R2"" (DR-017.c7) -/
def c7 : Prop := type_of% @AutoSE.Pipeline.Ledger.lost_requirement_is_dropped

/-- "**Any requirement not `Verified`** → loopback, naming the specific unmet IDs, regardless of what the line says. A claimed pass here is recorded as *overridden*" (DR-017.c8) -/
def c8 : Prop := type_of% @AutoSE.unmet_feedback_names_ids

/-- "**An explicit `FAIL`** → loopback, honoured even with every requirement verified." (DR-017.c9) -/
def c9 : Prop := type_of% @AutoSE.Pipeline.Facts.explicit_fail_honoured

/-- "**No readable verdict line** → loopback. An unreadable gate is not a passed gate." (DR-017.c10) -/
def c10 : Prop := type_of% @AutoSE.no_line_fails

/-- "**`PASS` with every requirement verified** → pass." (DR-017.c11) -/
def c11 : Prop := type_of% @AutoSE.pass_iff

/-- "A loopback target naming a stage the running tier does not have — `design` under `craft` — is routed to Execute (or to the tier's first stage, when it has no Execute) rather than failing the runner." (DR-017.c12) -/
def c12 : Prop := type_of% @AutoSE.missing_stage_goes_to_execute

/-- "The runner reads a single `VERDICT: PASS` / `VERDICT: FAIL <stage> — <reason>` line" (DR-017.c13) -/
def c13 : Prop := type_of% @AutoSE.target_from_slot_only

/-- DR-017's loopback rule before the #3 amendment: a target the tier does not have went to "the
earliest stage that exists, which in craft is Plan" (Discussion #137). -/
def earliestStageBefore : Prop :=
  ∀ (s : AutoSE.Stage) (av : List AutoSE.Stage), s ∉ av → av ≠ [] →
    AutoSE.resolveTarget (some s) av = av.headD .execute

/-- The rule before #3 and DR-017.c12 cannot both hold: `design` under craft goes to Execute,
not to Plan. -/
theorem earliest_stage_superseded : ¬ (earliestStageBefore ∧ c12) := by
  rintro ⟨h, h12⟩
  have b := h .design [.plan, .execute] (by decide) (by simp)
  rw [h12 .design [.plan, .execute] (by decide)] at b
  revert b; decide

/-- DR-017 decides: the requirements ledger is read tolerantly where only presentation varies (any
dash as the separator, any capitalisation of a status, prose after the ledger) and strictly where
meaning would change (a duplicate ID, a status from another stage, a malformed line before any
item, a requirement lost downstream); the verdict is derived from one `VERDICT:` line and the
ledger together: it passes only when the line says PASS and every requirement is `Verified`, and
loops back, naming what is unmet, otherwise; a loopback to a stage the tier does not have goes to
Execute. -/
def spec : Prop := (c1 ∧ c2 ∧ c3) ∧ (c4 ∧ c5 ∧ c6 ∧ c7) ∧ (c13 ∧ c8 ∧ c9 ∧ c10 ∧ c11) ∧ c12

/-- **DR-017**, the headline. -/
@[dr_claim "DR-017"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Pipeline.Ledger.separator_is_presentation, @AutoSE.Pipeline.Ledger.status_case_normalised, @AutoSE.Pipeline.Ledger.prose_ends_ledger⟩, ⟨@AutoSE.Pipeline.Ledger.parsed_ids_distinct, @AutoSE.Pipeline.Ledger.status_in_vocabulary, @AutoSE.Pipeline.Ledger.malformed_first_line_rejected, @AutoSE.Pipeline.Ledger.lost_requirement_is_dropped⟩, ⟨@AutoSE.target_from_slot_only, @AutoSE.unmet_feedback_names_ids, @AutoSE.Pipeline.Facts.explicit_fail_honoured, @AutoSE.no_line_fails, @AutoSE.pass_iff⟩, @AutoSE.missing_stage_goes_to_execute⟩

end AutoSE.DR.DR_017

