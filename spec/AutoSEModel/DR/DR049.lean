/-
DR-049: A Tier a Person Chooses Is Used as Chosen; the Ratchet Is for Classification.

Every rule of the DR as a named `Prop` over the tier model (`AutoSEModel.Tier`), each quoting
the sentence it states, and the DR's headline `spec`, proved as `holds`.

Not about code: the Context, the "Positive"/"Negative" consequences as statements of value, and
"Alternatives considered" (registered as out of scope in `spec/claims/DR-049.toml`).
-/
import AutoSEModel.Tier
import AutoSEModel.Pipeline.Facts
import AutoSEModel.DR.DR003Py

namespace AutoSE.DR.DR_049
open AutoSE

/-- The functions under `src/` that call `Session.choose_tier`: the dashboard's picker
(`SessionBridge.request_tier`), a tier named with a request (`Session.stream`) and the terminal's
`/tier` (`tui.commands._tier`). Read from the source by `test_dr049_facts`. -/
def chooseTierCallers : List String :=
  ["gui.bridge.SessionBridge.request_tier", "logic.session.Session.stream", "tui.commands._tier"]

/-- "`request_tier` keeps the ratchet and is used only for classification." -/
def ratchetForClassification : Prop :=
  Pipeline.Facts.requestTierCallers.all (·.2) = true ∧
  ∀ c p, stepTier c (.classified p) = ratchet (some c) p

/-- "`choose_tier` sets the tier the person picked, higher or lower. The dashboard's picker, the
terminal's `/tier` and a tier named with a request all use it." The callers of
`Session.choose_tier` are those three (`chooseTierCallers`, read from the source). -/
def choiceUsedAsChosen : Prop :=
  (∀ c t, stepTier c (.chosen (.known t)) = t) ∧
  chooseTierCallers =
    ["gui.bridge.SessionBridge.request_tier", "logic.session.Session.stream", "tui.commands._tier"]

/-- "Auto classification after a manual choice still ratchets from the chosen tier." -/
def classifyFromChoice : Prop :=
  ∀ c t p, stepTier (stepTier c (.chosen (.known t))) (.classified p) = ratchet (some t) p

/-- "That only happens on an explicit choice": the tier goes down only when a person chooses
one; classification and a restored record never lower it. (The rest of that sentence, "which is
shown in the picker and announced as a tier change", is what the page and the terminal print,
registered out of scope as DR-049.c8.) -/
def lowerOnlyByChoice : Prop :=
  ∀ c e, (stepTier c e).rank < c.rank → ∃ x, e = .chosen x

/-- DR-049 decides that a person's tier choice is applied as made, up or down, while the
classifier keeps DR-003's ratchet, starting from the chosen tier. -/
def spec : Prop :=
  ratchetForClassification ∧ choiceUsedAsChosen ∧ classifyFromChoice ∧ lowerOnlyByChoice

theorem lower_only_by_choice : lowerOnlyByChoice := by
  intro c e h
  cases e with
  | classified p => exact absurd (ratchet_ge_current c p) (Nat.not_le.mpr h)
  | chosen x => exact ⟨x, rfl⟩
  | restored s => exact absurd (ratchet_ge_current c s) (Nat.not_le.mpr h)

/-- **DR-049.c4.** A tier is lowered only by an explicit choice. -/
@[dr_claim "DR-049.c4"]
theorem lowered_only_by_choice : lowerOnlyByChoice := lower_only_by_choice

/-- **DR-049**, the headline: every rule above holds of the model. -/
@[dr_claim "DR-049"]
theorem holds : spec :=
  ⟨Pipeline.Facts.request_tier_for_classification, ⟨chosen_is_used, rfl⟩,
    fun c t p => (Pipeline.Facts.classify_after_choice c t p).1, lower_only_by_choice⟩

end AutoSE.DR.DR_049
