/-
DR-032: The Pro Edition Is the Decision-Record and Knowledge Layer; the Dashboard Ships in Both.

Partly superseded by DR-054, which brings `forge` to the free edition. The two rules it replaces
are stated as written, beside their successors in `DR_054`, and each conflict is proved:
`forgeNotATier` (DR-032.c2) against `DR_054.forgeStartsWithDesign`, and `forgeConfigIgnored`
(DR-032.c4) against `DR_054.forgeConfigHonoured`; `superseded_by_DR_054` is the conflict at
headline level. What DR-032 still decides in code is the routing of a loopback to Design when a
tier has no Design stage (c3), which is the headline.

Registered out of scope in `spec/claims/DR-032.toml`, with their reasons:
* DR-032.c1: Product edition split; the knowledge layer is absent from this source tree.
* DR-032.c2: Superseded by DR-054 (stated here as `forgeNotATier`).
* DR-032.c4: Superseded by DR-054 (stated here as `forgeConfigIgnored`).
* DR-032.c5: Build/edition packaging property, not runtime behaviour.
-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.DR.DR054

namespace AutoSE.DR.DR_032
open AutoSE

/-- "A validator that asks to loop back to `design` is routed to Execute, the same way `craft` handled it before." (DR-032.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Facts.craft_design_to_execute

/-- "`forge` is not a tier, so a `forge` name read from elsewhere normalises to the default
tier: a Pro session file, a stale `--tier`, or a model that answers `forge` all land on
`craft`, never on an error." (DR-032.c2, as written; superseded by DR-054.) -/
def forgeNotATier : Prop :=
  Pipeline.Facts.tierSpecStages.lookup "forge" = none ∧
    Pipeline.Facts.normaliseTierStr "forge" = "craft"

/-- "A Pro config's `tuning.forge` section and `prompts.design` override are ignored."
(DR-032.c4, as written; superseded by DR-054.) -/
def forgeConfigIgnored : Prop :=
  "forge" ∉ Dashboard.Facts.tuningSections ∧ "design" ∉ Dashboard.Facts.knownPromptNames

/-- DR-032.c2 and DR-054's forge tier cannot both hold. -/
theorem forge_tier_superseded : ¬ (forgeNotATier ∧ DR_054.forgeStartsWithDesign) := by
  rintro ⟨⟨h, -⟩, h', -⟩
  rw [h] at h'; cases h'

/-- DR-032.c4 and DR-054's honoured forge config cannot both hold. -/
theorem forge_config_superseded : ¬ (forgeConfigIgnored ∧ DR_054.forgeConfigHonoured) := by
  rintro ⟨⟨h, -⟩, h', -⟩
  exact h h'

/-- DR-032 decides, of what is code in this tree: with no Design stage in the tier, a
validator's loopback to Design goes to Execute. -/
def spec : Prop := c3

/-- DR-032 as written (its code rules: no forge tier, forge config ignored, and the loopback)
and DR-054's headline cannot both hold. -/
theorem superseded_by_DR_054 :
    ¬ ((forgeNotATier ∧ forgeConfigIgnored ∧ spec) ∧ DR_054.spec) := by
  rintro ⟨⟨h, -, -⟩, h', -⟩
  exact forge_tier_superseded ⟨h, h'⟩

/-- **DR-032**, the headline. -/
@[dr_claim "DR-032"]
theorem holds : spec :=
  @AutoSE.Dashboard.Facts.craft_design_to_execute

end AutoSE.DR.DR_032
