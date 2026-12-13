/-
DR-003 and DR-049 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`):
the extracted `ratchet` and `normalise_tier`, on tier names, give what the model's `ratchet` and
`normaliseTier` give (`AutoSEModel/Tier.lean`), so the rules proved there hold of the extracted
definitions too.
-/
import AutoSEModel.Tier
import PyExtracted.Src.Logic.Tiers

namespace AutoSE.DR.DR_003

/-- A tier as the Python names it. -/
def tierName : AutoSE.Tier → String
  | .spark => "spark" | .craft => "craft" | .forge => "forge"

set_option maxRecDepth 100000 in
/-- The extracted `ratchet`, on tier names, is the model's. -/
theorem ratchet_refines (c t : AutoSE.Tier) :
    Py.«logic».«tiers».«ratchet» (some (tierName c)) (tierName t) =
      pure (tierName (AutoSE.ratchet (some c) (.known t))) := by
  cases c <;> cases t <;> rfl

set_option maxRecDepth 100000 in
/-- With no current tier, the extracted `ratchet` takes the proposal. -/
theorem ratchet_none_refines (t : AutoSE.Tier) :
    Py.«logic».«tiers».«ratchet» none (tierName t) =
      pure (tierName (AutoSE.ratchet none (.known t))) := by
  cases t <;> rfl

set_option maxRecDepth 100000 in
/-- The extracted `normalise_tier`, on a tier name, is the model's: the tier itself. -/
theorem normalise_refines (t : AutoSE.Tier) :
    Py.«logic».«tiers».«normalise_tier» (tierName t) "craft" =
      pure (tierName (AutoSE.normaliseTier .craft (.known t))) := by
  cases t <;> rfl

/-- DR-003.c3 on the extracted definition: the session's tier put through the extracted `ratchet`
with any proposed tier never comes out lower. -/
@[dr_claim "DR-003.c3" "DR-003.c12"]
theorem extracted_ratchet_never_lowers (c t : AutoSE.Tier) :
    ∃ r, Py.«logic».«tiers».«ratchet» (some (tierName c)) (tierName t) = pure (tierName r) ∧ c ≤ r :=
  ⟨_, ratchet_refines c t, AutoSE.ratchet_ge_current c (.known t)⟩

/-- DR-049.c2 on the extracted definition: a tier named as chosen comes out of the extracted
`normalise_tier` as itself, up or down. (`choose_tier` itself is not extracted yet.) -/
@[dr_claim "DR-049.c2" "DR-003.c11"]
theorem extracted_choice_is_used (t : AutoSE.Tier) :
    Py.«logic».«tiers».«normalise_tier» (tierName t) "craft" = pure (tierName t) := by
  rw [normalise_refines]; rfl

end AutoSE.DR.DR_003
