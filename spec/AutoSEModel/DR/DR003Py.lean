/-
DR-003 and DR-049 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`):
the extracted `ratchet` and `normalise_tier`, on tier names, give what the model's `ratchet` and
`normaliseTier` give (`AutoSEModel/Tier.lean`), so the rules proved there hold of the extracted
definitions too.
-/
import AutoSEModel.Tier
import AutoSEModel.Pipeline.Facts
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

/-- The extracted `is_tier` is membership in the extracted tier list. -/
theorem is_tier_reads_the_list (s : String) :
    Py.«logic».«tiers».«is_tier» s = pure (Py.«logic».«tiers».«TIERS».contains s) := by
  simp [Py.«logic».«tiers».«is_tier», Py.«logic».«tiers».«TIER_RANK», Py.«logic».«tiers».«TIERS»,
    Py.«logic».«tiers».«SPARK», Py.«logic».«tiers».«CRAFT», Py.«logic».«tiers».«FORGE»,
    Py.Dict.ofList, Py.Dict.contains, Py.List.enumerate]
  have h : (((Py.Dict.empty.set "spark" (0 : Int)).set "craft" 1).set "forge" 2).entries =
      [("spark", 0), ("craft", 1), ("forge", 2)] := by decide +kernel
  have e : ∀ a : String, (a == s) = decide (s = a) := fun a => by
    by_cases hs : s = a
    · subst hs; simp
    · have : a ≠ s := fun h => hs h.symm
      simp [hs, this]
  simp [h, e]

/-- DR-003.c1 on the extracted definitions: the tier list is one list, `TIERS` (spark, craft,
forge), and `is_tier` asks it, as the model's `isTierStr` asks `tierNamesStr`. -/
@[dr_claim "DR-003.c1"]
theorem extracted_tiers_single_source (s : String) :
    Py.«logic».«tiers».«TIERS» = AutoSE.Pipeline.Facts.tierNamesStr ∧
    Py.«logic».«tiers».«is_tier» s = pure (AutoSE.Pipeline.Facts.isTierStr s) :=
  ⟨rfl, is_tier_reads_the_list s⟩

set_option maxRecDepth 100000 in
/-- The extracted `TierSpec.rank` of a spec named after a tier is the model's rank: the tier's
place in `TIER_RANK`, built from `TIERS`. -/
theorem rank_refines (s : Py.«logic».«tiers».«TierSpec») (t : AutoSE.Tier) (h : s.name = tierName t) :
    Py.«logic».«tiers».«TierSpec».«rank» s = pure (t.rank : Int) := by
  have e : (((Py.Dict.empty.set "spark" (0 : Int)).set "craft" 1).set "forge" 2).entries =
      [("spark", 0), ("craft", 1), ("forge", 2)] := by decide +kernel
  cases t <;> simp [Py.«logic».«tiers».«TierSpec».«rank», h, tierName, Py.«logic».«tiers».«TIER_RANK»,
    Py.«logic».«tiers».«TIERS», Py.«logic».«tiers».«SPARK», Py.«logic».«tiers».«CRAFT»,
    Py.«logic».«tiers».«FORGE», Py.Dict.ofList, Py.List.enumerate, Py.Dict.getItem, Py.Dict.get?, e,
    AutoSE.Tier.rank]

/-- DR-003.c1 on the extracted definitions: a tier's rank is derived from the one list, not
hard-coded: the extracted `TierSpec.rank` of a spec named after a tier is that tier's index in
`TIERS`, which is the model's rank. -/
@[dr_claim "DR-003.c1"]
theorem extracted_rank_from_list (s : Py.«logic».«tiers».«TierSpec») (t : AutoSE.Tier)
    (h : s.name = tierName t) :
    Py.«logic».«tiers».«TierSpec».«rank» s = pure (t.rank : Int) ∧
    Py.«logic».«tiers».«TIERS».idxOf (tierName t) = t.rank :=
  ⟨rank_refines s t h, by cases t <;> decide⟩

end AutoSE.DR.DR_003
