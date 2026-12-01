/-
Complexity tiers and the session ratchet: `src/logic/tiers.py`, `Session.request_tier`,
`Session.choose_tier` and the tier line of `Session.restore` (`src/logic/session.py`).

DR-003: "the ratchet only moves up, never down."
DR-049: "A tier a person chooses is used as chosen; the ratchet is for classification."
DR-026: `restore()` "puts the stored tier through DR-003's ratchet rather than assigning it."

Python passes tiers around as strings, so the model keeps an explicit `Raw` input type: a
string is either a known tier or junk. `normalise_tier` maps junk to a fallback (default
`craft`), which matters for the edge cases below.
-/
import AutoSEModel.Trace

namespace AutoSE

inductive Tier where
  | spark | craft | forge
  deriving DecidableEq, Repr, Inhabited

namespace Tier

/-- `TIER_RANK`: order is the rank. -/
@[py_mirror "logic.tiers.TIER_RANK"]
def rank : Tier → Nat
  | spark => 0 | craft => 1 | forge => 2

instance : LE Tier := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Tier) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

theorem rank_injective {a b : Tier} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp_all [rank]

end Tier

/-- A tier as Python sees it: a string that may or may not name a tier. -/
inductive RawTier where
  | known (t : Tier)
  | junk
  deriving DecidableEq, Repr

/-- `normalise_tier(value, fallback=DEFAULT_TIER)`; `DEFAULT_TIER = craft`. -/
@[py_mirror "logic.tiers.normalise_tier"]
def normaliseTier (fallback : Tier := .craft) : RawTier → Tier
  | .known t => t
  | .junk => fallback

/-- `ratchet(current, proposed)`. `current` is `None` or an unknown string → `none`. -/
@[py_mirror "logic.tiers.ratchet"]
def ratchet (current : Option Tier) (proposed : RawTier) : Tier :=
  let p := normaliseTier .craft proposed
  match current with
  | none => p
  | some c => if p.rank ≤ c.rank then c else p

/-- The session's tier transitions. -/
inductive TierEvent where
  /-- `request_tier`: a classifier's proposal. -/
  | classified (proposal : RawTier)
  /-- `choose_tier`: a person's choice (`--tier`, the picker). -/
  | chosen (choice : RawTier)
  /-- `restore`: the tier stored with a resumed session record. -/
  | restored (stored : RawTier)
  deriving Repr

@[py_mirror "logic.session.Session.request_tier" "logic.session.Session.choose_tier"
  "logic.session.Session.restore"]
def stepTier (cur : Tier) : TierEvent → Tier
  | .classified p => ratchet (some cur) p
  | .chosen c => normaliseTier .craft c
  | .restored s => ratchet (some cur) s

/-! ### Proved claims -/

theorem ratchet_ge_current (c : Tier) (p : RawTier) : c ≤ ratchet (some c) p := by
  cases c <;> rcases p with ⟨_ | _ | _⟩ | _ <;> decide

/-- DR-003: classification never lowers the tier. -/
@[dr_claim "DR-003.ratchet-up"]
theorem classified_never_lowers (c : Tier) (p : RawTier) :
    c ≤ stepTier c (.classified p) :=
  ratchet_ge_current c p

/-- DR-003: … and it raises to the proposal when the proposal is higher. -/
theorem classified_reaches_proposal (c t : Tier) :
    t ≤ stepTier c (.classified (.known t)) := by
  cases c <;> cases t <;> decide

/-- DR-049: a person's choice is used as chosen, up or down. -/
@[dr_claim "DR-049.used-as-chosen"]
theorem chosen_is_used (c t : Tier) : stepTier c (.chosen (.known t)) = t := rfl

/-- DR-026: restoring never lowers the tier of the session it is restored into. -/
@[dr_claim "DR-026.restore-ratchets"]
theorem restored_never_lowers (c : Tier) (s : RawTier) : c ≤ stepTier c (.restored s) :=
  ratchet_ge_current c s

/-- Any run of classifier events alone is monotone (DR-003, over a whole session). -/
theorem classified_run_monotone (c : Tier) (ps : List RawTier) :
    c ≤ ps.foldl (fun t p => stepTier t (.classified p)) c := by
  induction ps generalizing c with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (classified_never_lowers c p) (ih _)

/-! ### Edge cases the claims do not cover (witnesses) -/

/-- A record whose stored tier is junk raises a `spark` session to `craft` on restore:
`normalise_tier` falls back to `craft` before the ratchet compares. Not a DR violation as
written, but a resume that lands on a tier nobody chose. -/
theorem restore_junk_raises_spark : stepTier .spark (.restored .junk) = .craft := rfl

/-- DR-049 says a person's lower choice "is used as chosen", but after a resume into a
session whose configured default is `craft`, the stored `spark` choice is ratcheted away. -/
theorem resume_loses_lower_choice :
    stepTier (stepTier .craft (.chosen (.known .spark)))
      (.restored (.known .spark)) = .spark ∧
    stepTier .craft (.restored (.known .spark)) = .craft :=
  ⟨rfl, rfl⟩

end AutoSE
