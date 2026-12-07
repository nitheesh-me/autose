import Base
import ./tiers.bend as T
import ./journal.bend as J

# DR-003: the ratchet never lowers the tier.
law ratchet_up:
  for c: T.Tier
  for p: T.Tier
  {T.le(c, T.ratchet(c, p)) == True{} : Bool}

# DR-024 (refuted before the fix for issue #14; models that earlier code): coalescing X->Y then
# U->Z keeps X->Z, so undo restores X.
law coalesce_hides_edit:
  {J.record(J.record(None{}, J.X{}, J.Y{}), J.U{}, J.Z{}) == Some{J.Change{J.X{}, J.Z{}}} : Maybe<J.Change>}
