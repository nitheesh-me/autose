# Mirror of src/logic/tiers.py `ratchet`, for comparison with spec/AutoSEModel/Tier.lean.
import Base

type Tier is Data:
  Spark{}
  Craft{}
  Forge{}

def rank(t: Tier) -> Nat:
  match t:
    case Spark{}:
      0n
    case Craft{}:
      1n
    case Forge{}:
      2n

# `rank(a) <= rank(b)` as a Bool, by case analysis (no `if` in Bend).
def le(a: Tier, b: Tier) -> Bool:
  match a:
    case Spark{}:
      True{}
    case Craft{}:
      match b:
        case Spark{}:
          False{}
        case Craft{}:
          True{}
        case Forge{}:
          True{}
    case Forge{}:
      match b:
        case Spark{}:
          False{}
        case Craft{}:
          False{}
        case Forge{}:
          True{}

# ratchet(current, proposed): the higher of the two (current kept on a tie).
def ratchet(c: Tier, p: Tier) -> Tier:
  match c:
    case Spark{}:
      p
    case Craft{}:
      match p:
        case Spark{}:
          Craft{}
        case Craft{}:
          Craft{}
        case Forge{}:
          Forge{}
    case Forge{}:
      Forge{}
