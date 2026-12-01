import Base
import ./LAWS.bend as Laws
import ./tiers.bend as T

def Laws.ratchet_up(c, p):
  match c:
    case T.Spark{}:
      {==}
    case T.Craft{}:
      match p:
        case T.Spark{}:
          {==}
        case T.Craft{}:
          {==}
        case T.Forge{}:
          {==}
    case T.Forge{}:
      {==}

def Laws.coalesce_hides_edit():
  {==}
