# Mirror of ChangeJournal.record (src/logic/common/changes.py) over four abstract contents.
import Base

type Content is Data:
  X{}
  Y{}
  U{}
  Z{}

type Change is Data:
  Change{before: Content, after: Content}

def same(a: Content, b: Content) -> Bool:
  match a:
    case X{}:
      match b:
        case X{}:
          True{}
        case Y{}:
          False{}
        case U{}:
          False{}
        case Z{}:
          False{}
    case Y{}:
      match b:
        case X{}:
          False{}
        case Y{}:
          True{}
        case U{}:
          False{}
        case Z{}:
          False{}
    case U{}:
      match b:
        case X{}:
          False{}
        case Y{}:
          False{}
        case U{}:
          True{}
        case Z{}:
          False{}
    case Z{}:
      match b:
        case X{}:
          False{}
        case Y{}:
          False{}
        case U{}:
          False{}
        case Z{}:
          True{}

def pick(eq: Bool, ch: Change) -> Maybe<Change>:
  match eq:
    case True{}:
      None{}
    case False{}:
      Some{ch}

def first(existing: Maybe<Change>, +before: Content, +after: Content) -> Maybe<Change>:
  match existing:
    case None{}:
      pick(same(before, after), Change{before, after})
    case Some{e}:
      match e:
        case Change{+b, a}:
          pick(same(b, after), Change{b, after})

# record(existing, before, after): keep the original before, take the newest after;
# drop the entry when it returns to where it started.
def record(existing: Maybe<Change>, before: Content, after: Content) -> Maybe<Change>:
  first(existing, before, after)
