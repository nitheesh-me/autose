#import "_style.typ": lanes
#lanes(
  title: [An overlapping `old_str` passes as unique],
  claim: [DR-007: every `old_str` matches exactly once],
  input: [file `}\n}\n}`\ old_str `}\n}`],
  expected: ([2 matches (at 0 and 2)], [batch rejected],),
  actual: ([`str.count` = 1], [replaced at 0], [edit applied],),
)
