#import "_style.typ": lanes
#lanes(
  title: [A file past the cap disappears],
  claim: [DR-024: a file past the cap is reported, never silently dropped],
  input: [cap 1 file\ writes to `a` and `b`],
  expected: ([`b` listed, not restorable], [undo incomplete],),
  actual: ([`b` discarded], [only a counter changes], [undo says complete],),
)
