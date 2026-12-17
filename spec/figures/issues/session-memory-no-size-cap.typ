#import "_style.typ": lanes
#lanes(
  title: [An exchange of any size is kept],
  claim: [DR-004: every scope has a hard cap and fails explicitly on overflow],
  input: [`record("p", "x" * 5_000_000)`],
  expected: ([cap applies], [truncated or refused],),
  actual: ([only count is capped], [exchange appended], [5,000,000 chars stored],),
)
