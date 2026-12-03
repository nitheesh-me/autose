#import "_style.typ": lanes
#lanes(
  title: [The time budget does not bound a stage],
  claim: [DR-009: bounded in absolute terms; a bound hit is never a success],
  input: [budget 600 s\ Plan 10 s, Execute 10 s\ Validate 3600 s, passes],
  expected: ([600 s reached in Validate], [time_budget_exhausted],),
  actual: ([checked only at stage starts], [Validate runs 3600 s], [`completed` at 3620 s],),
)
