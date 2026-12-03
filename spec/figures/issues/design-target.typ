#import "_style.typ": lanes
#lanes(
  title: [`design` in a craft run],
  claim: [DR-017: routed to the earliest stage that exists],
  input: [craft run (Plan, Execute)\ `VERDICT: FAIL design — …`],
  expected: ([no Design stage], [earliest: Plan],),
  actual: ([no Design stage], [`_resolve_target`: Execute],),
)
