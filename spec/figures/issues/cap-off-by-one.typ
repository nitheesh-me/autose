#import "_style.typ": lanes
#lanes(
  title: [The cap counts rounds, not send-backs],
  claim: [DR-009: how many times Validate may send work back],
  input: [`max_validation_iterations: 1`],
  expected: ([1 send-back allowed], [Plan, Execute, Validate, Execute, Validate],),
  actual: ([loopbacks ≥ cap on first fail], [Plan, Execute, Validate, then stop],),
)
