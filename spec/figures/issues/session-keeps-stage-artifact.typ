#import "_style.typ": lanes
#lanes(
  title: [Session memory holds a stage artifact],
  claim: [DR-004: session memory never sees full per-stage artifacts],
  input: [a completed `craft` turn],
  expected: ([answer distilled], [artifact stays in the run],),
  actual: ([answer = `execution_summary`], [`_record` stores it], [artifact in session history],),
)
