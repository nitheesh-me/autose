#import "_style.typ": lanes
#lanes(
  title: [An explicit FAIL becomes a re-check],
  claim: [DR-068: a pass that checked nothing is run again once],
  input: [R1 Verified, R2 Unverified\ `VERDICT: FAIL execute — returns None on empty input`],
  expected: ([a defect was found], [Execute gets the defect],),
  actual: ([all unmet are Unverified], [feedback replaced], [Validate re-runs, defect dropped],),
)
