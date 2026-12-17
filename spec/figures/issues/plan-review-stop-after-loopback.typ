#import "_style.typ": lanes
#lanes(
  title: ["Nothing changed" after a write],
  claim: [DR-045: stop at plan review ends the run with nothing changed],
  input: [approve plan, Execute writes\ Validate: FAIL plan\ stop at second review],
  expected: ([run ends], [nothing changed],),
  actual: ([`retry.py` written], [re-plan reviewed, stopped], [says nothing changed],),
)
