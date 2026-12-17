#import "_style.typ": lanes
#lanes(
  title: [An Execute that changed nothing keeps its lost ledger],
  claim: [DR-085: only a run that changed a file keeps the ledger; one that changed nothing runs again],
  input: [Execute writes `agent.py` with its own content,\ then reports without a ledger],
  expected: ([nothing changed], [Execute runs again],),
  actual: (["Wrote 1 line(s)" is recorded as a change], [ledger kept as In Progress;\ no retry],),
)
