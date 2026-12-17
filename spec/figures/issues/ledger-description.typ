#import "_style.typ": lanes
#lanes(
  title: [A stage may rewrite what a requirement says],
  claim: [DR-005: downstream stages update only the status value],
  input: [Plan: R1 — divide() raises ValueError\ Execute: R1 — documented that divide() may fail],
  expected: ([description changed], [ledger rejected],),
  actual: ([`require_same_ids`: IDs equal], [weaker R1 becomes canonical], [Validate checks the weaker R1],),
)
