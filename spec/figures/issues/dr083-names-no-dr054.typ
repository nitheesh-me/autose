#import "_style.typ": lanes
#lanes(
  title: [DR-083 replaces DR-054's stage list without naming it],
  claim: [DR-001: superseding decisions must reference the DR(s) they replace],
  input: [`DR-054`: forge is Design → Plan → Execute → Validate\ `DR-083`: forge is Design → Plan → Execute],
  expected: ([DR-083 names DR-054], [a reader of DR-054 can find what replaced it],),
  actual: ([DR-083 names DR-003, DR-009, DR-068], [no mention of DR-054], [DR-054 still reads as current],),
)
