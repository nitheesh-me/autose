#import "_style.typ": lanes
#lanes(
  title: [A later session sorts first],
  claim: [DR-026: ids are time-ordered, so a listing is chronological],
  input: [New York, 2026-11-01\ 01:30 EDT, then 01:10 EST],
  expected: ([ids in UTC order], [later id sorts last],),
  actual: ([`localtime()` repeats the hour], [`…-011000-…` \< `…-013000-…`], [later session sorts first],),
)
