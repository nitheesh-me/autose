#import "_style.typ": lanes
#lanes(
  title: [A dropped exchange leaves no trace],
  claim: [DR-004: a dropped exchange is logged, not silent],
  input: [summariser raises\ two exchanges, one kept],
  expected: ([oldest exchange dropped], [drop is logged],),
  actual: ([oldest exchange dropped], [counters incremented], [nobody reads them],),
)
