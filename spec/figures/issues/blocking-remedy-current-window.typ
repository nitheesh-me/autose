#import "_style.typ": lanes
#lanes(
  title: [The remedy repeats the current window],
  claim: [DR-034: the remedy is never the value already in use],
  input: [served 4,096\ maximum 4,096\ minimum 8,192],
  expected: ([verdict `blocking`], [no remedy, or a larger model],),
  actual: ([verdict `blocking`], [target = min(32,768, 4,096)], ["raise it to 4,096"],),
)
