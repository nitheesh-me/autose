#import "_style.typ": lanes
#lanes(
  title: [Attempt numbers repeat after the trim],
  claim: [DR-004: the retry digest keeps an attempt count],
  input: [five `record_attempt("execute", …)`],
  expected: ([count all attempts], [kept: 3, 4, 5],),
  actual: ([number = kept count + 1], [three kept at most], [attempts kept: 3, 4, 4],),
)
