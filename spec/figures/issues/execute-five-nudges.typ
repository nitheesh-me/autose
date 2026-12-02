#import "_style.typ": lanes
#lanes(
  title: [Execute nudges a silent model five times],
  claim: [DR-019: at most two nudges per agent call, then `empty_answer`],
  input: [Execute stage\ six empty turns],
  expected: ([two nudges], [ends `empty_answer`],),
  actual: ([two DR-019 nudges], [three no-change nudges], [five nudges, six rounds],),
)
