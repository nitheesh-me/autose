#import "_style.typ": lanes
#lanes(
  title: [Stream and complete disagree on a tool call],
  claim: [DR-014: the stream's result equals what `complete()` returns],
  input: [one tool call\ name `""`],
  expected: ([`complete()`: 1 call], [`stream()`: 1 call],),
  actual: ([`complete()`: 1 call], [`finish` skips empty name], [`stream()`: 0 calls],),
)
