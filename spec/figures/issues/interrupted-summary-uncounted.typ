#import "_style.typ": lanes
#lanes(
  title: [ctrl-c during the history summary loses an exchange silently],
  claim: [DR-004: if compression fails, the oldest raw exchange is dropped (logged, not silent)],
  input: [history bound 1; second turn ends; ctrl-c twice during its summary request],
  expected: ([oldest exchange summarised, or dropped], [`dropped` counted, the loss logged], [turn saved to disk], [screen says what happened],),
  actual: ([`record` pops the oldest exchange first], [`KeyboardInterrupt` passes `except Exception`], [exchange gone, `dropped = 0`, no event], [`persist()` skipped], [terminal: "this turn was not recorded"; `/undo` still reverts it],),
)
