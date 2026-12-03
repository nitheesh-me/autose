#import "_style.typ": lanes
#lanes(
  title: [-1 history crashes every turn],
  claim: [DR-030: session memory accepts `-1` for no limit],
  input: [`max_history_exchanges: -1`\ a turn completes],
  expected: ([`-1` means no bound], [exchange recorded],),
  actual: ([bound kept as `-1`], [`len > -1` always true], [`pop` on empty list],),
)
