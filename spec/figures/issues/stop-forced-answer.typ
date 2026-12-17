#import "_style.typ": lanes
#lanes(
  title: [A stop during the forced answer ends `completed`],
  claim: [DR-030: a stopped run is `cancelled`, never a success],
  input: [Validate stalls\ person presses Stop],
  expected: ([stop seen], [`cancelled`],),
  actual: ([forced answer (no cancel check)], [PASS judged, no cancel check], [`completed`],),
)
