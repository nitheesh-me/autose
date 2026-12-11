#import "_style.typ": lanes
#lanes(
  title: [A round trip still leaves a change],
  claim: [DR-024: a file edited back to where it started leaves no change],
  input: [`big.txt` over snapshot cap\ ABCD… → ZZZZ… → ABCD…],
  expected: ([bytes equal at the end], [no change recorded],),
  actual: ([no snapshot held], [comparison skipped], [change kept, as `created`],),
)
