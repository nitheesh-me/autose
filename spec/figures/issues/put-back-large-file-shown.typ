#import "_style.typ": lanes
#lanes(
  title: [A restored large file is still listed],
  claim: [DR-071: a file put back as it was is not shown],
  input: [`big.txt` over snapshot limit\ written, then put back],
  expected: ([disk equals original], [not listed],),
  actual: ([change not restorable], [`_as_on_disk` skips re-read], [listed as changed],),
)
