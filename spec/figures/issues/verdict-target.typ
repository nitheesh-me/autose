#import "_style.typ": lanes
#lanes(
  title: [A word in the reason picks the loopback stage],
  claim: [DR-017: `VERDICT: FAIL <stage> — <reason>`],
  input: [`VERDICT: FAIL — the test for the plan parser fails`],
  expected: ([no stage named], [default: Execute],),
  actual: ([first stage word anywhere], ["plan" found in reason], [run sent back to Plan],),
)
