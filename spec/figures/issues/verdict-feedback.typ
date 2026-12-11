#import "_style.typ": lanes
#lanes(
  title: [Claimed PASS hides the unmet IDs],
  claim: [DR-005: a refused pass loops back with the unmet IDs surfaced as feedback],
  input: [R1 Verified\ R2 Failed\ `VERDICT: PASS — all good`],
  expected: ([pass refused], [feedback: R2 is not verified], [Execute fixes R2],),
  actual: ([pass refused], [feedback: "all good"], [Execute told "all good"],),
)
