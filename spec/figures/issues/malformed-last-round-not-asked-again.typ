#import "_style.typ": lanes
#lanes(
  title: [Last round's malformed reply is not asked again],
  claim: [DR-039: runs the next round in the same call],
  input: [`max_tool_rounds: 1`\ round 1's reply malformed],
  expected: ([asked again], [next round runs],),
  actual: ([`tool_call_malformed`: "asked it to write it again (1/3)"], [round cap ends the call], [no second request: "Stopped early"],),
)
