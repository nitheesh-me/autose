#import "_style.typ": lanes
#lanes(
  title: [An output-capped turn ends as answered],
  claim: [DR-019: a turn stopped by the output cap gets `output_budget_exhausted`],
  input: [round 1: "Let me look." + tool call\ round 2: empty, `finish_reason=length`],
  expected: ([empty turn, `length`], [`output_budget_exhausted`],),
  actual: ([draft is non-empty], [`length` check skipped], [`answered`: "Let me look."],),
)
