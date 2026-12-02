#import "_style.typ": lanes
#lanes(
  title: [A wrong type is silently converted],
  claim: [DR-021: a badly typed override fails naming section and key],
  input: [`max_tool_rounds: yes`\ `max_tool_rounds: 2.7`],
  expected: ([`ConfigurationError`], [names `craft.max_tool_rounds`],),
  actual: ([`True` kept (bool is int)], [2.7 becomes 2], [no error],),
)
