#import "_style.typ": lanes
#lanes(
  title: [workflow\_started is dropped],
  claim: [DR-033: the oldest entry after the first is dropped, so `workflow_started` survives],
  input: [classification events first\ then `workflow_started`\ then 399 tool calls],
  expected: ([timeline full at 400], [`workflow_started` kept],),
  actual: ([entry 0: classification], [entry 1: `workflow_started`], [`del timeline[1]` drops it],),
)
