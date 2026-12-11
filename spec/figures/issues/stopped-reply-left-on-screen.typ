#import "_style.typ": lanes
#lanes(
  title: [A reply stopped for repeating itself stays on screen, with no notice],
  claim: [DR-014: the text the user sees is the text of the turn the loop acted on],
  input: [spark tier, vllm;\ reply repeats one line],
  expected: ([repetition stop (DR-084)], [shown text marked discarded], [retried answer],),
  actual: ([repetition stop (DR-084)], [44 cut-off lines stay; terminal prints nothing], [retried answer right under them],),
)
