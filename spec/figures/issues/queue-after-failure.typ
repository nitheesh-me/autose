#import "_style.typ": lanes
#lanes(
  title: [The queue advances after a failed turn],
  claim: [DR-042: after a stopped or failed turn, the queue is held],
  input: [turn ends `attempts_exhausted`\ 2 prompts queued],
  expected: ([card: failed], [queue held],),
  actual: ([card: failed], [ended_cleanly: not cancelled], [next prompt starts],),
)
