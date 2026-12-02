#import "_style.typ": lanes
#lanes(
  title: [A protocol error crashes the run],
  claim: [DR-082: no network error escapes as a crash],
  input: [runtime dies mid-response\ `IncompleteRead`],
  expected: ([classified as dropped], [retried or `error` line],),
  actual: ([not an `OSError`], [`_post_once` does not catch it], [traceback, no `error` line],),
)
