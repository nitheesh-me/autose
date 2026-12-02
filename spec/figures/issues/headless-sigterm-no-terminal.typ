#import "_style.typ": lanes
#lanes(
  title: [A terminated run has no terminal line],
  claim: [DR-027: the stream ends with exactly one `result` or `error`],
  input: [`autose --json` turn running\ `kill <pid>`],
  expected: ([SIGTERM caught], [one `error` line],),
  actual: ([`SystemExit(143)` raised], [not caught by `run_headless`], [stream ends after `started`],),
)
