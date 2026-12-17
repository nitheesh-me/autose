#import "_style.typ": lanes
#lanes(
  title: [Connect sends a key it is about to refuse],
  claim: [DR-036.c2: a key must contain no whitespace or control character: anything else is a paste error or an attempt to inject a header],
  input: [Connect to a server, key `sk-test 000` (a space inside)],
  expected: ([not a key: refused before the probe], [the server is not sent it],),
  actual: ([probe `GET /v1/models` with `Bearer sk-test 000`], [server answers 200], [store refuses the key], [the server already has it],),
)
