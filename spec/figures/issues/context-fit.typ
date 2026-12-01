#import "_style.typ": lanes
#lanes(
  title: [Fitting drops this turn's tool results],
  claim: [`_fit`: keep the system prompt, the request, the turn to answer],
  input: [old exchange\ current request\ huge result, small result],
  expected: ([pin current request], [keep newest rounds that fit],),
  actual: ([pin oldest user message], [rounds after latest user turn not eligible], [all tool results dropped],),
)
