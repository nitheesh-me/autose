#import "_style.typ": lanes
#lanes(
  title: [Two texts for one refusal],
  claim: [DR-058: a turn refuses with the same message a switch gives],
  input: [ollama-cloud\ stored key removed],
  expected: ([switch message], [turn: same text],),
  actual: ([switch: "settings or set"], [turn: "settings, or set"], [messages differ],),
)
