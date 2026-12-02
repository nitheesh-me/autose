#import "_style.typ": lanes
#lanes(
  title: [Template markers leak into reasoning],
  claim: [DR-016: markers are stripped from the reasoning channel],
  input: [Ollama `thinking`: `<|channel>hi`\ or `<|` + 70 chars + `<|`, `end|>`],
  expected: ([filter holds from `<|`], [marker removed],),
  actual: ([Ollama path: no filter], [long fragment released whole], [`<|end|>` in reasoning],),
)
