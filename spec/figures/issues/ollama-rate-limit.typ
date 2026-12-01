#import "_style.typ": lanes
#lanes(
  title: [Ollama reads a rate limit as a context overflow],
  claim: [DR-079: a 429 or 5xx is never a context overflow],
  input: [HTTP 429\ "rate limit exceeded"],
  expected: ([status not 400/413/422], [retried / plain error],),
  actual: ([Ollama override: any status], [hint "exceed" matches], [ProviderContextLengthError],),
)
