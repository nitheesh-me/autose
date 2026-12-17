#import "_style.typ": lanes
#lanes(
  title: [Ollama's reader never stops a reply that repeats itself],
  claim: [DR-084: a streamed reply that keeps repeating itself is stopped],
  input: [provider `ollama` (the default);\ reply repeats one line],
  expected: ([window compresses below 12%], [malformed-call retry],),
  actual: ([`OllamaChatModel.stream` overrides the reader], [no repetition check], [runs to the output cap],),
)
