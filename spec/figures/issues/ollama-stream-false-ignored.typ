#import "_style.typ": lanes
#lanes(
  title: [`inference.stream: false` does nothing on Ollama],
  claim: [`InferenceSettings.stream`: "`False` sends each round as one non-streaming request."],
  input: [provider `ollama` (the default);\ `inference: {stream: false}`],
  expected: ([setting read], [one plain request], [reply arrives whole],),
  actual: ([`OllamaChatModel.stream` overrides the reader], [body always `"stream": true`], [reply streams as before],),
)
