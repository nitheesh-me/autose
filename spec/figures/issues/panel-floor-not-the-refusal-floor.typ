#import "_style.typ": lanes
#lanes(
  title: [The CTX panel and the refusal use different floors],
  claim: [`advise_context`: `min_usable` is the floor the session refuses at, so the advice and the refusal never disagree],
  input: [floor in config: 65,536\ Ollama `mid:32k`\ served 32,768 of 131,072],
  expected: ([floor 65,536 for both], [panel: too small], [turn refused],),
  actual: ([panel passes 8,192;\ session passes 65,536], [turn refused: below 65,536], [panel: "The window is fine … enough for AutoSE"],),
)
