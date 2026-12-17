#import "_style.typ": lanes
#lanes(
  title: [A 4k window is labelled the minimum],
  claim: [DR-035: each window with a note about what it means here: the minimum, tight, ...],
  input: [Ollama model served at 4,096\ floor 8,192],
  expected: ([verdict: below what AutoSE needs], [4k noted as below the minimum],),
  actual: ([verdict: below what AutoSE needs], [note picked against 32k / 2], [4k: "AutoSE's minimum"],),
)
