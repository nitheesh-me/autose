#import "_style.typ": lanes
#lanes(
  title: [The diff section is one over the limit],
  claim: [DR-071: at most 12,000 characters of diff are included],
  input: [two created files\ 6,000-char diff each],
  expected: ([total ≤ 12,000], [else a file is named],),
  actual: ([each block counted alone], [joined with a newline], [12,001 characters],),
)
