#import "_style.typ": lanes
#lanes(
  title: [On a 7-column terminal the reason row does not fit its line],
  claim: [DR-039: the runtime's own error, cut at a word to fit the line],
  input: [console width 7; error "unexpected token in the reply", no reason],
  expected: ([row cut to fit 7 cells],),
  actual: ([width = max(8, …) = 8], [cut to 4 cells: "une…"], [row "    une…" is 8 cells], [wraps onto a second line],),
)
