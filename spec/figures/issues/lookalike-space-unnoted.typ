#import "_style.typ": lanes
#lanes(
  title: [A thin space in a tool's output gets no note],
  claim: [DR-085: a look-alike space in `read_file`/`run_command` output gets a note naming it],
  input: [output holds\ `price:`U+2009`100`],
  expected: ([note: U+2009 thin space], [the model allows for it],),
  actual: ([only 4 spaces listed;\ U+2009 is category Zs, not Cf], [no note],),
)
