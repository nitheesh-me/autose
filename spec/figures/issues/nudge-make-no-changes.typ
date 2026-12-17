#import "_style.typ": lanes
#lanes(
  title: ["Do not make any changes" still gets the nudge to change files],
  claim: [DR-085: a request that says not to change files is not pushed to change them],
  input: ["Explain how the parser works.\ Do not make any changes."],
  expected: ([no-change request], [nudge off],),
  actual: (["make" is not a listed verb;\ "no changes" needs the word "no"], [nudge on],),
)
