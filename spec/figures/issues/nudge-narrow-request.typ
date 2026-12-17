#import "_style.typ": lanes
#lanes(
  title: [A narrower request turns the no-change nudge off],
  claim: [DR-085: a narrower request ("don't edit anything in harness/") keeps the nudge],
  input: ["Fix the off-by-one in pager.py.\ Don't change the code style."],
  expected: ([a request for a change], [nudge stays on],),
  actual: (["don't change the code" matches], [" style" is not an exception], [nudge off],),
)
