#import "_style.typ": lanes
#lanes(
  title: [`edits` text with words after the array is not located],
  claim: [DR-085: JSON text in `edits` that does not parse says where it breaks],
  input: [`edits = '[{…}] then'`],
  expected: (["… at character 44, right after …"],),
  actual: ([`raw_decode` succeeds on `[{…}]`], [tail ` then` rejected], [error with no position],),
)
