#import "_style.typ": lanes
#lanes(
  title: [A key with a Unicode space is stored],
  claim: [DR-036: a key contains no whitespace or control character],
  input: [key `abc\xa0def`],
  expected: ([whitespace found], [key refused],),
  actual: ([check is ASCII only], [U+00A0 passes], [key stored],),
)
