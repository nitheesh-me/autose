#import "_style.typ": lanes
#lanes(
  title: [Unknown versions are parsed],
  claim: [DR-026: an unknown version is refused with an explanation],
  input: [`"version": "2.0"`\ or 0, -3, `null`, missing],
  expected: ([version not understood], [refused, with a reason],),
  actual: ([`_int` maps it to 0], [only `> 1` is refused], [record parsed],),
)
