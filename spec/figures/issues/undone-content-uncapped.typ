#import "_style.typ": lanes
#lanes(
  title: [Undone changes keep their content],
  claim: [DR-026: 256 KiB per file, 8 MiB per session],
  input: [undo a 300 KiB change\ session saved],
  expected: ([content over cap dropped], [path and place kept],),
  actual: ([`bounded` trims `changes`], [`undone` written as is], [300 KiB saved],),
)
