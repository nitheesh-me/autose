#import "_style.typ": lanes
#lanes(
  title: [The first unreadable copy is lost],
  claim: [DR-047: an unreadable file is kept, not overwritten],
  input: [bad file A, save\ bad file B, save],
  expected: ([A kept], [B kept beside it],),
  actual: ([A moved to `.unreadable`], [B moved to same name], [A overwritten],),
)
