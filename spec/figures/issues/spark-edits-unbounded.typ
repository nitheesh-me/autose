#import "_style.typ": lanes
#lanes(
  title: [A spark turn edits three files],
  claim: [DR-003: spark stays no-write or near-no-write],
  input: [`spark` turn\ three `edit_file` calls],
  expected: ([first edit accepted], [further edits refused],),
  actual: ([`edit_file` in registry], [rounds unlimited], [three files changed],),
)
