#import "_style.typ": lanes
#lanes(
  title: [An edited file comes back as new],
  claim: [DR-026: a change past a cap keeps its path and loses its content, "rather than lying about it"],
  input: [a run edits `bundle.js` (312 KiB);\ the session is resumed],
  expected: ([content past the 256 KiB cap dropped], [marked unrestorable, with the reason], [still listed as edited],),
  actual: ([content dropped: `before` and `after` set to `None`], [marked unrestorable, with the reason], [`kind` reads no `before`: `created`, shown as "new"],),
)
