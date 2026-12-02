#import "_style.typ": lanes
#lanes(
  title: [The environment key is forgotten],
  claim: [DR-058: after removal, fall back to a key from elsewhere],
  input: [`AUTOSE_API_KEY=K`\ K also saved, then deleted],
  expected: ([saved K deleted], [fall back to env K],),
  actual: ([K equals stored key], [`_elsewhere` left empty], [key is now empty],),
)
