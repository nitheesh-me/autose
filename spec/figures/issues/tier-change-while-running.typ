#import "_style.typ": lanes
#lanes(
  title: [The tier changes while the session works],
  claim: [DR-031: a working session's tier, model or history cannot change],
  input: [turn running\ `POST /api/tier` craft],
  expected: ([`_require_idle` check], [409 refused],),
  actual: ([no idle check], [`Session._tier` set], [tier changed mid-turn],),
)
