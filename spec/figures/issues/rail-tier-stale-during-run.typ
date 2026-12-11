#import "_style.typ": lanes
#lanes(
  title: [The rail shows the old tier while a chosen-tier turn runs],
  claim: [DR-031: the rail is live while a turn runs],
  input: [session at spark\ a turn sent as craft],
  expected: (["busy" frame: `current.tier` craft], [rail row: craft],),
  actual: (["busy" sets running and current only], [rail entry keeps `tier` spark], [row and badge: spark until the turn ends],),
)
