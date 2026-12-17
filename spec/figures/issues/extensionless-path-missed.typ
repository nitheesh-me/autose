#import "_style.typ": lanes
#lanes(
  title: [An extensionless path is missed],
  claim: [DR-069: every path-like token naming a workspace file is added],
  input: [plan names `scripts/deploy`\ and `calc.py`],
  expected: ([both files found], [both added],),
  actual: ([regex needs `.ext`], [only `calc.py` matched], [`scripts/deploy` not added],),
)
