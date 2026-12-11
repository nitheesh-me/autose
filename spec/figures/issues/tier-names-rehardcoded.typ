#import "_style.typ": lanes
#lanes(
  title: [Tier names spelled outside tiers.py],
  claim: [DR-003: one tier list; nothing else re-hardcodes the names],
  input: [`TIERS` in `tiers.py`],
  expected: ([everything derives from `TIERS`], [a new tier works],),
  actual: ([`Tuning.spark/craft/forge`], [classifier hints, `spark.py`], [a new tier gets no bounds],),
)
