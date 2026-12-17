#import "_style.typ": lanes
#lanes(
  title: [After a reload every station reads "next"],
  claim: [DR-033: a reload mid-run shows the stages],
  input: [craft, tier chosen\ Plan, then Execute\ with 400 more events],
  expected: ([timeline keeps the running stage's `stage_started`], [Plan done, Execute working],),
  actual: ([full timeline drops the oldest entries], [both `stage_started` gone], [Plan "next", Execute "next"],),
)
