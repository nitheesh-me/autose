#import "_style.typ": lanes
#lanes(
  title: [A completed run no longer suggests a requirement nothing verified],
  claim: [DR-063: in a run that completed, requirements it never verified get "Finish R3: …"],
  input: [craft run completed;\ `R1` left `Implemented`, no check ran],
  expected: (["Finish R1: parse dates"], [offered],),
  actual: ([no `Verified`/`Failed`/`Unverified` status], [`Implemented` counts as finished], [no suggestion],),
)
