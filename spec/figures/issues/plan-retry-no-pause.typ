#import "_style.typ": lanes
#lanes(
  title: [A Plan that never writes its ledger is retried with no pause],
  claim: [DR-030: a stuck model "now loops until someone stops it"; "A person watching is a better judge and is already present."],
  input: [craft request; a model that answers at once and never writes `## REQUIREMENTS STATUS`],
  expected: ([Plan retried with the parser's complaint], [slow enough for a person to follow], [the person sees it and presses Stop],),
  actual: ([Plan retried with the parser's complaint], [stage call + format repair, then at once again], [4,074 requests in 1 s (repro); dashboard "×1,202" after 5 s], [ends only when Stop is pressed],),
)
