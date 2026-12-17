#import "_style.typ": lanes
#lanes(
  title: [The dashboard calls a repetition stop a parse failure],
  claim: [DR-039.c5: "The dashboard shows each retry as an activity line, so a run that recovered still says it had to." DR-084.c2: "A streamed reply that keeps repeating itself is stopped."],
  input: [dashboard, spark: the reply repeats one line (plain text, no tool call);\ DR-084 stops it, DR-039 asks again],
  expected: ([the event's message: "the reply was stopped because it kept repeating itself …"], [the Steps line says why it was asked again: it kept repeating itself],),
  actual: ([the event's message: "the reply was stopped because it kept repeating itself …"], [the line says "The model wrote a tool call the runtime could not parse", for every cause], [no tool call was written and nothing failed to parse],),
)
