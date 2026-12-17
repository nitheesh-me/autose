#import "_style.typ": lanes
#lanes(
  title: [The failure panel shows the model's advice],
  claim: [`failure_message`: AutoSE's own errors are written for the user],
  input: [four replies in a row\ each stopped for repeating itself],
  expected: ([fourth re-raises], [panel says why, for the person],),
  actual: ([fourth re-raises], [panel shows the retry nudge], ["Keep commands short: generate many cases with a loop ..."],),
)
