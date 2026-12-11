#import "_style.typ": lanes
#lanes(
  title: [ctrl-c while the answer streams: "Stopped before there was anything to show"],
  claim: [DR-030: the first ctrl-c asks the session to stop and renders the partial outcome],
  input: [spark tier; ctrl-c after\ "The bug is in parse(): it splits …"],
  expected: ([partial text stays on screen], [the stop is reported as the person's], [panel: "what is above is as far as it got"],),
  actual: ([partial text stays on screen], [round abandoned, so the answer is ""], [panel: "Stopped before there was anything to show." over a note saying it is above],),
)
