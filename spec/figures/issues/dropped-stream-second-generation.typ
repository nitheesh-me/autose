#import "_style.typ": lanes
#lanes(
  title: [Shown text and acted-on text differ],
  claim: [DR-014: the text the user sees is the text of the turn acted on],
  input: [stream sends "Hel"\ connection resets],
  expected: ([no second request], [shown text = acted-on text],),
  actual: (["Hel" is shown], [request is sent again], [acts on "Goodbye"],),
)
