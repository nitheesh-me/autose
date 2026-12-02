#import "_style.typ": lanes
#lanes(
  title: [A blank turn is reported as an answer],
  claim: [DR-016: a turn with no answer text ends `empty_answer`],
  input: [round 1: text + `read_file`\ round 2: content `\n` only],
  expected: ([no answer text], [stop reason `empty_answer`],),
  actual: ([draft hides the empty check], [`\n or draft` keeps `\n`], [`answered`, complete, blank],),
)
