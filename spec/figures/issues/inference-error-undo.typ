#import "_style.typ": lanes
#lanes(
  title: [A provider error loses the run's undo],
  claim: [DR-024: what a turn writes can be undone],
  input: [Execute writes 3 files\ connection lost in Validate],
  expected: ([run ends with a typed failure], [turn recorded; /undo works],),
  actual: ([InferenceError not caught], [no Turn, journal dropped], [/undo cannot see the writes],),
)
