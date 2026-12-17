#import "_style.typ": lanes
#lanes(
  title: [A refused command clears the record],
  claim: [DR-070: the record is cleared whenever a shell command runs],
  input: [failing `edit_file`\ `run_command` with `cwd: nope`\ same `edit_file`],
  expected: ([refused before running], [repeat refused],),
  actual: ([refused call clears record], [same edit runs again],),
)
