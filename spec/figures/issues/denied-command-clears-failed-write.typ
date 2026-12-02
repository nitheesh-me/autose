#import "_style.typ": lanes
#lanes(
  title: [A denied command clears the record],
  claim: [DR-070: the record is cleared when a shell command runs],
  input: [failing `edit_file`\ `run_command` denied\ same `edit_file`],
  expected: ([command did not run], [repeat refused],),
  actual: ([denied call clears record], [same edit runs again], [two failed sends],),
)
