#import "_style.typ": lanes
#lanes(
  title: [A background command changed the file],
  claim: [DR-070: the refusal states only facts the loop has checked: no file has changed since],
  input: [`run_command` in the background\ `edit_file` fails\ command rewrites `t.py`\ same `edit_file`],
  expected: ([file changed: send runs], [edit succeeds],),
  actual: ([no call in between], [refused: "No file has changed since"], [third send ends the stage],),
)
