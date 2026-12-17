#import "_style.typ": lanes
#lanes(
  title: [A change undo cannot restore blocks every earlier run],
  claim: [DR-061: "undo run 2's change to it first", since undoing that change first is what makes this one possible],
  input: [run 1 edits `todo.txt` and `notes.txt`;\ run 2 grows `notes.txt` past 2 MiB],
  expected: ([undo run 2's change to `notes.txt`], [then run 1's `notes.txt` can be undone], [`/undo` goes on to run 1],),
  actual: ([run 2's change is unrestorable: "larger than the 2048 KiB"], [it never leaves run 2's record], [run 1's `notes.txt`: "undo run 2's change to it first"], [every `/undo` picks run 2 again and restores nothing],),
)
