#import "_style.typ": lanes
#lanes(
  title: [The Steps tab shows a list argument as "\[object Object\]"],
  claim: [DR-037: "A row expands to show the call's arguments and the result preview."],
  input: [a spark turn calls `edit_file` with `path: a.py`, `edits: [{old_str: "x = 1", new_str: "x = 2"}]`; the step is opened],
  expected: ([`path a.py`], [`edits` shows the old and the new text],),
  actual: ([`path a.py`], [`toolStepMarkup` writes `String(value)`: "edits \[object Object\]"],),
)
