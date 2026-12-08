#import "_style.typ": lanes
#lanes(
  title: [A stop on the dashboard says to use terminal commands],
  claim: [DR-045.c15: "That message names the files already changed and how to review or revert them."],
  input: [dashboard, craft: Execute wrote `retry.py`;\ the person presses Stop],
  expected: ([the message names `retry.py`], [it says how to review or revert it here: the Changes button, Undo],),
  actual: ([`_cancellation_message` names `retry.py`], [it says "Review them with `/diff`, or revert them with `/undo`."], [the dashboard has no such commands: `/diff` typed in the box starts a new run],),
)
