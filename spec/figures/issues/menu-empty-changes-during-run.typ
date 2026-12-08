#import "_style.typ": lanes
#lanes(
  title: [While a run works, the menu says nothing changed and nothing to undo],
  claim: [DR-060.c6: "what it refuses during a run is shown as unavailable with the reason."],
  input: [a session's first run: Execute wrote `retry.py`,\ then waits on approval for a command],
  expected: ([Undo is refused because a run is going], [its row says so: "after this run"], [Open the diff gives a true reason too],),
  actual: ([both rows count only finished runs (`state.history`)], [no finished run has written], [Open the diff: "nothing changed yet"; Undo: "nothing to undo"; the Changes button: "Nothing changed in this session yet"],),
)
