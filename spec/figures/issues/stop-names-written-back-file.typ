#import "_style.typ": lanes
#lanes(
  title: [A stop names a file written back, with no way to review it],
  claim: [DR-045: the stop's message names the files already changed and how to review or revert them],
  input: [Execute writes a.py, then writes back what it held; stopped on the dashboard],
  expected: ([no net change: a.py not named as changed], [or named, with "See the diff"],),
  actual: ([journal drops the change (\#50)], [memory still lists a.py], ["1 file(s) were already changed: a.py."], [no review words: none recorded],),
)
