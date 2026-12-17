#import "_style.typ": lanes
#lanes(
  title: [The re-check is told not to repeat "Run a check", and that the work changed],
  claim: [`staged.py`: what is recorded as an attempt must not read, under "Do not repeat these approaches", as an instruction; the re-check runs on the same work],
  input: [pass 1 checked nothing (R2 Unverified) and wrote a check script],
  expected: ([re-check: "Run a check for each of them first"], [no "do not repeat" over that], [earlier checks: work unchanged],),
  actual: ([re-check: "Run a check for each of them first"], ["Do not repeat these approaches: … Run a check for each of them first."], ["The work has changed since they ran"],),
)
