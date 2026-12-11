#import "_style.typ": lanes
#lanes(
  title: [The terminal app spins at full CPU after its window is closed],
  claim: [DR-062: "While they run, SIGTERM and SIGHUP become an ordinary exit so those paths run even on a `kill` or a closed terminal window"],
  input: [`autose` idle at its prompt;\ the terminal window is closed (SIGHUP)],
  expected: ([`SystemExit(129)`], [the `finally` stops what the run started; the app exits],),
  actual: ([readline loops on the hung-up terminal;\ the Python handler never runs], [one core at 100% for ever; SIGTERM ignored;\ only `kill -9` ends it],),
)
