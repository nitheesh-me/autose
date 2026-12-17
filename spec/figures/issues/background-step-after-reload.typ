#import "_style.typ": lanes
#lanes(
  title: [After a reload, a background command's step loses its mark],
  claim: [DR-062: "A step that went to the background says so and links to its terminal." DR-055: a stored trace is drawn like a watched run],
  input: [`run_command` with `background=true` ends; the page is reloaded],
  expected: ([watched: "Started in the background: sleep 1", link], [stored trace keeps the process id], [reloaded: "Started in the background: sleep 1", link],),
  actual: ([watched: `process_started` marks the step], [`TraceRecorder` ignores `process_started`; the step has no `background`], [reloaded: "Running sleep 1", no link],),
)
