#import "_style.typ": lanes
#lanes(
  title: [A ctrl-c while the stop flag's lock is held hangs the run],
  claim: [DR-030: "the first `ctrl-c` asks the session to stop and renders the partial outcome; a second aborts as before."],
  input: [ctrl-c lands while the main thread is inside\ `CancelToken.clear()` or `.reason`],
  expected: ([the stop is recorded], [the partial outcome is rendered],),
  actual: ([the handler's `request()` waits for the lock\ its own thread holds], [the run hangs until a second ctrl-c\ aborts it: no partial outcome],),
)
