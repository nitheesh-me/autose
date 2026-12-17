#import "_style.typ": lanes
#lanes(
  title: [Connect sends your server the other provider's key],
  claim: [DR-036: `AUTOSE_API_KEY` is "for the configured provider, at start-up"; DR-058: "a new session never starts on a key that was replaced"],
  input: [`AUTOSE_API_KEY`: `…000`\ (for Ollama Cloud)\ Connect to your server\ with its key `…111`],
  expected: ([probe sends `…111`], [`…111` saved, config names the server], [reload: stored `…111` for it], [chat requests carry `…111`],),
  actual: ([probe sends `…111`], [`…111` saved, config names the server], [reload: variable goes to the server], [chat requests carry `…000`],),
)
