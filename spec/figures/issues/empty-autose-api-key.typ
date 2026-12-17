#import "_style.typ": lanes
#lanes(
  title: [An empty variable hides the stored key],
  claim: [DR-036: key order is `AUTOSE_API_KEY`, then the credentials file, …],
  input: [`AUTOSE_API_KEY=` (empty)\ key stored for ollama-cloud],
  expected: ([empty supplies no key], [stored key used],),
  actual: ([variable is present], [stored key skipped], ["needs an API key"],),
)
