#import "_style.typ": lanes
#lanes(
  title: [A rate limit is read as an overflow],
  claim: [DR-079: a rate limit is never read as a context overflow],
  input: [HTTP 413\ "tokens per minute (TPM)"\ `rate_limit_exceeded`],
  expected: ([rate limit recognised], [rate-limit error],),
  actual: ([413 is a context code], ["token" is a context hint], [`ProviderContextLengthError`],),
)
