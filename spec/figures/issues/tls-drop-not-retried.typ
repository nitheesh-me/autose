#import "_style.typ": lanes
#lanes(
  title: [A TLS drop mid-response is fatal],
  claim: [DR-078: a raw `SSLEOFError` is a connection failure; streams fall back],
  input: [peer drops TLS while body is read],
  expected: ([matched as `SSLEOFError`], [retried, or stream falls back],),
  actual: ([`reason` = OpenSSL string], [not matched by type or text], [no retry, no fallback],),
)
