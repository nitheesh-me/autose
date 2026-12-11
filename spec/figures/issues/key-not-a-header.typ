#import "_style.typ": lanes
#lanes(
  title: [A key that cannot be a header is stored, then every request with it fails],
  claim: [`validate_api_key`: "Return key stripped, or refuse a value that cannot be a header."],
  input: [key `sk-test-000` with a zero-width space (U+200B), or a Cyrillic letter],
  expected: ([not Latin-1: cannot be sent in a header], [refused when saved, with a message],),
  actual: ([not whitespace, not a control (`Cc`)], [key saved], [request: `putheader` encodes Latin-1], [run ends: `UnicodeEncodeError`],),
)
