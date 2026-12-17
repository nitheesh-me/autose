#import "_style.typ": lanes
#lanes(
  title: [With a saved key and `AUTOSE_API_KEY`, the card shows the key start-up does not use],
  claim: [DR-036.c5: a key comes from, in order, `AUTOSE_API_KEY` (for the configured provider, at start-up), the credentials file, …; a `KeyView`'s source is `stored`, `environment` or `config`],
  input: [provider vLLM; `AUTOSE_API_KEY` set (••••abcd); a key saved for vLLM (••••wxyz)],
  expected: ([start-up uses `AUTOSE_API_KEY`'s key (••••abcd)], [the card shows that key: "key ••••abcd · from environment"],),
  actual: ([start-up uses `AUTOSE_API_KEY`'s key (••••abcd)], [`view()` checks the file first], [the card shows "key ••••wxyz", source `stored`; the turn is sent with ••••abcd],),
)
