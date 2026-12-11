#import "_style.typ": lanes
#lanes(
  title: [A key from `AUTOSE_API_KEY` is labelled "from config"],
  claim: [DR-036: the source (`stored`, `environment`, `config`); a key comes from `AUTOSE_API_KEY`, the credentials file, the provider's variable, or a legacy `inference.api_key`],
  input: [`AUTOSE_API_KEY=sk-test-000-env-abcd`, no `config.yaml`],
  expected: ([source: environment], [chip: "from environment"],),
  actual: ([passed as a configured key], [`view(configured=…)`: source `config`], [chip: "key ••••abcd · from config"],),
)
