#import "_style.typ": lanes
#lanes(
  title: [No explain offer for test-only runs],
  claim: [DR-063: "Explain what you changed in \<file\>" whatever the ending],
  input: [run changed only\ `tests/test_parser.py`],
  expected: (["Explain what you changed…"], [offered],),
  actual: ([`main` from non-test files], [none found], [no explain suggestion],),
)
