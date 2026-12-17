#import "_style.typ": lanes
#lanes(
  title: [One malformed session breaks the list],
  claim: [DR-026: a corrupt session costs that session and nothing else],
  input: [`{"version":1,"turns":[1]}`\ plus good sessions],
  expected: ([that file skipped], [others listed],),
  actual: ([`from_dict` raises AttributeError], [not caught in `_read`], [`list()` fails],),
)
