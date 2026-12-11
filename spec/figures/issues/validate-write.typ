#import "_style.typ": lanes
#lanes(
  title: [Validate has a write tool],
  claim: [DR-008: validation has no write/edit tool in its schema at all],
  input: [`STAGES[VALIDATE].tool_names`],
  expected: ([read-only tools], [+ approved shell],),
  actual: ([read-only + shell], [+ `write_file` (scratch guard)],),
)
