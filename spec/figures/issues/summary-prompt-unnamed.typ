#import "_style.typ": lanes
#lanes(
  title: [The summary prompt has no name],
  claim: [DR-021: every prompt has a name and can be replaced],
  input: [`prompts:` entry for the summary],
  expected: ([name is known], [override is used],),
  actual: ([`_SUMMARY_PROMPT` unnamed], [no `resolve_prompt` call], [override ignored],),
)
