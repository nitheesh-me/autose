#import "_style.typ": lanes
#lanes(
  title: [Undo can destroy a person's mid-turn edit],
  claim: [DR-024: a file touched by someone else is skipped, never overwritten],
  input: [agent X→Y\ person Y→U\ agent U→Z],
  expected: ([U ≠ Y noticed], [undo skips or restores U],),
  actual: ([coalesced to X→Z], [file is Z: matches], [restores X; U lost],),
)
