#import "_style.typ": lanes
#lanes(
  title: [The first part of a file written in parts is parse-checked],
  claim: [DR-085: appends are not checked; a file written in parts is incomplete until the last one],
  input: [`write_file("agent.py", "def answer(\n", append=true)`\ agent.py does not exist yet],
  expected: ([append: no check], [no warning],),
  actual: ([file missing: whole-file branch], [Warning: agent.py no longer parses],),
)
