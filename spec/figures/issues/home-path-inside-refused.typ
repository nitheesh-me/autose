#import "_style.typ": lanes
#lanes(
  title: [A `~` path into the workspace is refused],
  claim: [DR-084: the shell check refuses only what lands outside the workspace],
  input: [workspace `~/proj`;\ `cat ~/proj/notes.txt`],
  expected: ([lands inside the workspace], [runs],),
  actual: ([word starts with `~`], [refused, never resolved], ["references the home directory"],),
)
