#import "_style.typ": lanes
#lanes(
  title: [A Stop on one session disables another's],
  claim: [DR-030 §5: two Stop controls, one on the live card and one in the composer, while a turn runs],
  input: [Sessions A and B both run.\ Stop on A, then focus B while A winds down.],
  expected: ([A shows "Stopping…"], [B shows "Stop"], [Stop on B sends B an interrupt], [B stops],),
  actual: ([A shows "Stopping…"], [B shows "Stopping…", disabled (page-wide `stopRequested`)], [`requestStop()` returns early: nothing sent], [B runs on until its own turn ends],),
)
