#import "_style.typ": lanes
#lanes(
  title: [A second pass that checked nothing drops the defect the first one named],
  claim: [DR-068 (\#7): a `VERDICT: FAIL` reason may be a defect; `_recheck`: "a confirmed defect reaches Execute through that pass's own verdict"],
  input: [pass 1: R2 Unverified, `FAIL execute — returns None on empty input`; pass 2: R2 Unverified, `FAIL execute — ran out of time`],
  expected: ([pass 2 told the defect], [pass 2 checks nothing], [Execute told R2 and the unconfirmed defect],),
  actual: ([pass 2 told the defect], [pass 2 checks nothing], [Execute told R2 and "ran out of time" only],),
)
