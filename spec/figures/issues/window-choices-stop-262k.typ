#import "_style.typ": lanes
#lanes(
  title: [The window picker stops at 262,144],
  claim: [DR-035: choices run from AutoSE's minimum to the model's maximum],
  input: [model maximum 524,288],
  expected: ([8,192 … 262,144], [and 524,288],),
  actual: ([fixed `_PRESETS` tuple], [ends at 262,144], [524,288 never offered],),
)
