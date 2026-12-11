#import "_style.typ": lanes
#lanes(
  title: [The suggested window is not among the choices],
  claim: [DR-035: the context panel shows the window choices, "marks the one in use and the suggested one"],
  input: [model maximum 20,000 (below 32k, not a power of two), served at 8,192; default floor 8,192],
  expected: ([the verdict suggests 20,000], [20,000 is offered, marked suggested], [one click serves it],),
  actual: ([the verdict suggests 20,000], [the choices are the powers of two up to 20,000: 8,192 and 16,384], [no row is marked suggested; 20,000 cannot be picked in the panel],),
)
