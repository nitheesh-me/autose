#import "_style.typ": lanes
#lanes(
  title: [The floor among the window choices is noted "more room for long runs"],
  claim: [DR-035: `window_choices()` offers windows "each with a note about what it means here: the minimum, tight, room for every stage, or more room …"],
  input: [floor 65,536 in config; model maximum 131,072, served at 32,768, all on the GPU],
  expected: ([the verdict: 32,768 is below the 65,536 AutoSE needs; suggests 65,536], [65,536 is offered, marked suggested], [its note says it is AutoSE's minimum],),
  actual: ([the verdict: 32,768 is below the 65,536 AutoSE needs; suggests 65,536], [65,536 is offered, marked suggested], [notes are picked against the comfortable 32,768, not the floor: "more room for long runs; may push part of the model onto the CPU", the same as 131,072],),
)
