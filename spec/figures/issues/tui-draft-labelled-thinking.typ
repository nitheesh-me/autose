#import "_style.typ": lanes
#lanes(
  title: [A stage's draft after a tool is labelled "thinking"],
  claim: [DR-016.c8: "An Adapter iterating an agent or session stream therefore receives the answer and only the answer, while still being able to render thinking distinctly — dimmed, collapsed, or not at all."],
  input: [terminal, craft: Execute's first round is a bare `write_file` call; its second streams "Wrote retry.py …"],
  expected: ([the stage's text is kept as a draft of the stage], [its row and its `/thinking` heading say "Implementing — draft", as Plan's say "Building the plan — draft"],),
  actual: ([`_on_tool_completed` sets the state to "thinking"], [the next `stage_output_delta` takes that as its label], [the row and the heading say "thinking — draft": the stage's own text, shown as thinking],),
)
