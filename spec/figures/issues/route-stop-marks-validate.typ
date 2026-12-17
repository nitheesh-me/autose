#import "_style.typ": lanes
#lanes(
  title: [A run stopped at the re-plan review is marked as stopped at Validate],
  claim: [No DR sentence covers the route. The run's own stop message says "during the plan stage"],
  input: [Plan → Execute → Validate sends it back → Plan draft 2;\ Stop on the plan card],
  expected: ([the stored route ends with Plan], [the route marks Plan "stopped here"],),
  actual: ([`routeFromRecord` keeps each stage once, in first-seen order: Plan, Execute, Validate], [it marks the last of those], [Validate says "stopped here"; Plan says "done · 2 passes"],),
)
