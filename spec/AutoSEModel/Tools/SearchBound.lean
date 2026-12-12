/-
How long one `search_files` call can match (GHSA-p6jh-83vx-6xxf).

`search_files` compiles the pattern the model wrote. Python's `re` is a backtracking matcher: on
`(a+)+$` and a line of `m` letters `a` followed by anything else, the work doubles with each
letter. The lines are therefore matched in a child process with time limits, and the agent's
process waits for it without holding the GIL.

One step is one character the inner `a+` takes or tests, or one test of `$`. `groupC m` is the
cost of one attempt of the group `(a+)` followed by the rest of the pattern, with `m` letters
left.
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.SearchBound

/-- `(groupC m, tailsC m)`: the cost of the group's attempt with `m` letters left, and
`tailsC m = Σ_{j < m} (groupC j + 1)`, the cost of trying the rest after each split. -/
def costs : Nat → Nat × Nat
  | 0 => (1, 0)
  | m + 1 =>
    let (g, t) := costs m
    let t' := t + g + 1
    (m + 2 + t', t')

def groupC (m : Nat) : Nat := (costs m).1

/-- `search_files` before the fix, on the lines of the files it reads (each line abstracted to its
run of letters `a`): one `regex.search(line)` per line, and nothing else bounds it. The pattern
is `(a+)+$`; a line that has no letters costs one step. A search starting at a later position
of the line costs no less, so only the first position is counted (a lower bound). -/
def searchFilesC (lines : List Nat) : Nat := (lines.map groupC).sum

/-- The text a search reads: each line's letters and the character that ends it. -/
def size (lines : List Nat) : Nat := (lines.map (· + 1)).sum

/-- `search_files` after the fix, for a search that ends by its time limit or by itself: the
lines are matched in a child process (`_match_in_child`), which the agent's process waits on for
at most `limit` steps (`SEARCH_TIMEOUT_SECONDS`; the stall limit can only end it sooner) and then
kills. Besides waiting, the agent's process formats what came back, at most one step per
character of the lines searched. Listing the files (the walk, which also visits files
`file_pattern` leaves out) and compiling the pattern are not counted. The waiting is a blocking
read, which releases the GIL. -/
@[py_mirror "logic.common.tools.filesystem.search_files"
  "logic.common.tools.filesystem._match_in_child"]
def searchFilesNewC (limit : Nat) (lines : List Nat) : Nat :=
  min limit (searchFilesC lines) + size lines

/-- **Proves DR-030.c901** ("these limits bound a wait that a stop cannot cut short: a stop asked
for while a search matches is seen within 60 s"), read as a bound on the matching of one call
of `search_files`: at most its time limit plus one step per character of the lines searched,
whatever the pattern. The bound comes from how `searchFilesNewC` is defined, the time limit taken as given; it
is the tests (`tests/test_search_files_budget.py`) that check the code keeps to that limit. It
says nothing about other places a stop cannot reach. -/
@[dr_claim "DR-030.c901"]
theorem search_bounded (limit : Nat) (lines : List Nat) :
    searchFilesNewC limit lines ≤ 1 * size lines + limit := by
  simp only [searchFilesNewC]
  have := Nat.min_le_left limit (searchFilesC lines)
  omega

/-- The line of forty letters that took a day and a half: now the limit and 41 steps. -/
theorem forty_letters_bounded : searchFilesNewC 60 [40] ≤ 60 + 41 := by
  have := search_bounded 60 [40]
  simpa [size] using this

end AutoSE.Tools.SearchBound
