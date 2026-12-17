#import "_style.typ": lanes
#lanes(
  title: [Spark asks to approve an edit to a second file, then refuses it],
  claim: [DR-003, amended for \#36 (in PR \#190): "Its `edit_file` refuses an edit to a second file before it runs, with "this needs more than one file; switch to craft""],
  input: [`require_edit_approval: true`; a spark turn edits a.py, then b.py],
  expected: ([a.py: asked, approved, edited], [b.py: refused at once, "this needs more than one file; switch to craft"], [nobody is asked about b.py],),
  actual: ([a.py: asked, approved, edited], [b.py: the gate asks the person, who approves], [only then the tool refuses: "this needs more than one file; switch to craft"],),
)
