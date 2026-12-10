#import "_style.typ": lanes
#lanes(
  title: [A denied write counts as a change],
  claim: [`requires_changes`: finishing without one successful write_file/edit_file],
  input: [edits gated\ Execute's only `write_file` denied\ then "done"],
  expected: ([no file changed], [told to make the changes],),
  actual: ([denial counted in `changes_made`], [no reminder: stage ends "done"],),
)
