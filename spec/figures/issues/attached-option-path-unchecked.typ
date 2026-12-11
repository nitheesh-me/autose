#import "_style.typ": lanes
#lanes(
  title: [A path glued to a short option is never checked],
  claim: [DR-084: the check "still refuses paths outside the workspace, but like before, a subshell or an expanded variable reaches the shell unexamined"],
  input: [Execute (or Plan, Design, Validate) runs\ `file -f/etc/hostname`\ `sort -o/abs/x a.txt`\ `cp -t/abs/dir a.txt`],
  expected: ([words: `file`, `-f/etc/hostname`], [value `/etc/hostname` checked like `-f /etc/hostname`], [refused: outside the workspace], [nothing read or written outside],),
  actual: ([words: `file`, `-f/etc/hostname`], [only `--opt=VALUE` is split; the word starts with `-`], [no path seen: it runs], [hostname printed; files written outside],),
)
