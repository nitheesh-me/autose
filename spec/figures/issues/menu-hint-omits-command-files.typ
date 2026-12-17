#import "_style.typ": lanes
#lanes(
  title: [The menu's count for a waiting re-plan leaves out a command's files without saying so],
  claim: [No DR sentence asks for it. The plan card and the inbox both say a command's files are not counted (\#37)],
  input: [Execute wrote `retry.py` and ran `echo hi > made.txt`;\ Validate sent it back; draft 2 waits],
  expected: ([card: "Files a command changed are not listed"], [inbox: "not counting any a command changed"], [the menu row says the same],),
  actual: ([the card and the inbox say it], [menu row: "1 file already changed"], [`made.txt` is on disk too],),
)
