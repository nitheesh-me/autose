#import "_style.typ": lanes
#lanes(
  title: [A slash-less workspace path with `..` still becomes a nested copy],
  claim: [DR-084: the path with `/` in front lies inside the workspace, so that is the path used],
  input: [workspace `/home/me/proj`;\ path `home/me/x/../proj/a.py`],
  expected: ([`/home/me/proj/a.py`], [the workspace's file],),
  actual: ([root not among the lexical parents], [read as relative], [`proj/home/me/proj/a.py`],),
)
