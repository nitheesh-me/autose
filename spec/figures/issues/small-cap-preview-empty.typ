#import "_style.typ": lanes
#lanes(
  title: [The preview holds only the notice],
  claim: [DR-011: the preview shows the beginning and the end],
  input: [`max_chars: 100`\ 300-char output],
  expected: ([head + notice + tail], [within the cap],),
  actual: ([notice ≈ 110 chars], [head/tail budget 0], [notice only, 111 chars],),
)
