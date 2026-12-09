#import "_style.typ": lanes
#lanes(
  title: [A tool line or the ctrl-c note lands on the streamed text's row],
  claim: [CODE.tui-line-above, `ActivityIndicator._print_above`: "Emit a permanent line without disturbing the live status."],
  input: [terminal, spark: a round streams "Let me look at VERSION first." (no newline), then calls `read_file`; later ctrl-c mid-sentence],
  expected: ([the text stays on its row], [`⚒ read_file  39 chars` starts a row of its own], [the stop note starts a row of its own],),
  actual: ([the text leaves its row open (`end=""`)], [`Let me look at VERSION first.  ⚒ read_file  39 chars`], [`… so the next one is^C  stopping after the current step …`],),
)
