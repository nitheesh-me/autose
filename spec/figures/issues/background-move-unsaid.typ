#import "_style.typ": lanes
#lanes(
  title: [A misremembered `cwd` in the background runs at the root silently],
  claim: [DR-085: such a command runs at the workspace root, and the result says so],
  input: [`run_command("sleep 3", cwd="/…/other/ws", background=true)`],
  expected: (["Ran in the workspace root: … leave cwd out."],),
  actual: ([runs at the root], [`moved` note only on the foreground path], [result does not say so],),
)
