#import "_style.typ": lanes
#lanes(
  title: [Plan and Design can write through the shell],
  claim: [DR-008: Plan is read-only; Design writes only decision records],
  input: [Plan or Design stage\ `run_command("echo x > plan.py")`\ approved],
  expected: ([no shell tool in stage], [no file written],),
  actual: ([registry has `run_command`], [command runs], [`plan.py` written],),
)
