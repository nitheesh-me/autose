# DR-087: Execute Tests What It Changed Until It Is Satisfied

- **Status:** Proposed — to be measured with a local model, with and without it, before it is accepted
- **Date:** 2026-12-17
- **Decision owners:** AutoSE maintainers
- **Scope:** the agent loop (`src/logic/common/agent.py`) in a stage that must change files, and two settings in `src/logic/settings.py`. Builds on DR-019 (nudges) and DR-083 (no Validate stage).

## Context

DR-083 removed Validate and told Execute, in its prompt, to run what it changed. On a TypeScript task with `gemma4:e4b`, both AutoSE versions without Validate wrote a file that could not be loaded, ran nothing, and finished; one reported every requirement `Implemented`. Neither had opened any of the files of the same kind beside it. v0.2.5, which has Validate, approved a file that could not be loaded either.

## Decision

- A stage that must change files and changed code does not finish on its own word. When it is about to, it is sent back with the first of these that applies:
  1. nothing was run since its last change to code: run the project's tests, or write its own from the request, statement by statement, and run them;
  2. its last check failed: the command and the end of its output, to fix the code or the test, whichever the request says is wrong;
  3. its last check passed: the person's request again, to look for a statement or an input no test tries. This is asked once per version of the code.
- It finishes when, asked 3, it changes no code: it is satisfied. Any change to code starts again at 1. At most `agent.max_self_check_rounds` times (6) in one call; then it finishes as before.
- When a check fails as it did before although the code was changed in between, its result says so, and asks the model to trace the failing input to the line that decides it before changing anything else. Seen with `gemma4:e4b`: an early return answered the input, and it rewrote the code below that return more than ten times. From the third time on it is asked instead to check the failing test: its own test called an 11-digit number a 10-digit one, and it rewrote correct code for ten minutes.
- Reminder 3 also names the public functions and classes the model added that neither the request nor the original file mentions, and asks for tests that use none of them. Seen with `gemma4:e4b`: it added a method users had to call first, called it in every test, and was satisfied.
- Reminder 3 also lists the texts the request gives in double quotes that are in no file the stage wrote and no command it ran: an exact message it must give, or an example it never tried.
- When a check failed and the model then writes the test and not the code, the write's result says that an expected value must come from the request, not from what the code printed. Seen with `gemma4:e4b`: the request gave "ybty", its code gave "y b t y", and it changed the test.
- With a failure that comes back, the model is given the request's own text and told that it outranks the plan, which is the model's summary. Seen with `gemma4:e4b`: the request excluded punctuation, its plan said to keep it, and it kept the plan against the request's example.
- A reminder answered without a tool call is followed by a different one, and after two such answers in a row the stage may finish. A command the shell itself refused says that the code was not run and asks for the script in a file.
- When the stage finishes with code not run since its last change, or with a failed check, its ledger may not say `Implemented`: AutoSE writes `In Progress` there and says why above the answer.
- A check is a command that does more than read, arrange files or use git. A run that exits 0 but compares nothing, by an assertion in it or in the file it runs, or by being a test runner or a build, is not a check, and its result says so: `gemma4:e4b` ran its solution, which printed one wrong answer, and was satisfied. A change to prose (`.md`, `.txt` and the like) needs none. AutoSE judges the exit code and what common test runners print for a failure, not the model's account: a test script a model writes often exits 0 with failed tests. When the person refuses a check, the stage is not sent back for one again.
- The result of creating a file in a folder with two or more others of its type, none opened in this stage, names a few and asks the model to open one and match it. Once per folder and type; `agent.similar_files_shown` 0 turns it off.

## Consequences

### Positive

- Work is tested against the request by the model that wrote it, within the same context, instead of by a separate stage.

### Negative

- A run costs more rounds, and a command that needs approval asks the person more often.
- A command can pass without exercising the change; only its exit code and output are judged. One that prints a traceback it expects is taken to have failed.
- Tests a model writes encode its own reading of the request. A requirement it misread, or the request leaves out, passes them.
- Where nothing can be run, the model is asked again until the limit.

## Alternatives considered

### Bring Validate back

Not taken: DR-083 measured no gain in correctness for about three times the run time.

### AutoSE finds and runs the tests itself

Not taken here: it would need to know each project's test command, and would run it without the person having approved it.
