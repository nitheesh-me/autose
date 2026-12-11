# Non-functional requirements in the Lean model

The Lean model in `spec/` says what AutoSE's Python returns. It has nothing to say about how long
that takes or how much it uses. Time enters only as an oracle input (a clock value, a "timed out"
flag), and nothing in the model is measured. This note looks at whether the model can also cover
AutoSE's non-functional requirements (NFRs), which ones, and how. It comes with one small
prototype: a step bound for `path_tokens`, the scan that finds file names in a plan.

The prototype was prompted by #118. That PR changed the pattern `named_files` runs over a plan,
which a model writes. One version of the new pattern took time cubic in the length of a run of
path characters, a later one quadratic. Review caught both. The Lean proofs did not, because
nothing in the model counted steps. The version of #118 that was merged scans each run of path
characters once. The question here is whether a model could have caught it, and at what cost.

Contents:

1. Background reading
2. AutoSE's NFRs, by ISO 25010 characteristic
3. The approach chosen, and why
4. The prototype
5. What Lean can and cannot say about NFRs here
6. Roadmap
7. Decisions (Discussion #143)

## 1. Background reading

Every source below was opened and read, at least the abstract or landing page, and in most
cases the paper itself. A few classics could not be opened (paywalls, 403 errors): Mylopoulos,
Chung and Nixon (TSE 1992), Chung et al.'s book on the NFR framework (2000), Dardenne, van
Lamsweerde and Fickas (1993), and Hoffmann et al.'s multivariate amortised analysis (POPL 2011).
They are mentioned only where a source we did read refers to them.

**Taxonomies and how an NFR becomes checkable.**

- [1] ISO/IEC 25010, product quality model, summary at iso25000.com. <https://iso25000.com/index.php/en/iso-25000-standards/iso-25010>.
  Performance efficiency has three subcharacteristics: time behaviour, resource utilisation and
  capacity. The standard names qualities. It does not say how to check them.
- [2] Martin Glinz. "On Non-Functional Requirements". RE 2007, pp. 21–26. DOI 10.1109/RE.2007.45. <https://files.ifi.uzh.ch/rerg/amadeus/publications/papers/RE07_Glinz.pdf>.
  The most useful idea for us is his point that *representation determines verification*. A
  requirement written operationally can be tested or formally verified. One written
  quantitatively is checked by measurement. One written qualitatively cannot be checked
  directly. "The scan is fast" is qualitative. "The scan takes at most `c·n + d` steps" is
  operational and can be proved. "50,000 characters take under 0.5 s on this machine" is
  quantitative and can be measured.
- [3] Axel van Lamsweerde. "Goal-Oriented Requirements Engineering: A Guided Tour". RE 2001, pp. 249–263. DOI 10.1109/ISRE.2001.948567. <https://webperso.info.ucl.ac.be/~avl/files/RE01.pdf>.
  This is KAOS. It separates soft goals (satisficed, compared) from goals whose satisfaction is
  clear-cut, and splits performance goals into time and space. Formal goals use a real-time
  temporal logic, and only the critical ones are formalised. The softgoal idea comes from
  Mylopoulos, Chung and Nixon's NFR framework, which this paper cites.

**Cost semantics in proof assistants.**

- [4] Nils Anders Danielsson. "Lightweight Semiformal Time Complexity Analysis for Purely Functional Data Structures". POPL 2008. DOI 10.1145/1328438.1328457. <https://www.cse.chalmers.se/~nad/publications/danielsson-popl2008.html>.
  An annotated "tick" monad in Agda: costs add up through bind. The ticks are placed by hand and
  trusted, hence "semiformal".
- [5] Arthur Charguéraud, François Pottier. "Machine-Checked Verification of the Correctness and Amortized Complexity of an Efficient Union-Find Implementation". ITP 2015. <https://www.chargueraud.org/research/2015/credits/credits_itp15.pdf>.
  Time credits as a separation-logic resource in Coq (CFML). Each step uses up a credit. This is
  what you need for amortised bounds and for code that uses the heap.
- [6] Armaël Guéneau, Arthur Charguéraud, François Pottier. "A Fistful of Dollars: Formalizing Asymptotic Complexity Claims via Deductive Program Verification". ESOP 2018. DOI 10.1007/978-3-319-89884-1_19. <https://armael.deuxfleurs.page/publis/gueneau-chargueraud-pottier-coq-bigO.pdf>.
  Big-O in Coq on top of time credits. Their motivating example is a binary search that is
  correct and terminates, yet is linear because of a typo, a bug that functional proofs and light
  testing both miss. They also show that big-O needs care in more than one variable.
- [7] Maximilian P. L. Haslbeck, Tobias Nipkow. "Hoare Logics for Time Bounds". TACAS 2018. <https://www.proof.cit.tum.de/~nipkow/pubs/tacas18.html>.
  Three time-bound Hoare logics in Isabelle/HOL, proved sound and complete. For a simple step
  model, a plain "steps ≤ bound" logic is enough. Credits only matter with amortisation or a heap.
- [8] Isabelle HOL-Library, `Time_Commands` manual. <https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/library/HOL/HOL-Library/Time_Manual.html>.
  `time_fun f` derives a step-counting function from `f`'s equations, so nobody places ticks by
  hand. The manual says the time framework itself is not verified.
- [9] Martin Handley, Niki Vazou, Graham Hutton. "Liquidate Your Assets: Reasoning About Resource Usage in Liquid Haskell". POPL 2020. DOI 10.1145/3371092. <https://popl20.sigplan.org/details/POPL-2020-Research-Papers/67/Liquidate-Your-Assets-Reasoning-About-Resource-Usage-in-Liquid-Haskell>.
  A tick library that sits beside existing correctness proofs and reuses their machinery. This is
  the closest in spirit to what we want.
- [10] Jan Hoffmann, Ankush Das, Shu-Chun Weng. "Towards Automatic Resource Bound Analysis for OCaml". POPL 2017. <https://arxiv.org/abs/1611.00692>.
  RAML/AARA: polynomial bounds inferred automatically by linear programming. It works only on the
  language it analyses, so it cannot be used on Python or on our Lean mirrors.
- [11] Clark Barrett et al. "CSLib: The Lean Computer Science Library". arXiv 2602.04846, 2026. <https://arxiv.org/abs/2602.04846>. Also the source file <https://raw.githubusercontent.com/leanprover/cslib/main/Cslib/Algorithms/Lean/TimeM.lean>.
  `TimeM` is the same writer-monad idea in Lean 4. It depends on Mathlib, and its docstring says
  the time field "is NOT verified against actual cost".
- [12] cslib-frontier issue #6301, "Retire TimeM: restate every annotated cost bound in a machine model" (opened and closed November 2026). <https://github.com/cslib-community/cslib-frontier/issues/6301>.
  Not a paper. It is an audit of hand-placed ticks in practice, and it found charges for work never
  done, counts far from the real ones, and bounds that held vacuously. Its proposal is to state
  costs in a model whose semantics does the charging. We follow that here (section 3).

**Regular-expression backtracking.**

- [13] Nicolaas Weideman, Brink van der Merwe, Martin Berglund, Bruce Watson. "Analyzing Matching Time Behavior of Backtracking Regular Expression Matchers by Using Ambiguity of NFA". CIAA 2016, LNCS 9705. <https://cflmark.nms.kcl.ac.uk/hg/lexing/raw-file/tip/Literature/catastrophic-backtracking.pdf>.
  This covers polynomial backtracking, not only exponential. Infinite but not exponential
  ambiguity in the pattern's NFA gives polynomial matching time, of degree one more than the
  length of the longest chain of loop pairs. `S*U*` with a string both can read is quadratic.
  Two such pairs in a row are cubic. Bad inputs have the shape prefix · pumped string · failing
  suffix. #118's cubic and quadratic versions fit this description.
- [14] Valentin Wüstholz, Oswaldo Olivo, Marijn J. H. Heule, Isil Dillig. "Static Detection of DoS Vulnerabilities in Programs that use Regular Expressions". TACAS 2017. <https://arxiv.org/abs/1701.04045>.
  Rexploiter finds super-linear and exponential regexes, and with taint analysis reports only
  those reachable from untrusted input with no length check.
- [15] James C. Davis, Christy A. Coghlan, Francisco Servant, Dongyoon Lee. "The Impact of Regular Expression Denial of Service (ReDoS) in Practice". ESEC/FSE 2018. DOI 10.1145/3236024.3236027. <https://par.nsf.gov/servlets/purl/10105720>.
  Of the super-linear regexes they found in pypi modules, about three quarters are quadratic and
  only 6% exponential. So the requirement worth stating is "linear in the input". They confirm
  candidates by timing the real engine on inputs of growing size, which is what our timing test
  does.
- [16] James C. Davis, Francisco Servant, Dongyoon Lee. "Using Selective Memoization to Defeat Regular Expression Denial of Service (ReDoS)". IEEE S&P 2021. <https://www3.cs.stonybrook.edu/~dongyoon/papers/SP-21-Memoization.pdf>.
  Memoising (state, position) in a backtracking engine makes it linear. This is the engine-level
  version of "read each run once".
- [17] Russ Cox. "Regular Expression Matching Can Be Simple And Fast". 2007. <https://swtch.com/~rsc/regexp/regexp1.html>. Also RE2, <https://github.com/google/re2>.
  Thompson's construction matches in time linear in the text. Backtracking engines, Python's
  among them, can be exponential. RE2 gets linear time by dropping backreferences and lookaround.
- [18] Aurèle Barrière, Clément Pit-Claudel. "Linear Matching of JavaScript Regular Expressions". PLDI 2024. <https://arxiv.org/abs/2311.17620>.
  Linear-time matching for a large subset of JavaScript regexes, including lookarounds. The
  algorithms are on paper, not a mechanised cost proof.
- [19] Yulu Pan, lean-regex, and the ITP 2025 talk "Verifying a real-world regex implementation". <https://pandaman64.github.io/lean-regex/Regex.html>, <https://icetcs.github.io/frocos-itp-tableaux25/slides/itp/lean2-pan.pdf>.
  A Lean 4 regex engine proved correct (it uses Batteries). The slides say its linear-time bound
  "is not formally verified". Zhuchko, Veanes and Ebner (CPP 2024,
  <https://www.microsoft.com/en-us/research/?p=1115526>) likewise prove a derivative-based
  matcher correct, with no cost bound. We found no mechanised regex cost bound in Lean.
- [20] Python 3.11, What's New: atomic groups `(?>…)` and possessive quantifiers. <https://docs.python.org/3/whatsnew/3.11.html>.
  These are another way to stop the engine giving characters back.

**Time and quantitative properties.**

- [21] Rajeev Alur, David L. Dill. "A theory of timed automata". TCS 126 (1994) 183–235. <https://www.cis.upenn.edu/~alur/TCS94.pdf>.
- [22] Gerd Behrmann, Alexandre David, Kim G. Larsen. "A Tutorial on Uppaal". SFM-RT 2004, LNCS 3185. <https://www.fi.muni.cz/~xpelanek/IA158/uppaal-tutorial.pdf>.
- [23] Marta Kwiatkowska, Gethin Norman, David Parker. "PRISM 4.0: Verification of Probabilistic Real-time Systems". CAV 2011. <https://www.prismmodelchecker.org/bibitem.php?key=KNP11>.
- [24] Leslie Lamport. "Real Time is Really Simple". MSR-TR-2005-30. <https://www.microsoft.com/en-us/research/publication/real-time-is-really-simple/>.
  Timed automata, UPPAAL and PRISM [21–23] are the standard tools for deadlines and probabilities.
  Lamport shows you rarely need them: make time an ordinary variable `now` that a tick action
  advances, and write deadlines as ordinary invariants. The model already does this with its
  clock oracles, and it is the right fit for AutoSE's timeouts.

**Proofs alongside measurements.**

- [25] Simon F. Goldsmith, Alex Aiken, Daniel S. Wilkerson. "Measuring Empirical Computational Complexity". ESEC/FSE 2007. DOI 10.1145/1287624.1287681. <https://web.stanford.edu/class/archive/cs/cs295/cs295.1086/papers/trend-prof.pdf>.
  trend-prof fits execution counts over inputs of growing size to `a + b·x` or `a·x^b`.
- [26] Caroline Lemieux, Rohan Padhye, Koushik Sen, Dawn Song. "PerfFuzz: Automatically Generating Pathological Inputs". ISSTA 2018. <https://conf.researchr.org/event/issta-2018/issta-2018-technical-papers-perffuzz-automatically-generating-pathological-inputs>.
  Also SlowFuzz (Petsios et al., CCS 2017, <https://arxiv.org/abs/1708.08437>) and Singularity
  (Wei et al., FSE 2018, <https://www.cs.utexas.edu/~isil/fse18.pdf>). These fuzzers look for slow
  inputs. Singularity searches for input *patterns* (prefix · pump^k · suffix) rather than single
  inputs, which is the right shape for a Hypothesis strategy.
- [27] Hypothesis, `deadline` setting. <https://hypothesis.readthedocs.io/en/latest/reference/api.html>.
  A soft per-example time limit, off on CI. It is no substitute for a growth check.

What this adds up to for AutoSE:

1. Write each NFR twice, following Glinz [2]: once as a step bound proved over a model (the
   operational form), and once as a timing budget checked on the real code (the quantitative
   form). Neither one is enough alone. The proof covers every input but only for the model. The
   timing covers the real engine but only for the inputs we tried.
2. The cost model has to do the charging itself [12]. Hand-placed ticks go wrong without anyone
   noticing. Here the ticks live in one small interpreter (one per character tested), and the
   patterns are data given to it.
3. A tick monad with explicit constants [4, 9] fits our setting (no Mathlib, `omega` for the
   arithmetic). Big-O [6] and credits [5, 7] solve problems we do not have: amortisation, the
   heap, asymptotics in several variables.
4. For regexes, the shape of the bug is known [13, 15]: polynomial ambiguity, mostly quadratic,
   with pumped inputs as witnesses. Those witnesses serve both as the proof's counterexample and
   as the timing test's inputs.
5. Deadlines and timeouts stay as clock oracles, Lamport-style [24]. Timed automata and PRISM
   [21–23] are out of scope unless AutoSE grows probabilistic or real-time promises.

## 2. AutoSE's NFRs, by ISO 25010 characteristic

From the Decision Records, the claim register and constants in `src/`. "S" means a DR states it;
"I" means it is only implied, by a constant or a default. The last column says how the sentence
can be checked:

- (a) in Lean, as a pure property: a bound over abstract quantities, or a cost bound over a
  step-counting model;
- (b) as a runtime test with a stated budget;
- (c) out of scope, with the reason.

Claim statuses are as of this branch. Security is named as a category only.

**Time behaviour.** Every time claim that is modelled is stated over clock values that are
inputs. None bounds the total time a run takes.

| Source | Sentence | Claim | S/I | Check |
|---|---|---|---|---|
| DR-009 | "An overall wall-clock time budget for the request" (DR markup removed) | DR-009.c3, refuted (#4) | S | (a) bound the overshoot past the budget, not only that a budget exists |
| CODE | "an iteration cap alone cannot stop a single stage from running for an hour on slow hardware." | CODE.time-budget-in-stage, refuted (#4) | S | (a) |
| DR-078 | "The backoff itself (`_TRANSIENT_RETRY_DELAYS`, about 15 minutes in all)" | DR-078.c1, proved | S | (a). The delays add up to 915 s. Each attempt can also wait up to the request timeout, which this sentence does not count. |
| CODE | `DEFAULT_REQUEST_TIMEOUT = 900.0` | none | I | (a) as an oracle parameter. It limits each socket operation, not the whole request. |
| DR-079 | "While a rate limit lasts, the run waits up to about 15 minutes before giving up" | nearest: DR-079.c3, proved | S | (a) |
| DR-085 | "up to 15 looks in one stage (about half an hour)" | nearest: DR-085.c5, proved | S | (a) |
| DR-030 | "`shell.command_timeout_seconds` is the one place a stop cannot reach" | nearest: DR-030.c7, unmodelled | S | (a) stop latency ≤ the longest step that cannot be interrupted |
| DR-025 | git commands get "A 30-second timeout, so a hung git does not hang the stage." | DR-025.c8, out of scope | S | (b) |
| DR-062 | "Stopping sends SIGTERM to the whole group and SIGKILL after two seconds" | DR-062.c2, out of scope | S | (b) |
| DR-047 | "a slow probe (up to its 60 s timeout) delays the rest of that tick" | none | S | (a) a tick takes ≤ watchers × 60 s, with the clock as an oracle |
| DR-020 | classification "in ~10 seconds instead of ~10–100 seconds of reasoning" | none | S (measured) | (c) depends on the model and the hardware; a benchmark, not a test |
| DR-072 | "Each extra check is also another model turn, at least 4 seconds on a local model" | none | S | (a) count model turns; (c) for the seconds |

**Resource utilisation.** Most of the 79 `bound` claims are here, and most are proved.

| Source | Sentence | Claim | S/I | Check |
|---|---|---|---|---|
| DR-004 | "Every scope has a hard cap and fails explicitly on overflow rather than growing unbounded." | DR-004.c3, refuted (#26) | S | (a) |
| DR-010 | "reserve capacity for the model's expected output *before* computing how much input budget remains" | DR-010.c2, proved | S | (a) |
| DR-011 | "Return a bounded preview to the model containing both the beginning and the end of the result" | DR-011.c2, refuted (#57) | S | (a) |
| DR-024 | "Snapshots are capped (2 MiB per file, 500 files per turn)." | DR-024.c12, proved | S | (a) |
| DR-026 | "256 KiB per file, 8 MiB per session." | DR-026.c11, c12, c16, proved | S | (a) |
| DR-055 | "A turn keeps at most 200 steps and 400 rounds" | DR-055.c5, proved | S | (a) |
| DR-033 | "kept as a 6,000-character **tail** of the current stage's output" | DR-033.c2, proved | S | (a) |
| DR-062 | "The last 2,000 lines of its output are kept" | DR-062.c1, proved | S | (a). The per-line cap (`_MAX_LINE_CHARS = 4_000`) is implied only. |
| DR-069 | "At most four files and 12,000 characters are included." | DR-069.c3, proved | S | (a) |
| DR-071 | "At most 12,000 characters of diff are included" | DR-071.c3, refuted (#40) | S | (a) |
| DR-072 | "At most the last 3 commands are kept, with the last 2,000 characters of each" | DR-072.c4, proved | S | (a) |
| DR-085 | "the smallest supported window (4,096 tokens) still fits" | none | S | (a) the shared prompt and tool schemas fit the budget for 4,096; or (b) as a test |
| CODE | `DEFAULT_MAX_ARTIFACT_CHARS = 60_000`, one stage's output | DR-004.c5, proved | I | (a) |
| DR-069 | "Finding the path-like tokens takes time proportional to the length of the plan and the ledger" (added per #143) | **DR-069.c5, proved (this branch)** | I | (a) cost bound, and (b) timing test |
| CODE | other scans over text a model wrote (the ledger, verdicts, follow-ups) | none | I | (b) linear-time tests first, then (a) one at a time |
| CODE | `ContextBudget._fit` serialises the kept messages once per group it drops | CODE.context-fit, proved (functional only) | I | (a) a cost bound on the existing `Context` model |

**Capacity.**

| Source | Sentence | Claim | S/I | Check |
|---|---|---|---|---|
| DR-031 | "`MAX_OPEN_SESSIONS` is 6." | DR-031.c2, proved | S | (a) |
| DR-062 | "One session may have eight running at once" | DR-062.c3, proved | S | (a) |
| DR-026 | "Sessions are pruned to the most recent 50, so the directory does not grow without limit." | DR-026.c14, proved | S | (a) |
| CODE | `_MAX_SUBSCRIBERS = 8`, `_QUEUE_LIMIT = 2_000`, `_FRAME_HISTORY = 600` in the dashboard server | nearest: DR-029.c2 | I | (a) |
| CODE | the per-session prompt queue has no length cap | none | I | (a) to state a cap, or (c) if no cap is intended |
| CODE | the cron search looks ahead `_SEARCH_DAYS = 366 * 8` days | DR-047.c2 depends on it | I | (a) a small step bound |

**Reliability and recoverability.** These are mostly `liveness` claims, proved over oracle
failures.

| Source | Sentence | Claim | S/I | Check |
|---|---|---|---|---|
| DR-082 | "No network error escapes as a crash." | DR-082.c8, proved | S | (a) |
| DR-039 | "At most three retries per stage call (`_MAX_MALFORMED_TOOL_CALLS`)." | DR-039.c3, proved | S | (a) |
| DR-019 | "This is bounded at two nudges per agent call by default." | DR-019.c4, refuted (#21) | S | (a) |
| DR-024 | "A partial revert keeps what it could not restore, so a second attempt retries only those." | DR-024.c8, proved | S | (a) |
| DR-026 | "A session is written to disk after every turn, and can be picked up again." | DR-026.c1, proved | S | (a) |
| DR-011 | "Never fail the underlying tool call if artifact persistence itself fails" | DR-011.c5, proved | S | (a) |
| DR-015 | "Discovery failures are never fatal" | DR-015.c7, unmodelled | S | (a) |

**Security.** Named as a category only. About 80 claims in the register come from the
security-focused DRs (DR-008, 012, 023, 025, 044, 048, 050, 052, 053, 057, 073). They are
mostly `safety` claims and are modelled like any other functional claim.

**Usability.**

| Source | Sentence | Claim | S/I | Check |
|---|---|---|---|---|
| DR-030 | "`describe_limit` renders a cap for a person as a number or as the word \"unlimited\"" | DR-030.c3, proved | S | (a) |
| DR-085 | "\"Timed out after 120 seconds\" now adds: run it again with `background=true`" | DR-085.c6, proved | S | (a) |
| DR-063 | "Never more than three, no repeats, no empty label or request" | DR-063.c6, proved | S | (a) |
| CODE | "AutoSE's own errors are written for the user" | out of scope | S | (c) whether the wording works for a person is a judgement |
| DR-039 | "The dashboard shows each retry as an activity line" | DR-039.c5, out of scope | S | (c) rendering |

**Portability.**

| Source | Sentence | Claim | S/I | Check |
|---|---|---|---|---|
| DR-074 | "makes the behaviour the same on Windows, macOS and Linux" | DR-074.c5, proved | S | (a) the case-folding rule only |
| DR-062 | "Windows, which has no process groups, uses a job object instead" | nearest: DR-062.c16, out of scope | S | (c) the OS's behaviour |
| CODE | `requires-python = ">=3.11"`, PyYAML and rich only | none | I | (b) a CI matrix |
| DR-029 | "No CDN script, no Google Fonts, no markdown library" | DR-029.c6, out of scope | S | (b) a static check of the assets |

**Maintainability.** These are the `architecture` claims (88 of them).

| Source | Sentence | Claim | S/I | Check |
|---|---|---|---|---|
| DR-002 | "`logic/` never imports from `tui/` or `gui/`." | nearest: DR-002.c3, out of scope | S | (b) an import-graph test |
| DR-003 | tiers as "a single source of truth" | DR-003.c1, refuted (#35) | S | (a) |
| DR-078 | "`_is_transient` is the one place both paths ask \"is this worth retrying?\"." | DR-078.c6, proved | S | (a) |
| DR-063 | "`suggest_follow_ups(turn)` in logic is a pure function of a finished turn." | DR-063.c1, proved | S | (a) |

Resource caps, capacity, retry counts and architecture rules are already modelled as functional
claims (`bound`, `liveness`, `architecture`) and need nothing new. What is missing is the cost of
the code itself: how many steps a function takes as its input grows. Time budgets are a third
kind. They are proved over clock oracles, and the open question there is the overshoot, not the
bound.

## 3. The approach chosen, and why

**A cost model is an interpreter that charges.** `spec/AutoSEModel/NFR/Cost.lean` defines
`Costed α`, a value paired with a step count: the writer monad over `(Nat, +, 0)`, the same
shape as Danielsson's tick monad [4] and CSLib's `TimeM` [11]. It is under fifty lines and uses
no Mathlib. `TimeM` could not be used here, since it needs Mathlib, and the part we need is too
small to justify adding it.

Hand-placed ticks are the known weak point [8, 11, 12], so the prototype places none in the
scanner itself. `spec/AutoSEModel/NFR/Backtrack.lean` is a small backtracking regex matcher.
Like `sre`, it is written in continuation-passing style: a greedy `[…]*` takes all it can, then
gives characters back one at a time, trying the rest of the pattern at each place it could stop.
It charges one step for each character tested against a class or a literal, including the test
that finds the end of the text, and nothing else. A Python pattern is transcribed as data (a
`Re` value), and its cost follows from the matcher. A wrong pattern transcription can still slip
in. Three things guard against that:

- the differential test compares the matcher's results with `re`'s on generated text;
- the timing test runs the real scan;
- the transcriptions are a handful of lines each, next to the Python they copy.

**Explicit constants, not big-O.** The bound is "steps ≤ 154·n + 1", where n is the length of
the text. `omega` proves bounds of that form. Big-O would need limits and filters (Mathlib) and
buys nothing here [6]. The constant is loose and that is fine. The claim is about the shape of
the growth.

**A new claim kind, `cost`.** The existing `bound` claims bound the code's own quantities: files
kept, characters shown, attempts made. A cost claim bounds something the code never computes,
the steps of a model of it. Mixing the two would let a cost claim look like it bounds a number
the code holds. `scripts/trace.py` did not check kinds at all, so the change is small:

- it now has a `KINDS` set, which includes `cost`, and rejects a claim whose kind is not in it;
- `spec/COVERAGE.md` gains one line giving in-scope claims by kind and status.

**Every cost claim comes with a timing test.** For each `cost` claim there is a test in
`tests/test_nfr_timing.py` that times the real code, including on the inputs that break the old
version. Its budget is the larger of 0.5 s and 200 times a baseline measured in the same run (one
linear `re` pass over the same text), capped at 30 s. On the machines tried so far, 200 baselines
come to 14 to 54 ms, so in practice the budget is the 0.5 s floor; the scaling only starts to
matter on a machine about ten times slower. The new scan takes about 10 ms or less on those inputs
and the old one 8 to 10 s or more, so the test fails when the growth goes from linear to
quadratic, and has a wide margin otherwise.

## 4. The prototype

Files:

- `spec/AutoSEModel/NFR/Cost.lean` holds `Costed`, its monad instance and its simp lemmas.
- `spec/AutoSEModel/NFR/Backtrack.lean` holds the matcher (`run`, `starRun`, `litRun`,
  `matchC`, `findall`) and general lemmas about the cost of a greedy star:
  - `starRun_cost_ge`: a star looks at every character it takes;
  - `starRun_le_bound`: its cost is at most the sum over the places it could stop;
  - `starRun_le`: with a cheap failing continuation, the star costs
    `(taken + 1)·(C + 1) + E`, because the continuation succeeds at most once.
- `spec/AutoSEModel/NFR/PathTokens.lean` holds the transcribed patterns, the costed scan and the
  theorems.
- `tests/model/test_nfr_path_tokens.py` holds the differential tests and the step counts on
  pumped inputs.
- `tests/test_nfr_timing.py` holds the timing budget.

**What is proved.**

- `path_tokens_linear` (`@[dr_claim "DR-069.c5"]`): for every text,
  `(pathTokensC text).cost ≤ 154 * text.length + 1`. Here `pathTokensC` is
  `for run in _RUN.finditer(text): _PATH_LIKE.match(run)` run on the matcher, and it is tagged
  `@[py_mirror "logic.workflows.named_files.path_tokens"]`. The proof bounds each alternative of
  `_PATH_LIKE` on a run of length L:
  - the directory alternative, `7L + 2`: after each `/` its lookaheads read only up to the next
    `/`, so the parts they read do not overlap (`dir_starBound`);
  - the extension alternative, `5L + 5`: only one continuation can succeed;
  - the thirteen known names, at most 132 steps in all.

  The runs do not overlap either, so the total is linear.
- `old_scan_quadratic`: the pattern before #118, `[\w./\-]*\w\.\w+` with `findall`, takes at
  least `n(n+1)/2` steps on `n` letters. Every attempt fails, and each first takes the rest of
  the run and then gives it back.
- `old_scan_not_linear`: for the old pattern, no `c` and `d` give `cost ≤ c·n + d` for every
  text. This is the refuting witness the model would have produced. It is left untagged, as #118
  leaves `extensionless_path_missed`, because the old pattern is no longer in the code.
- `old_vs_new_800_letters` pins two numbers from the table below by `decide +kernel`.

Steps on pumped inputs, from the model (`#eval`):

| Input | old pattern, `findall` | new scan |
|---|---|---|
| `a` × 100 | 15,352 | 620 |
| `a` × 800 | 962,802 | 4,820 |
| `/` × 800 | 642,402 | 5,621 |
| `a/` × 400 | 802,402 | 5,620 |
| `a␠` × 400 (many short runs) | 2,802 | 10,401 |

The last row is the price of the new scan. Each run tries all three alternatives, so text made
of many short runs costs more steps than before. It is still linear.

On the real code, 50,000 characters of `a`, `/` or `a/` took 8 to 10 s or more each with the old
pattern on one laptop. With `path_tokens` they took 1 to 4 ms there (up to about 10 ms on other
machines).

**How it ties to the Python.**

- `pathTokensC` carries `@[py_mirror "logic.workflows.named_files.path_tokens"]`.
  `test_costed_scan_finds_what_path_tokens_finds` checks it returns what `path_tokens` returns on
  generated ASCII text, including pumped pieces, dotfiles, known names and glued words.
- `test_engine_on_the_old_pattern_finds_what_re_finds` checks the matcher against `re.findall`
  for the old pattern. That is evidence that the matcher's backtracking order gives `re`'s
  results beyond the new pattern.
- `test_path_tokens_is_fast_on_pumped_text` times the real `path_tokens` on
  eight pumped shapes of 50,000 characters each.

**What is not modelled.**

- `\w` is ASCII in the model and Unicode in Python, as in the rest of the model.
- `(?:[\w.-]*/)+` is written as `[\w./-]*/`. It matches the same strings and tries the same end
  points in the same order (each `/`, last first). Its step count should differ only by a constant
  (after each `/` the work is one segment), but that is argued, not proved; the timing test backs
  it.
- The lookbehind `(?<![\w./-])` is left out. `path_tokens` matches at the start of a string that
  is one whole run, where it always holds.
- `sre`'s optimisations (literal prefixes, peeking at the next literal) change constants. The
  model's steps are not `sre`'s instructions.
- An empty match in `findall` is treated as no match, since none of these patterns can match the
  empty string.

## 5. What Lean can and cannot say about NFRs here

It can say:

- **Step bounds** over a cost model, for every input: linear, or any polynomial written with
  explicit constants. It can also give lower bounds and refuting witnesses ("no linear bound
  holds"). These are the properties a review may catch by eye and tests catch only on the
  inputs someone thought of.
- **Resource caps** as functional properties. The register already has many: files, bytes,
  history, retries.
- **Time budgets over clock oracles**: when the clock says the budget is spent, the run stops
  within k more steps. That is Lamport's "time is just a variable" [24]. The overshoot bound is
  the missing piece (roadmap item 2).
- **Counts of expensive events**: model turns, network requests, files read. These are often a
  better stand-in for time than seconds are.

It cannot say:

- **Seconds.** A step count tells you about the growth, not the time. The link from steps to
  seconds is the timing test, and a test only covers the inputs it runs.
- **That the cost model matches `sre`.** The matcher is a model of backtracking. CPython's engine
  is C code with its own optimisations. The differential test checks results, not step counts.
  If `sre` did something worse than our matcher, for example backtracking where ours does not,
  the proof would not notice, though the timing test would.
- **Memory**, other than through the caps the code holds. Python object overhead, the
  interpreter and the garbage collector are outside the model.
- **External services**: a model server's latency, a slow disk, the network. These stay oracles.
- **Portability across operating systems and Python versions**, other than rules the code
  applies itself, such as case folding.
- **Rendering and usability**: whether a message helps a person.

## 6. Roadmap

Ordered by value: how likely the gap is to bite, and how cheap it is to close.

1. **Cost claims for the other scans over model-written text.** The ledger parser, the verdict
   reader and the follow-up extraction all run regexes over model output at every stage. Start
   with a timing test for each, using pumped inputs (prefix · pump^k · suffix [13, 26]). Then
   transcribe any pattern with two adjacent overlapping stars into `Backtrack` and prove its
   bound or refute it.
2. **Overshoot past a time budget.** DR-009's budget and DR-030's stop are proved as "the run
   stops once the clock says so". Prove instead that elapsed time at the stop is at most the
   budget plus the longest step that cannot be interrupted (a model call, a command, a process
   wait). That gives the refuted DR-009.c3 and CODE.time-budget-in-stage a quantitative
   statement to aim at.
3. **The worst-case wall clock of one inference call.** The backoff sleeps add up to 915 s
   ("about 15 minutes", DR-078). Each of the fourteen attempts can also wait for the request
   timeout (900 s per socket operation by default). As an oracle-time theorem this is a sum, and
   writing it down would show how far the real worst case is from the DR's sentence.
4. **Total size of a session file.** Combine the proved caps (8 MiB of changes, 2 MiB of
   traces, 50 sessions) into one bound, and see where it fails: the prompt queue and the history
   have no cap of their own.
5. **Stage input against the smallest window.** Prove that the worst-case Execute or Validate
   opening fits the smallest supported window (4,096 tokens, DR-085), or find the combination
   that does not (12,000 + 12,000 characters of files and diff, a 6,000-character tail, kept
   checks).
6. **Cost of `ContextBudget._fit`.** Put a cost semantics on the existing `Context` model: work
   per round ≤ (groups + 1) × budget. DR-030 made round counts unlimited, which makes this
   matter more.
7. **Cron search horizon.** A small step bound that DR-047.c2's "never fires" refusal depends on.

Tooling that would help along the way:

- a `#costed` command that derives a costed version of a mirror and proves its `.val` equals the
  mirror, the way Isabelle's `time_fun` [8] derives a time function;
- a growth check in the timing tests that fits the exponent over three sizes, as trend-prof [25]
  does. Not adopted for now (Discussion #143, question 3): it would not catch a constant-factor
  slowdown either, and the Lean bound already rules out super-linear growth of the model. It
  would catch mild super-linear growth in the real code that the budget lets through, which was
  not judged worth a CI check.

## 7. Decisions (Discussion #143)

The five questions this prototype left open were decided in
[Discussion #143](https://github.com/nitheesh-me/autose/discussions/143) as `1A 2A 3B 4B 5 ok`:

1. **Cost claims quote a DR.** DR-069 now says *"Finding the path-like tokens takes time
   proportional to the length of the plan and the ledger: each run of path characters is read a
   bounded number of times."* The cost claim is `DR-069.c5` (it was `CODE.path-tokens-linear`,
   quoting `path_tokens`' docstring). A general DR for every scan over model-written text can come
   later, if a second scan gets a cost claim.
2. **The kind is `cost`.** It says what is proved, the steps of a model of the code, and not
   wall-clock time. The checker rejects any other kind name.
3. **No growth-exponent check on CI.** The timing budget stays as it is (200 linear passes, at
   least 0.5 s, at most 30 s). A growth check would not catch a constant-factor slowdown either
   (a 10× slower linear scan still has exponent 1; see `AutoSE.Decisions.D143` on `verified-se`),
   and the Lean bound already refutes super-linear growth of the model. What it would add is
   catching mild super-linear growth in the real code that the budget lets through (D143's
   `growth_catches_what_budget_misses`); that was not judged worth a CI check.
4. **No calibration against `sre`'s own step counts.** It would need a custom debug build of
   CPython; the differential tests against `re` and the timing test on the real code cover the
   gap well enough for a claim about the shape of the growth.
5. **No Mathlib.** Nothing here needs it.
