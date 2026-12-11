/-
Decision #141 (https://github.com/nitheesh-me/autose/discussions/141, issue #81): when one tool
round is too big to keep, should the session history in front of it still be kept?

Each option is a property of a fitting function `F` with the shape of `ContextBudget._fit`
(`AutoSE.Context.fit`), observed on two follow-up requests (a small explicit abstraction:
the options differ only on inputs like these):

* `oneOld`: one earlier exchange (6 tokens), the request, a 5,000-token tool round, then a
  small round, with a 3,600-token target. Everything but the huge round fits.
* `twoOld`: the same with two earlier exchanges in front.

Writing the options down showed that B and C agree on `oneOld` (with one earlier exchange,
"history fills what is left" and "pin the newest exchange" keep the same thing); they differ
only when more than one earlier exchange would fit, which `twoOld` shows.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Context

namespace AutoSE.Decisions.D141

open AutoSE.Context

abbrev Fitter := List Msg → Option Nat → Nat → Nat → Option (List Msg)

/-- One earlier exchange in front of the request (`AutoSE.Context.followUp`). -/
def oneOld : List Msg := followUp

/-- Two earlier exchanges in front of the request. -/
def twoOld : List Msg :=
  [⟨.system, 1, "sys"⟩, ⟨.user, 3, "older question"⟩, ⟨.assistant, 3, "older answer"⟩,
   ⟨.user, 3, "old question"⟩, ⟨.assistant, 3, "old answer"⟩,
   ⟨.user, 4, "current request"⟩,
   ⟨.assistant, 1, "call 1"⟩, ⟨.tool, 5000, "huge result"⟩,
   ⟨.assistant, 1, "call 2"⟩, ⟨.tool, 3, "small result"⟩]

/-- The labels `F` keeps for a request at index `r`, with a 4,000-token budget and a 3,600-token
target. -/
def kept (F : Fitter) (ms : List Msg) (r : Nat) : List String :=
  ((F ms (some r) 4000 3600).map (·.map (·.label))).getD []

/-- Option A, DR-004.c12 as it stands: "the oldest optional context is dropped first … so it
goes first, one whole exchange at a time". The kept groups are one newest unbroken run, so the
huge round cuts off the history in front of it, while the small round is kept. -/
def optionA (F : Fitter) : Prop :=
  kept F oneOld 3 = ["sys", "current request", "call 2", "small result"] ∧
  kept F twoOld 5 = ["sys", "current request", "call 2", "small result"]

/-- Option B: once this call's rounds stop at a group that does not fit, history exchanges are
still added, newest first, while they fit. Both earlier exchanges are kept. -/
def optionB (F : Fitter) : Prop :=
  kept F oneOld 3 = ["sys", "old question", "old answer", "current request", "call 2",
    "small result"] ∧
  kept F twoOld 5 = ["sys", "older question", "older answer", "old question", "old answer",
    "current request", "call 2", "small result"]

/-- Option C: the newest earlier exchange is pinned, as the request is; older history still
follows A's rule. -/
def optionC (F : Fitter) : Prop :=
  kept F oneOld 3 = ["sys", "old question", "old answer", "current request", "call 2",
    "small result"] ∧
  kept F twoOld 5 = ["sys", "old question", "old answer", "current request", "call 2",
    "small result"]

/-- Today's `_fit` satisfies option A. -/
theorem current_code_satisfies_A : optionA fit := by
  unfold optionA kept oneOld twoOld; decide +kernel

/-- For every input, today's `_fit` keeps a newest unbroken run of the optional groups (the
proved DR-004.c12, `fit_drops_oldest_first`). -/
theorem current_code_keeps_a_newest_run (ms : List Msg) (req : Option Nat) (budget target : Nat)
    (out : List Msg) (h : fit ms req budget target = some out) :
    ∃ r l m, resolveReq ms req = some r ∧ (userIdx ms).getLast? = some l ∧
      out = assemble (sysOf ms) ms[r]! (if l != r then [ms[l]!] else [])
        ((optionalGroups ms r l).drop m) :=
  fit_drops_oldest_first ms req budget target out h

/-- A conflicts with B and with C, on the one-exchange input. -/
theorem A_conflicts_B (F : Fitter) : optionA F → optionB F → False := by
  intro ⟨ha, _⟩ ⟨hb, _⟩; exact absurd (ha.symm.trans hb) (by decide)

theorem A_conflicts_C (F : Fitter) : optionA F → optionC F → False := by
  intro ⟨ha, _⟩ ⟨hc, _⟩; exact absurd (ha.symm.trans hc) (by decide)

/-- B and C ask for the same thing on `oneOld`; they conflict only on `twoOld`. -/
theorem B_conflicts_C (F : Fitter) : optionB F → optionC F → False := by
  intro ⟨_, hb⟩ ⟨_, hc⟩; exact absurd (hb.symm.trans hc) (by decide)

end AutoSE.Decisions.D141
