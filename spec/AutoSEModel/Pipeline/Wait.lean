/-
The pause before a retry: `_wait(cancel, seconds)` in `src/logic/workflows/staged.py`.

```python
deadline = time.monotonic() + seconds
while not cancel.requested:
    left = deadline - time.monotonic()
    if left <= 0:
        return
    time.sleep(min(_WAIT_SLICE_SECONDS, left))
```

Time is an integer count of some unit (the differential test uses milliseconds, with the slice
`_WAIT_SLICE_SECONDS` = 0.05 s as 50). Effects are oracles: the clock is read once to set the
deadline (`start`), and each pass of the loop is one *check*, which reads `cancel.requested` and,
when that is false, the clock. `checks` lists what each check reads, in order. The result is the
sleeps taken, in order, and how the wait ended.

In the runner model (`Pipeline/Runner.lean`) the pause is `retryPause` and a stop during it is the
next attempt's `stopBefore`; this file is the wait itself.
-/
import AutoSEModel.Trace

namespace AutoSE.Pipeline.Wait

/-- How `_wait` ended: a check saw the stop, the deadline passed, or the oracle ran out. -/
inductive Ending where
  | stopped | elapsed | unknown
  deriving DecidableEq, Repr

/-- The loop from one check on: `checks` holds, per check, `cancel.requested` and the clock. -/
def loop (slice deadline : Int) : List (Bool × Int) → List Int × Ending
  | [] => ([], .unknown)
  | (stop, now) :: rest =>
    if stop then ([], .stopped) else
    let left := deadline - now
    if left ≤ 0 then ([], .elapsed) else
    let r := loop slice deadline rest
    (min slice left :: r.1, r.2)

/-- `_wait`: the deadline is the clock at the start plus `seconds`. -/
@[py_mirror "logic.workflows.staged._wait"]
def wait (slice start seconds : Int) (checks : List (Bool × Int)) : List Int × Ending :=
  loop slice (start + seconds) checks

/-- Every sleep is at most one slice, and positive. -/
theorem loop_sleeps_le (slice deadline : Int) (hs : 0 < slice) :
    ∀ checks, ∀ d ∈ (loop slice deadline checks).1, 0 < d ∧ d ≤ slice := by
  intro checks
  induction checks with
  | nil => simp [loop]
  | cons c rest ih =>
    obtain ⟨stop, now⟩ := c
    unfold loop
    by_cases h1 : stop = true
    · simp [h1]
    · by_cases h2 : deadline - now ≤ 0
      · simp [h1, h2]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rintro d (rfl | hd)
        · exact ⟨by omega, by omega⟩
        · exact ih d hd

/-- The wait ends no later than the first check that sees the stop: if check `j` reads
`cancel.requested` as true, the wait sleeps at most `j` times and does not run out. If, besides,
the earlier checks saw no stop and the deadline had not passed, it ends at check `j`, stopped,
after exactly `j` sleeps. -/
theorem loop_stop_seen (slice deadline : Int) :
    ∀ (checks : List (Bool × Int)) (j : Nat) (now : Int), checks[j]? = some (true, now) →
      (loop slice deadline checks).1.length ≤ j ∧ (loop slice deadline checks).2 ≠ .unknown ∧
      ((∀ i < j, ∀ c, checks[i]? = some c → c.1 = false ∧ c.2 < deadline) →
        (loop slice deadline checks).1.length = j ∧ (loop slice deadline checks).2 = .stopped) := by
  intro checks
  induction checks with
  | nil => intro j now h; simp at h
  | cons c rest ih =>
    intro j now h
    obtain ⟨stop, t⟩ := c
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [loop]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨ih1, ih2, ih3⟩ := ih j now h
      unfold loop
      by_cases h1 : stop = true
      · simp only [h1, ↓reduceIte, List.length_nil, Nat.zero_le, ne_eq, reduceCtorEq,
          not_false_eq_true, true_and]
        intro hpre
        have := hpre 0 (by omega) _ rfl
        simp at this
      · by_cases h2 : deadline - t ≤ 0
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_le,
            ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          intro hpre
          have := hpre 0 (by omega) _ rfl
          simp at this; omega
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          refine ⟨by omega, ih2, fun hpre => ?_⟩
          obtain ⟨e1, e2⟩ := ih3 (fun i hi c hc => hpre (i + 1) (by omega) c (by simpa using hc))
          exact ⟨by omega, e2⟩

/-- DR-030.c24: "a stop during the wait ends the run without waiting it out." Say the stop is
asked for while the wait is running, after check `j - 1` read `cancel.requested` as false and
before check `j` reads it (as true; `CancelToken.requested` stays true once set). Then the wait
ends at check `j`, stopped (the deadline is not waited out), after `j` sleeps; every sleep is at
most one slice, so at most one slice, the sleep between checks `j - 1` and `j`, is slept after
the stop was asked for. If the deadline passed first, the wait ended earlier still. -/
@[dr_claim "DR-030.c24"]
theorem wait_cut_short_by_stop (slice start seconds : Int) (hs : 0 < slice)
    (checks : List (Bool × Int)) (j : Nat) (now : Int)
    (hj : checks[j]? = some (true, now)) :
    let r := wait slice start seconds checks
    (∀ d ∈ r.1, 0 < d ∧ d ≤ slice) ∧ r.1.length ≤ j ∧ r.2 ≠ .unknown ∧
    ((∀ i < j, ∀ c, checks[i]? = some c → c.1 = false ∧ c.2 < start + seconds) →
      r.1.length = j ∧ r.2 = .stopped) :=
  ⟨loop_sleeps_le slice _ hs checks, loop_stop_seen slice _ checks j now hj⟩

/-- A one-minute pause (60000 ms) with a stop asked for 200 ms in: checks every 50 ms see no stop
until the fifth, and the wait ends there after four sleeps of 50 ms, not a minute. -/
theorem wait_minute_stopped_early :
    wait 50 0 60000 [(false, 0), (false, 50), (false, 100), (false, 150), (true, 200)] =
      ([50, 50, 50, 50], .stopped) := by decide +kernel

end AutoSE.Pipeline.Wait
