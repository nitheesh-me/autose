/-
Fitting a request into the context budget: `ContextBudget._fit`, `_history_groups` and
`_assistant_groups` (`src/logic/common/context.py`), on the first fit of a call (no cached
`_window_start`). The request is the index the caller gives (`request_index`, which
`AgentMemory` records), or else the first user message.

A message is its role, a size in tokens (the estimator is additive here), and a label so
witnesses can say which message survived. The omission notice is not modelled.
-/
import AutoSEModel.Trace

namespace AutoSE.Context

inductive Role where
  | system | user | assistant | tool
  deriving DecidableEq, Repr, Inhabited

structure Msg where
  role : Role
  size : Nat
  label : String := ""
  deriving DecidableEq, Repr, Inhabited

def est (ms : List Msg) : Nat := (ms.map (·.size)).sum

/-- `_assistant_groups`: a group starts at each assistant or user message; tool messages join
the open group; leading tool messages with no group are dropped. -/
@[py_mirror "logic.common.context.ContextBudget._assistant_groups"]
def groups (ms : List Msg) : List (List Msg) :=
  let step := fun (acc : List (List Msg) × List Msg) (m : Msg) =>
    if m.role == .assistant || m.role == .user then
      ((if acc.2.isEmpty then acc.1 else acc.1 ++ [acc.2]), [m])
    else if acc.2.isEmpty then acc else (acc.1, acc.2 ++ [m])
  let (gs, cur) := ms.foldl step ([], [])
  if cur.isEmpty then gs else gs ++ [cur]

/-- `_history_groups`: each user message starts a group and what follows joins it, so an old
question and its answer are kept or dropped together. -/
@[py_mirror "logic.common.context.ContextBudget._history_groups"]
def histGroups (ms : List Msg) : List (List Msg) :=
  ms.foldl (fun gs m =>
    if m.role == .user || gs.isEmpty then gs ++ [[m]]
    else gs.dropLast ++ [gs.getLast! ++ [m]]) []

/-- Indices of the user messages. -/
def userIdx (ms : List Msg) : List Nat :=
  (List.range ms.length).filter (fun i => (ms[i]?.map (·.role)) == some .user)

/-- The system prompt, when the first message is one. -/
def sysOf (ms : List Msg) : List Msg :=
  match ms with | m :: _ => if m.role == .system then [m] else [] | [] => []

/-- The request: the index the caller gave, when it is a user message, else the first one. -/
def resolveReq (ms : List Msg) (req : Option Nat) : Option Nat :=
  match req with
  | some i => if (userIdx ms).contains i then some i else (userIdx ms).head?
  | none => (userIdx ms).head?

/-- An optional group and where it goes back: 0 before the request (projected history), 1
between the request and the latest user turn, 2 after the latest user turn. -/
abbrev Tagged := Nat × List Msg

/-- The request in transcript order: system, kept history, request, kept rounds, latest turn,
kept rounds after it (`assemble` in `_fit`). -/
def assemble (system : List Msg) (request : Msg) (latest : List Msg) (kept : List Tagged) :
    List Msg :=
  let part := fun (w : Nat) => (kept.filter (·.1 == w)).flatMap (·.2)
  system ++ part 0 ++ [request] ++ part 1 ++ latest ++ part 2

/-- One step of the `reversed(groups)` loop: once a group does not fit, stop. -/
def keepStep (system : List Msg) (request : Msg) (latest : List Msg) (target : Nat)
    (acc : List Tagged × Bool) (g : Tagged) : List Tagged × Bool :=
  if acc.2 then acc
  else if est (assemble system request latest (g :: acc.1)) > target then (acc.1, true)
  else (g :: acc.1, false)

/-- Keep the newest groups while they fit `target` (the `reversed(groups)` loop). -/
def keepNewest (system : List Msg) (request : Msg) (latest : List Msg) (target : Nat)
    (gs : List Tagged) : List Tagged :=
  (gs.reverse.foldl (keepStep system request latest target) ([], false)).1

/-- Keep the newest groups while they fit, then, if the loop stopped at a round of this call
(not at a history exchange), let the history fill what is left, newest exchange first, while
exchanges fit (#81). `gs` has the history (tag 0) first. -/
def keepFill (system : List Msg) (request : Msg) (latest : List Msg) (target : Nat)
    (gs : List Tagged) : List Tagged :=
  let kept := keepNewest system request latest target gs
  let hist := gs.filter (·.1 == 0)
  if kept.length < gs.length - hist.length then
    (hist.reverse.foldl (keepStep system request latest target) (kept, false)).1
  else kept

/-- The optional groups in transcript order, oldest first: projected history in front of the
request `r`, the rounds between it and the latest user turn `l`, then the rounds after `l`. -/
def optionalGroups (ms : List Msg) (r l : Nat) : List Tagged :=
  let betweenEnd := if l != r then l else ms.length
  (histGroups ((ms.take r).drop (sysOf ms).length)).map (0, ·) ++
  (groups ((ms.take betweenEnd).drop (r + 1))).map (1, ·) ++
  (if l != r then (groups (ms.drop (l + 1))).map (2, ·) else [])

/-- `_fit` (first call, `EVICTION_REFILL_FRACTION` folded into `target`). `none` is
`ContextBudgetError`. -/
@[py_mirror "logic.common.context.ContextBudget._fit"]
def fit (ms : List Msg) (req : Option Nat) (budget target : Nat) : Option (List Msg) :=
  let system := sysOf ms
  match resolveReq ms req, (userIdx ms).getLast? with
  | some r, some l =>
    let request := ms[r]!
    let latest := if l != r then [ms[l]!] else []
    if est (system ++ [request] ++ latest) > budget then none else
    let gs := optionalGroups ms r l
    let target := if est (system ++ [request] ++ latest) > target then budget else target
    some (assemble system request latest (keepFill system request latest target gs))
  | _, _ => none

/-- `_fit` before #81: the kept groups were one newest unbroken run. -/
def fitBefore (ms : List Msg) (req : Option Nat) (budget target : Nat) : Option (List Msg) :=
  let system := sysOf ms
  match resolveReq ms req, (userIdx ms).getLast? with
  | some r, some l =>
    let request := ms[r]!
    let latest := if l != r then [ms[l]!] else []
    if est (system ++ [request] ++ latest) > budget then none else
    let gs := optionalGroups ms r l
    let target := if est (system ++ [request] ++ latest) > target then budget else target
    some (assemble system request latest (keepNewest system request latest target gs))
  | _, _ => none

theorem mem_assemble (system : List Msg) (request : Msg) (latest : List Msg)
    (kept : List Tagged) :
    (∀ m ∈ system, m ∈ assemble system request latest kept) ∧
    request ∈ assemble system request latest kept ∧
    (∀ m ∈ latest, m ∈ assemble system request latest kept) := by
  refine ⟨fun m hm => ?_, ?_, fun m hm => ?_⟩
  · simp [assemble, hm]
  · simp [assemble]
  · simp [assemble, hm]

/-- CODE.context-fit: whatever is dropped, the system prompt, the request being answered and
the latest user turn are in what is sent. -/
@[dr_claim "CODE.context-fit"]
theorem fit_keeps_mandatory (ms : List Msg) (req : Option Nat) (budget target : Nat)
    (out : List Msg) (h : fit ms req budget target = some out) :
    (∀ m ∈ sysOf ms, m ∈ out) ∧
    (∀ r, resolveReq ms req = some r → ms[r]! ∈ out) ∧
    (∀ l, (userIdx ms).getLast? = some l → ms[l]! ∈ out) := by
  unfold fit at h
  cases hr : resolveReq ms req with
  | none => simp [hr] at h
  | some r =>
    cases hl : (userIdx ms).getLast? with
    | none => simp [hr, hl] at h
    | some l =>
      simp only [hr, hl] at h
      generalize hL : (if l != r then [ms[l]!] else []) = latest at h
      split at h
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hs, hq, hlt⟩ := mem_assemble (sysOf ms) ms[r]! latest _
        refine ⟨hs, fun r' hr' => ?_, fun l' hl' => ?_⟩
        · cases hr'; exact hq
        · cases hl'
          by_cases hlr : l = r
          · subst hlr; exact hq
          · exact hlt _ (by rw [← hL]; simp [hlr])

theorem keepStep_stopped (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat) :
    ∀ (ys : List Tagged) (a : List Tagged × Bool), a.2 = true →
      ys.foldl (keepStep system request latest t) a = a := by
  intro ys; induction ys with
  | nil => intro a _; rfl
  | cons y ys ihy =>
    intro a ha; simp only [List.foldl_cons, keepStep, ha, ite_true]; exact ihy a ha

theorem keepNewest_fold_suffix (system : List Msg) (request : Msg) (latest : List Msg)
    (t : Nat) : ∀ (xs : List Tagged) (acc : List Tagged × Bool),
      ∃ k, (xs.foldl (keepStep system request latest t) acc).1 = (xs.take k).reverse ++ acc.1 := by
  intro xs
  induction xs with
  | nil => intro acc; exact ⟨0, by simp⟩
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    by_cases h2 : acc.2 = true
    · refine ⟨0, ?_⟩
      rw [keepStep_stopped _ _ _ _ xs _ (by simp [keepStep, h2])]
      simp [keepStep, h2]
    · by_cases h3 : est (assemble system request latest (x :: acc.1)) > t
      · refine ⟨0, ?_⟩
        rw [keepStep_stopped _ _ _ _ xs _ (by simp [keepStep, h2, h3])]
        simp [keepStep, h2, h3]
      · obtain ⟨k, hk⟩ := ih (x :: acc.1, false)
        refine ⟨k + 1, ?_⟩
        have : keepStep system request latest t acc x = (x :: acc.1, false) := by
          simp [keepStep, h2, h3]
        rw [this, hk]; simp

/-- The kept groups are always the newest ones: a contiguous suffix of the optional groups. -/
theorem keepNewest_suffix (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat)
    (gs : List Tagged) : ∃ m, keepNewest system request latest t gs = gs.drop m := by
  obtain ⟨k, hk⟩ := keepNewest_fold_suffix system request latest t gs.reverse ([], false)
  refine ⟨gs.length - k, ?_⟩
  unfold keepNewest
  rw [hk, List.take_reverse, List.reverse_reverse, List.append_nil]

/-- One run of the `reversed(groups)` loop from `acc`: it adds the first `k` groups of `xs`
(newest first), and the next one, if any, did not fit with them. -/
theorem keep_fold_spec (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat) :
    ∀ (xs acc : List Tagged), ∃ k,
      (xs.foldl (keepStep system request latest t) (acc, false)).1 = (xs.take k).reverse ++ acc ∧
      ∀ x, (xs.drop k).head? = some x →
        est (assemble system request latest (x :: ((xs.take k).reverse ++ acc))) > t := by
  intro xs
  induction xs with
  | nil => intro acc; exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    by_cases h3 : est (assemble system request latest (x :: acc)) > t
    · refine ⟨0, ?_, ?_⟩
      · rw [keepStep_stopped _ _ _ _ xs _ (by simp [keepStep, h3])]
        simp [keepStep, h3]
      · intro y hy; simp at hy; subst hy; simpa using h3
    · have hs : keepStep system request latest t (acc, false) x = (x :: acc, false) := by
        simp [keepStep, h3]
      obtain ⟨k, hk, hmax⟩ := ih (x :: acc)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [hs, hk]; simp
      · intro y hy
        have := hmax y (by simpa using hy)
        simpa using this

/-- The same, for a list fed oldest first (`reversed`): what is added is a newest run of `l`,
and the newest group left out, if any, did not fit. -/
theorem keep_newest_run (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat)
    (l acc : List Tagged) : ∃ a, a ≤ l.length ∧
      (l.reverse.foldl (keepStep system request latest t) (acc, false)).1 = l.drop a ++ acc ∧
      ∀ x, (l.take a).getLast? = some x →
        est (assemble system request latest (x :: (l.drop a ++ acc))) > t := by
  obtain ⟨k, hk, hmax⟩ := keep_fold_spec system request latest t l.reverse acc
  refine ⟨l.length - k, by omega, ?_, fun x hx => ?_⟩
  · rw [hk, List.take_reverse, List.reverse_reverse]
  · have h1 := hmax x (by rw [List.drop_reverse, List.head?_reverse]; simpa using hx)
    rwa [List.take_reverse, List.reverse_reverse] at h1

/-- DR-004 (amended for #81, decided in #141): "when a round of this call is too big to keep,
the rounds stop there, and the session history in front of the request still fills the room
that is left, newest exchange first, for as long as exchanges fit." With the optional groups
split into the history `hist` (all in front of the request) and this call's `rounds`, what is
kept is a newest run of each, `hist.drop a ++ rounds.drop b`:
* no round is dropped while a history exchange is kept in front of it, unless a round did not
  fit: if `b > 0`, the newest dropped round did not fit with the kept rounds alone;
* the history is filled as far as it fits: the newest dropped exchange, if any, did not fit
  with what was kept. -/
theorem keepFill_spec (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat)
    (hist rounds : List Tagged) (hh : ∀ g ∈ hist, g.1 = 0) (hr : ∀ g ∈ rounds, g.1 ≠ 0) :
    ∃ a b, keepFill system request latest t (hist ++ rounds) = hist.drop a ++ rounds.drop b ∧
      (∀ x, (rounds.take b).getLast? = some x →
        est (assemble system request latest (x :: rounds.drop b)) > t) ∧
      (∀ x, (hist.take a).getLast? = some x →
        est (assemble system request latest (x :: (hist.drop a ++ rounds.drop b))) > t) := by
  have hf : (hist ++ rounds).filter (·.1 == 0) = hist := by
    rw [List.filter_append, List.filter_eq_self.mpr (by simpa using hh),
      List.filter_eq_nil_iff.mpr (by simpa using hr), List.append_nil]
  obtain ⟨m, hmle, hm, hmax⟩ := keep_newest_run system request latest t (hist ++ rounds) []
  simp only [List.append_nil] at hm hmax
  unfold keepFill keepNewest
  simp only [hf, hm]
  by_cases hlt : ((hist ++ rounds).drop m).length < (hist ++ rounds).length - hist.length
  · -- stopped at a round: m > hist.length
    simp only [hlt, ite_true]
    have hmh : hist.length < m := by
      rw [List.length_drop, List.length_append] at hlt; omega
    have hd : (hist ++ rounds).drop m = rounds.drop (m - hist.length) := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    obtain ⟨a, -, ha, hamax⟩ := keep_newest_run system request latest t hist
      (rounds.drop (m - hist.length))
    refine ⟨a, m - hist.length, by rw [hd, ha], fun x hx => ?_, fun x hx => by
      simpa [hd] using hamax x hx⟩
    have : ((hist ++ rounds).take m).getLast? = some x := by
      rw [List.take_append, List.take_of_length_le (by omega),
        List.getLast?_append, hx]; rfl
    simpa [hd] using hmax x this
  · -- stopped in the history, or kept everything: one newest run, all rounds kept
    simp only [hlt, ite_false]
    have hmh : m ≤ hist.length := by
      rw [List.length_drop, List.length_append] at hlt
      rw [List.length_append] at hmle
      by_cases h0 : rounds.length = 0
      · omega
      · omega
    refine ⟨m, 0, by rw [List.drop_append_of_le_length hmh]; simp, by simp, fun x hx => ?_⟩
    have : ((hist ++ rounds).take m).getLast? = some x := by
      rw [List.take_append_of_le_length hmh]; exact hx
    have h1 := hmax x this
    rwa [List.drop_append_of_le_length hmh] at h1

/-- The optional groups split as the history first, then this call's rounds. -/
theorem optionalGroups_split (ms : List Msg) (r l : Nat) :
    let gs := optionalGroups ms r l
    gs = gs.filter (·.1 == 0) ++ gs.filter (·.1 != 0) ∧
    (∀ g ∈ gs.filter (·.1 == 0), g.1 = 0) ∧ (∀ g ∈ gs.filter (·.1 != 0), g.1 ≠ 0) := by
  refine ⟨?_, by simp, by simp⟩
  unfold optionalGroups
  have ht : ∀ l : List (List Msg), l.filter (fun _ => true) = l :=
    fun l => List.filter_eq_self.mpr (by simp)
  have hf : ∀ l : List (List Msg), l.filter (fun _ => false) = [] :=
    fun l => List.filter_eq_nil_iff.mpr (by simp)
  split <;> simp [List.filter_append, List.filter_map, Function.comp_def, ht, hf]

/-- DR-004.c12, restated for #81 (decided in #141): "when a round of this call does not fit
beside the newer rounds kept, the rounds stop there, and the session history in front of the
request still fills the room that is left, newest exchange first, for as long as exchanges fit.
What is kept is then a newest run of the history and a newest run of this call's rounds, with
the rounds older than the one that did not fit left out." What is sent is the mandatory messages
plus `hist.drop a ++ rounds.drop b`; against the target `_fit` keeps to, `t`: if a round was
dropped, the newest dropped round did not fit beside the rounds kept; and the newest dropped
history exchange, if any, did not fit beside everything kept. -/
@[dr_claim "DR-004.c12"]
theorem fit_history_fills (ms : List Msg) (req : Option Nat) (budget target : Nat)
    (out : List Msg) (h : fit ms req budget target = some out) :
    ∃ r l a b, resolveReq ms req = some r ∧ (userIdx ms).getLast? = some l ∧
      let system := sysOf ms
      let latest := if l != r then [ms[l]!] else []
      -- the refill target `_fit` keeps to (`EVICTION_REFILL_FRACTION` folded into `target`), or
      -- the whole budget when the mandatory messages alone are over that
      let t := if est (system ++ [ms[r]!] ++ latest) > target then budget else target
      let hist := (optionalGroups ms r l).filter (·.1 == 0)
      let rounds := (optionalGroups ms r l).filter (·.1 != 0)
      out = assemble system ms[r]! latest (hist.drop a ++ rounds.drop b) ∧
      (∀ x, (rounds.take b).getLast? = some x →
        est (assemble system ms[r]! latest (x :: rounds.drop b)) > t) ∧
      (∀ x, (hist.take a).getLast? = some x →
        est (assemble system ms[r]! latest (x :: (hist.drop a ++ rounds.drop b))) > t) := by
  unfold fit at h
  cases hr : resolveReq ms req with
  | none => simp [hr] at h
  | some r =>
    cases hl : (userIdx ms).getLast? with
    | none => simp [hr, hl] at h
    | some l =>
      simp only [hr, hl] at h
      generalize hL : (if l != r then [ms[l]!] else []) = latest at h
      by_cases hb : est (sysOf ms ++ [ms[r]!] ++ latest) > budget
      · simp only [hb, ↓reduceIte] at h; cases h
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h
        obtain ⟨hsplit, hh, hrr⟩ := optionalGroups_split ms r l
        obtain ⟨a, b, hk, h1, h2⟩ := keepFill_spec (sysOf ms) ms[r]! latest
          (if est (sysOf ms ++ [ms[r]!] ++ latest) > target then budget else target) _ _ hh hrr
        refine ⟨r, l, a, b, rfl, rfl, ?_⟩
        simp only [hL]
        refine ⟨?_, h1, h2⟩
        rw [← h, ← hk, ← hsplit]

/-- A follow-up request in a session: old history, the current request, then this turn's tool
rounds (one huge result, one small). -/
def followUp : List Msg :=
  [⟨.system, 1, "sys"⟩, ⟨.user, 3, "old question"⟩, ⟨.assistant, 3, "old answer"⟩,
   ⟨.user, 4, "current request"⟩,
   ⟨.assistant, 1, "call 1"⟩, ⟨.tool, 5000, "huge result"⟩,
   ⟨.assistant, 1, "call 2"⟩, ⟨.tool, 3, "small result"⟩]

/-- #10, fixed: told where the request is, fitting keeps the current request and the newest
round that fits; the old exchange in front is older than this call's rounds, so it is dropped
before them. -/
theorem follow_up_keeps_newest_round_before :
    (fitBefore followUp (some 3) 4000 3600).map (·.map (·.label)) =
      some ["sys", "current request", "call 2", "small result"] := by decide +kernel

/-- #81, decided in #141: the huge round stops the rounds, and the old exchange in front of the
request still fills the room that is left. -/
theorem follow_up_history_fills :
    (fit followUp (some 3) 4000 3600).map (·.map (·.label)) =
      some ["sys", "old question", "old answer", "current request", "call 2", "small result"] := by
  decide +kernel

/-- Without the index the first user message stays the anchor, but this turn's rounds after
the latest user message are no longer cut off. -/
theorem follow_up_without_index_keeps_newest_round :
    (fit followUp none 4000 3600).map (·.map (·.label)) =
      some ["sys", "old question", "current request", "call 2", "small result"] := by
  decide +kernel

end AutoSE.Context
