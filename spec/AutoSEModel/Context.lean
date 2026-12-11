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

/-- DR-004 (amended for #10): fitting drops the oldest optional context first. What is sent is
the mandatory messages plus a contiguous newest run of the optional groups, which are in
transcript order with the projected history first, so history goes before this call's rounds. -/
@[dr_claim "DR-004.c12"]
theorem fit_drops_oldest_first (ms : List Msg) (req : Option Nat) (budget target : Nat)
    (out : List Msg) (h : fit ms req budget target = some out) :
    ∃ r l m, resolveReq ms req = some r ∧ (userIdx ms).getLast? = some l ∧
      out = assemble (sysOf ms) ms[r]! (if l != r then [ms[l]!] else [])
        ((optionalGroups ms r l).drop m) := by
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
        obtain ⟨m, hm⟩ := keepNewest_suffix (sysOf ms) ms[r]! latest
          (if est (sysOf ms ++ [ms[r]!] ++ latest) > target then budget else target)
          (optionalGroups ms r l)
        exact ⟨r, l, m, rfl, rfl, by rw [hL, ← h, hm]⟩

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
theorem follow_up_keeps_newest_round :
    (fit followUp (some 3) 4000 3600).map (·.map (·.label)) =
      some ["sys", "current request", "call 2", "small result"] := by decide +kernel

/-- Without the index the first user message stays the anchor, but this turn's rounds after
the latest user message are no longer cut off. -/
theorem follow_up_without_index_keeps_newest_round :
    (fit followUp none 4000 3600).map (·.map (·.label)) =
      some ["sys", "old question", "current request", "call 2", "small result"] := by
  decide +kernel

end AutoSE.Context
