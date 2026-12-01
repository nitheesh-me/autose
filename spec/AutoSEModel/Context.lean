/-
Fitting a request into the context budget: `ContextBudget._fit` and `_assistant_groups`
(`src/logic/common/context.py`), on the first fit of a call (no cached `_window_start`).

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

/-- Keep the newest groups while they fit `target` (the `reversed(groups)` loop). -/
def keepNewest (head tail : List Msg) (target : Nat) : List (List Msg) → List (List Msg)
  | gs => (gs.reverse.foldl (fun (acc : List (List Msg) × Bool) g =>
      if acc.2 then acc
      else if est (head ++ (g :: acc.1).flatten ++ tail) > target then (acc.1, true)
      else (g :: acc.1, false)) ([], false)).1

/-- `_fit` (first call, `EVICTION_REFILL_FRACTION` folded into `target`). `none` is
`ContextBudgetError`. -/
@[py_mirror "logic.common.context.ContextBudget._fit"]
def fit (ms : List Msg) (budget target : Nat) : Option (List Msg) :=
  let system := match ms with | m :: _ => if m.role == .system then [m] else [] | [] => []
  let users := (List.range ms.length).filter (fun i => (ms[i]?.map (·.role)) == some .user)
  match users.head?, users.getLast? with
  | some r, some l =>
    let head := system ++ [ms[r]!]
    let tail := if l != r then [ms[l]!] else []
    if est (head ++ tail) > budget then none else
    let stop := if l != r then l else ms.length
    let gs := groups ((ms.take stop).drop (r + 1))
    let target := if est (head ++ tail) > target then budget else target
    some (head ++ (keepNewest head tail target gs).flatten ++ tail)
  | _, _ => none

/-- A follow-up request in a session: old history, the current request, then this turn's tool
rounds (one huge result, one small). -/
def followUp : List Msg :=
  [⟨.system, 1, "sys"⟩, ⟨.user, 3, "old question"⟩, ⟨.assistant, 3, "old answer"⟩,
   ⟨.user, 4, "current request"⟩,
   ⟨.assistant, 1, "call 1"⟩, ⟨.tool, 5000, "huge result"⟩,
   ⟨.assistant, 1, "call 2"⟩, ⟨.tool, 3, "small result"⟩]

/-- DR-010/DR-022: fitting drops "the oldest optional context" and pins "the request being
answered". With session history in front, the oldest user message is taken as the request, and
every message after the latest user message is outside the droppable window, so this turn's tool
rounds are all discarded, including one that fits, while the old exchange is kept. -/
@[dr_refutes "DR-010.drop-oldest-first"]
theorem follow_up_loses_current_rounds :
    (fit followUp 4000 3600).map (·.map (·.label)) =
      some ["sys", "old question", "old answer", "current request"] := by decide +kernel

/-- What the docstring describes: the current request and the newest round that fits. -/
theorem expected_keeps_small_round :
    est [⟨.system, 1, "sys"⟩, ⟨.user, 4, "current request"⟩,
         ⟨.assistant, 1, "call 2"⟩, ⟨.tool, 3, "small result"⟩] ≤ 4000 := by decide

end AutoSE.Context
