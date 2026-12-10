/-
A value paired with the number of steps it took to compute: the cost semantics for the
non-functional (performance) part of the model (`spec/NFR.md`).

The functional model says *what* a Python function returns. A `Costed` model also says how many
steps of an agreed kind (here: characters a regular-expression engine looks at) it takes to get
there, so that a statement like "the scan takes at most `c * |text| + d` steps" is a theorem about
the model, not a measurement. The kind of step is a modelling choice and is named wherever a
`Costed` function is defined; the constants are not seconds.

This is the writer monad over `(Nat, +, 0)`, the simplest form of the "tick" monads used for
cost analysis in proof assistants (Danielsson's `Thunk`, Isabelle's time functions; see
`spec/NFR.md` for references). Nothing here depends on Mathlib.
-/
namespace AutoSE.NFR

variable {α β : Type}

/-- A result and the steps spent computing it. -/
structure Costed (α : Type) where
  val : α
  cost : Nat

namespace Costed

instance : Monad Costed where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

/-- One step. -/
def tick : Costed Unit := ⟨(), 1⟩

/-- `x`, charged `n` more steps. -/
def charge (n : Nat) (x : Costed α) : Costed α := ⟨x.val, n + x.cost⟩

@[simp] theorem pure_val (a : α) : (pure a : Costed α).val = a := rfl
@[simp] theorem pure_cost (a : α) : (pure a : Costed α).cost = 0 := rfl
@[simp] theorem bind_val (x : Costed α) (f : α → Costed β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem bind_cost (x : Costed α) (f : α → Costed β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] theorem charge_val (n : Nat) (x : Costed α) : (charge n x).val = x.val := rfl
@[simp] theorem charge_cost (n : Nat) (x : Costed α) : (charge n x).cost = n + x.cost := rfl

end Costed

end AutoSE.NFR
