/- A fixture for tests/test_correspondence.py: never built. -/
namespace Fixture

/-- The `Budget` dataclass.
py_state tests.support.correspondence.sample.Budget: used=spent -/
structure BudgetSt where
  limit : Nat
  /-- what has gone: `used`. -/
  spent : Nat := 0
  a b : Bool
  deriving Repr

structure Counter where
  count : Nat
  deriving Repr

@[py_mirror "tests.support.correspondence.sample.clamp"]
def clamp (x lo : Nat) {hi : Nat}
    (extra : Bool) : Nat :=
  if x < lo then lo else min x hi

@[dr_claim "DR-000.c1"]
theorem clamp_low : clamp 0 1 (hi := 2) true = 1 := by decide

theorem clamp_was_wrong_before : True := trivial

end Fixture
