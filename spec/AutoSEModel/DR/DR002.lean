/-
DR-002: `src/logic/` Owns All Computation; `src/tui/` and `src/gui/` Are Thin Wrappers.

The rules that are facts about the source: which top-level package imports which, and whether a
frontend reaches a private name of `logic`. The tables are read from `src/` by
`tests/model/test_differential_pipeline.py::test_dr002_facts` (through `autose-model`'s
`dr_facts`).

Not stated here (out of scope in `spec/claims/DR-002.toml`): whether a given piece of code in a
frontend is "business logic", and the Adapter and Strategy patterns, which are design judgements
a table of imports cannot settle.
-/
import AutoSEModel.Trace

namespace AutoSE.DR.DR_002

/-- Every import from one of the three top-level packages into another, as `(from, to)`. -/
def packageEdges : List (String × String) := [("gui", "logic"), ("tui", "logic")]

/-- Reaches in `tui` or `gui` past `logic`'s public interface: an import of a `logic` name or
module that starts with `_` (dunders such as `__version__` excepted), or a private attribute
read on any object that is not the frontend's own (`self`, `cls`). None. -/
def privateReaches : List String := []

/-- "This is the only place decisions get made and work gets done; it must be fully usable with no
UI attached.": `logic` imports neither frontend, so it runs without one. -/
def usableWithoutUI : Prop := ∀ e ∈ packageEdges, e.1 ≠ "logic"

/-- "Neither may import from the other, and neither may bypass `logic/`'s public interface to
reach internal modules directly." -/
def frontendsIndependent : Prop :=
  ("tui", "gui") ∉ packageEdges ∧ ("gui", "tui") ∉ packageEdges ∧ privateReaches = []

/-- "Dependencies point one way only: `tui/` and `gui/` depend on `logic/`; `logic/` never
imports from `tui/` or `gui/`." -/
def oneWay : Prop := ∀ e ∈ packageEdges, e.1 ∈ ["tui", "gui"] ∧ e.2 = "logic"

/-- DR-002 decides that every dependency points from a frontend into `logic`, never back and
never sideways. -/
def spec : Prop := usableWithoutUI ∧ frontendsIndependent ∧ oneWay

/-- **DR-002.c1.** -/
@[dr_claim "DR-002.c1"]
theorem usable_without_ui : usableWithoutUI := by unfold usableWithoutUI; decide

/-- **DR-002.c2.** -/
@[dr_claim "DR-002.c2"]
theorem frontends_independent : frontendsIndependent := by
  unfold frontendsIndependent; decide

/-- **DR-002.c3.** -/
@[dr_claim "DR-002.c3"]
theorem one_way : oneWay := by unfold oneWay; decide

/-- **DR-002**, the headline. -/
@[dr_claim "DR-002"]
theorem holds : spec := ⟨usable_without_ui, frontends_independent, one_way⟩

end AutoSE.DR.DR_002
