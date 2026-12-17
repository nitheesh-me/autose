/-
DR-013: The Desktop GUI Is the Only Edition Differentiator.

Superseded by DR-032 (the web dashboard ships in both editions; Pro adds the knowledge layer and,
until DR-054, forge). The rule as written, the GUI only in Pro (`guiProOnly`), is stated beside
DR-032's (`guiInBothEditions`), and `superseded_by_DR_032` proves they cannot both hold of this
tree. What DR-013 still decides is that `src/logic/` and `src/tui/` carry no edition switch: the
headline.

Facts read from the source by `tests/model/test_differential_pipeline.py::test_dr013_facts`.
Not about code: "a future capability-tiering decision must supersede this DR" (DR-013.c2), a rule
for how decisions are made.
-/
import AutoSEModel.Trace

namespace AutoSE.DR.DR_013

/-- Identifiers under `src/` naming an edition (`edition`, `pro` as a word of a name, or an
`AUTOSE_EDITION` string outside docstrings). None. -/
def editionFlags : List String := []

/-- Whether this tree, the public one, ships `src/gui/`. -/
def guiInPublicTree : Bool := true

/-- "the **only** edition differentiator is the desktop GUI: `src/gui/` ships in the Pro edition
only." (as written) -/
def guiProOnly : Prop := guiInPublicTree = false

/-- DR-032, its successor: "Everything else, unchanged: … and **the web dashboard**, concurrent
sessions included" ships in both editions. -/
def guiInBothEditions : Prop := guiInPublicTree = true

/-- "Because `src/logic/` and `src/tui/` are edition-agnostic by construction (per DR-002),
packaging the two editions is a build-time inclusion/exclusion of the `src/gui` adapter against
one shared codebase" -/
def editionAgnostic : Prop := editionFlags = []

/-- DR-013, as superseded by DR-032, still decides that the shared code has no edition switch. -/
def spec : Prop := editionAgnostic

theorem superseded_by_DR_032 : ¬ (guiProOnly ∧ guiInBothEditions) := by
  rintro ⟨h1, h2⟩; unfold guiProOnly at h1; unfold guiInBothEditions at h2; rw [h1] at h2; cases h2

/-- **DR-013.c3.** No edition switch in `src/`. -/
@[dr_claim "DR-013.c3"]
theorem edition_agnostic : editionAgnostic := rfl

/-- **DR-013**, the headline, as superseded by DR-032. -/
@[dr_claim "DR-013"]
theorem holds : spec := edition_agnostic

end AutoSE.DR.DR_013
