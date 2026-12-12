/-
DR-065: Count Installs in the Installers, Not in AutoSE.

The one rule about this repository's code is that AutoSE itself counts nothing: the counting is
the installers', which live with the website, not in `src/`. That rule is stated as a fact about
the source, checked by `tests/model/test_differential_pipeline.py::test_autose_counts_nothing`
through `autose-model`'s `dr_facts`. The check is a search of `src/` for the counter's two names
(`install-counter`, `AUTOSE_NO_COUNT`), not a proof that no request AutoSE makes counts anything;
what AutoSE contacts at all is its providers and the web tools (DR-006, DR-023).

Not about this code (out of scope in `spec/claims/DR-065.toml`): what the installers send and
when (`install.sh`, `install.ps1` are not in this repository), and the maintainers' handling of
the numbers.
-/
import AutoSEModel.Trace

namespace AutoSE.DR.DR_065

/-- Places under `src/` that mention the counter: the `install-counter` release or
`AUTOSE_NO_COUNT`. None. -/
def counterMentions : List String := []

/-- "**The installers count, AutoSE does not.**" -/
def autoseDoesNotCount : Prop := counterMentions = []

/-- DR-065 decides that installs are counted by the installers alone, so AutoSE itself sends
nothing that counts. -/
def spec : Prop := autoseDoesNotCount

/-- **DR-065.c1.** Nothing under `src/` counts. -/
@[dr_claim "DR-065.c1"]
theorem autose_does_not_count : autoseDoesNotCount := rfl

/-- **DR-065**, the headline. -/
@[dr_claim "DR-065"]
theorem holds : spec := autose_does_not_count

end AutoSE.DR.DR_065
