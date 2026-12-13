/-
DR-073: The Commands AutoSE Runs Do Not Inherit AutoSE's Own Settings.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Tools.Env
import AutoSEModel.DR.DR073Py

namespace AutoSE.DR.DR_073

/-- "**Every child AutoSE starts gets this process's environment with the `AUTOSE_` prefix removed.**" (DR-073.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Env.every_site_stripped

/-- "It is matched against the *uppercase* form of each name because `os.environ` is case-insensitive on Windows" (DR-073.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Env.uppercase_prefix_removed

/-- "**Every site, no exceptions.** Four places in `src/` start a child that does work:" (DR-073.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Env.every_site_no_exceptions

/-- "`_unbuffered_environment()` keeps its name and becomes `child_environment(unbuffered=True)`" (DR-073.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.Env.unbuffered_is_child_env

/-- "`run_git` keeps `GIT_OPTIONAL_LOCKS=0`, `GIT_PAGER=cat` and `GIT_TERMINAL_PROMPT=0`, set on top of the stripped copy." (DR-073.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Env.git_env

/-- "Only AutoSE's own namespace is removed, so a command's behaviour in every other respect is exactly what it was." (DR-073.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Env.only_autose_removed

/-- "One `subprocess` site, the Windows `taskkill` in `processes.py`, passes no `env=` and inherits." (DR-073.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.Env.taskkill_only_inherits

/-- "It now goes through `_open_browser` in `src/gui/cli.py`, which runs Python's own `webbrowser` module as a child" (DR-073.c901) -/
def c901 : Prop := type_of% @AutoSE.Tools.Env.browser_opened_stripped

/-- "`-I` keeps that child from importing a `webbrowser.py` from the directory AutoSE was started
in." (DR-073.c8) -/
def c8 : Prop := type_of% @open_browser_isolated

/-- DR-073 decides: every child AutoSE starts gets its environment without AutoSE's own
`AUTOSE_`-prefixed settings, matched in upper case, at every site that starts work (git keeping
its three hardening values on top), so a command behaves exactly as it would otherwise; the one
exception is Windows' `taskkill`. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c901 ∧ c8

/-- **DR-073**, the headline. -/
@[dr_claim "DR-073"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.Env.every_site_stripped, @AutoSE.Tools.Env.uppercase_prefix_removed, @AutoSE.Tools.Env.every_site_no_exceptions, @AutoSE.Tools.Env.unbuffered_is_child_env, @AutoSE.Tools.Env.git_env, @AutoSE.Tools.Env.only_autose_removed, @AutoSE.Tools.Env.taskkill_only_inherits, @AutoSE.Tools.Env.browser_opened_stripped, open_browser_isolated⟩

end AutoSE.DR.DR_073

