/-
DR-059: A Window Nobody Chose Matches the Loaded Model, and a Chosen One Can Be Saved for the Workspace.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Context.Window
import AutoSEModel.Providers.OllamaLoaded

namespace AutoSE.DR.DR_059

/-- "the model is loaded, at a different window that is at least AutoSE's minimum usable and at most the model's maximum," (DR-059.c1) -/
def c1 : Prop := type_of% @AutoSE.Context.Window.match_changes_iff

/-- "Otherwise nothing changes: a model that is not loaded, a server that cannot be reached, or a window too small to work in keeps the window decided by DR-035." (DR-059.c2) -/
def c2 : Prop := type_of% @AutoSE.Context.Window.otherwise_nothing_changes

/-- "An explicit choice always wins. A window configured for the session's provider is passed to the session (`configured_window`) so it is never matched away, and it now also survives a model switch inside the session." (DR-059.c3) -/
def c3 : Prop := type_of% @AutoSE.Context.Window.configured_survives

/-- "Choosing the window already in use in the picker marks it as chosen without a reload or an event." (DR-059.c4) -/
def c4 : Prop := type_of% @AutoSE.Context.Window.choosing_current_is_quiet

/-- "A `.autose` directory or file that is a link is refused rather than written through" (DR-059.c5) -/
def c5 : Prop := type_of% @AutoSE.Context.Window.link_refused

/-- "The action is refused, like any window change, while the session is running a turn and for a runtime that serves a fixed window; and, since a configured window belongs to the configured provider, for a session switched to another provider" (DR-059.c6) -/
def c6 : Prop := type_of% @AutoSE.Context.Window.save_default_refusals

/-- "It refuses what it cannot vouch for (flow style, anchors and aliases, merge keys, tags, block scalars, several documents, tabs, quoted or duplicate keys), and its result is kept only if parsing it gives exactly what a load, update and dump would have written. Otherwise the file is rewritten with `safe_dump` as before" (DR-059.c7) -/
def c7 : Prop := type_of% @AutoSE.Context.Window.yaml_written_means_expected

/-- "Ollama implements it with `/api/ps` alone: one small request, no model call." (DR-059.c8) -/
def c8 : Prop := type_of% @AutoSE.Providers.OllamaLoaded.loaded_window_ps_alone

/-- "nobody chose the window: not in the picker this session, and not as `inference.context_limit`
in configuration;" (DR-059.c9) -/
def c9 : Prop := type_of% @AutoSE.Context.Window.match_changes_iff

/-- "the runtime serves the window a request asks for (DR-035);" (DR-059.c10) -/
def c10 : Prop := type_of% @AutoSE.Context.Window.match_changes_iff

/-- DR-059 decides: a window nobody chose follows the model as loaded, when that window is usable and
within the model's maximum, and otherwise nothing changes; an explicit choice always wins and
can be saved for the workspace, refused through a link, while a turn runs, for a fixed-window
runtime, or into YAML it cannot edit safely. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10

/-- **DR-059**, the headline. -/
@[dr_claim "DR-059"]
theorem holds : spec :=
  ⟨@AutoSE.Context.Window.match_changes_iff, @AutoSE.Context.Window.otherwise_nothing_changes, @AutoSE.Context.Window.configured_survives, @AutoSE.Context.Window.choosing_current_is_quiet, @AutoSE.Context.Window.link_refused, @AutoSE.Context.Window.save_default_refusals, @AutoSE.Context.Window.yaml_written_means_expected, @AutoSE.Providers.OllamaLoaded.loaded_window_ps_alone, @AutoSE.Context.Window.match_changes_iff, @AutoSE.Context.Window.match_changes_iff⟩

end AutoSE.DR.DR_059

