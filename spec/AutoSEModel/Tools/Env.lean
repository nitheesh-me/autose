/-
The environment AutoSE gives the programs it starts (`src/logic/common/environment.py`,
DR-073).

`os.environ` is a list of name/value pairs; `str.upper` is an oracle (`upper`), because Python's
is Unicode-aware. Where children are started is a fact table (`sites`) that
`tests/model/test_differential_tools.py` recomputes from the source.
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.Env

abbrev Env := List (String × String)

def get (e : Env) (k : String) : Option String := (e.find? (·.1 == k)).map (·.2)

/-- `environment[k] = v` on a dict. -/
def setKey (e : Env) (k v : String) : Env :=
  if e.any (·.1 == k) then e.map (fun kv => if kv.1 == k then (k, v) else kv) else e ++ [(k, v)]

/-- `AUTOSE_PREFIX`. -/
def autosePrefix : String := "AUTOSE_"

def isAutose (upper : String → String) (name : String) : Bool := (upper name).startsWith autosePrefix

@[py_mirror "logic.common.environment.child_environment"]
def childEnv (upper : String → String) (env : Env) (unbuffered : Bool) : Env :=
  let kept := env.filter (fun kv => !isAutose upper kv.1)
  if unbuffered then setKey kept "PYTHONUNBUFFERED" "1" else kept

/-- `processes._unbuffered_environment`. -/
@[py_mirror "logic.common.processes._unbuffered_environment"]
def unbufferedEnv (upper : String → String) (env : Env) : Env := childEnv upper env true

/-- `path.split(os.pathsep)`, on `:`. -/
def splitColonAux : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | c :: cs, cur => if c = ':' then String.ofList cur.reverse :: splitColonAux cs [] else splitColonAux cs (c :: cur)

def splitColon (s : String) : List String := splitColonAux s.toList []

/-- `repository._outside_path`, joined again: the absolute entries of `PATH` not inside the
workspace (`inside`, the realpath check, is an input). -/
@[py_mirror "logic.common.repository._outside_path"]
def keptPath (inside : String → Bool) (path : String) : String :=
  ":".intercalate ((splitColon path).filter (fun e => e.startsWith "/" && !inside e))

/-- `PATH` replaced by `keptPath` when it is set. -/
def pathStep (inside : String → Bool) (e : Env) : Env :=
  if e.any (·.1 == "PATH") then setKey e "PATH" (keptPath inside ((get e "PATH").getD "")) else e

/-- The environment `run_git` passes: the three hardening values, then no system and no global
git config (`GIT_CONFIG_GLOBAL`, `HOME` and `XDG_CONFIG_HOME` are `os.devnull`, `/dev/null` where
this runs; DR-025.c911), no fetch on demand, and a `PATH` with nothing in the workspace. -/
@[py_mirror "logic.common.repository.run_git" "logic.common.repository._git_environment"]
def gitEnv (upper : String → String) (env : Env) (inside : String → Bool := fun _ => false) : Env :=
  pathStep inside (setKey (setKey (setKey (setKey (setKey (setKey (setKey (setKey
    (childEnv upper env false)
    "GIT_OPTIONAL_LOCKS" "0") "GIT_PAGER" "cat") "GIT_TERMINAL_PROMPT" "0")
    "GIT_CONFIG_NOSYSTEM" "1") "GIT_CONFIG_GLOBAL" "/dev/null") "HOME" "/dev/null")
    "XDG_CONFIG_HOME" "/dev/null") "GIT_NO_LAZY_FETCH" "1")

/-! ## Where children start -/

inductive EnvArg where
  /-- `env=child_environment()`. -/
  | stripped
  /-- `env=_unbuffered_environment()`. -/
  | strippedUnbuffered
  /-- `env=environment`, built from `child_environment()` in `run_git` (`_git_environment`). -/
  | strippedGit
  /-- `env=_reading_environment()`: `child_environment()` with no trace output and no global
  config, for `_read_carried`'s config reads (DR-025.c911). -/
  | strippedReading
  /-- No `env=`: the child inherits `os.environ` whole. -/
  | inherited
  deriving DecidableEq, Repr

structure Site where
  /-- The enclosing function, as a qualified name under `src/`. -/
  function : String
  /-- The call that starts the child. -/
  call : String
  env : EnvArg
  deriving DecidableEq, Repr

/-- Every call in `src/` that starts a child process. -/
@[py_mirror "logic.common.tools.shell.run_command" "logic.common.processes.BackgroundProcess.launch"
  "logic.automation.run_watch_command" "gui.cli._open_browser"]
def sites : List Site :=
  [ ⟨"logic.automation.run_watch_command", "subprocess.run", .stripped⟩,
    ⟨"logic.common.processes.BackgroundProcess.launch", "subprocess.Popen", .strippedUnbuffered⟩,
    ⟨"logic.common.processes.BackgroundProcess.launch", "subprocess.Popen", .strippedUnbuffered⟩,
    ⟨"logic.common.processes.BackgroundProcess._signal_windows", "subprocess.run", .inherited⟩,
    ⟨"logic.common.repository._invoke", "subprocess.run", .strippedGit⟩,
    ⟨"logic.common.repository._read_carried", "subprocess.run", .strippedReading⟩,
    ⟨"logic.common.sandbox._has_overlays", "subprocess.run", .stripped⟩,
    ⟨"logic.common.sandbox._probe", "subprocess.run", .stripped⟩,
    ⟨"logic.common.tools.filesystem._match_in_child", "subprocess.Popen", .stripped⟩,
    ⟨"logic.common.tools.shell.run_command", "subprocess.run", .stripped⟩,
    ⟨"gui.cli._open_browser", "subprocess.run", .stripped⟩ ]

/-- The table before GHSA-h38m-xqhp-7jx9: `serve` opened the browser with `webbrowser.open`. -/
def sitesBefore : List Site :=
  (sites.filter (·.function != "gui.cli._open_browser")) ++
    [⟨"gui.cli.serve", "webbrowser.open", .inherited⟩]

/-- DR-073.c7's one stated exception. -/
def taskkill : String := "logic.common.processes.BackgroundProcess._signal_windows"

/-! ## Claims -/

/-- Before GHSA-h38m-xqhp-7jx9 (untagged since the fix): `gui.cli.serve` opened the dashboard
with `webbrowser.open`, which starts the browser (or `$BROWSER`) with AutoSE's whole
environment, `AUTOSE_API_KEY` included. -/
theorem browser_inherits_before :
    ∃ s ∈ sitesBefore, s.function ≠ taskkill ∧ s.env = .inherited := by
  exact ⟨⟨"gui.cli.serve", "webbrowser.open", .inherited⟩, by decide, by decide, rfl⟩

/-- DR-073: every child AutoSE starts gets the environment with the `AUTOSE_` prefix removed, at
every site, `taskkill` the one named exception. The browser is now opened by `_open_browser`,
which runs Python's `webbrowser` as a child with `env=child_environment()`. -/
@[dr_claim "DR-073.c1"]
theorem every_site_stripped : ∀ s ∈ sites, s.function ≠ taskkill → s.env ≠ .inherited := by
  decide

/-- DR-073.c901 (the GHSA-h38m-xqhp-7jx9 amendment): the browser is opened by `_open_browser`, a
`subprocess.run` with `env=child_environment()`, and `webbrowser.open` is no longer called. -/
@[dr_claim "DR-073.c901"]
theorem browser_opened_stripped :
    ⟨"gui.cli._open_browser", "subprocess.run", .stripped⟩ ∈ sites ∧
    sites.all (·.call != "webbrowser.open") = true := by decide

/-- DR-073: "Every site, no exceptions" (but `taskkill`): the same table, read as the list of
sites, includes the browser's. -/
@[dr_claim "DR-073.c3"]
theorem every_site_no_exceptions :
    (∀ s ∈ sites, s.function ≠ taskkill → s.env ≠ .inherited) ∧
    sites.any (·.function == "gui.cli._open_browser") = true := ⟨every_site_stripped, by decide⟩

theorem mem_setKey {e : Env} {k v : String} {kv : String × String} (h : kv ∈ setKey e k v) :
    kv ∈ e ∨ kv = (k, v) := by
  unfold setKey at h
  split at h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    split
    · right; rename_i hk; simp at hk; rfl
    · left; exact hx
  · simp at h; exact h

/-- DR-073: a name whose uppercase form starts with `AUTOSE_` is not passed on (so
`autose_model` is removed as well as `AUTOSE_MODEL`). -/
@[dr_claim "DR-073.c2"]
theorem uppercase_prefix_removed (upper : String → String) (env : Env) (b : Bool)
    (name : String) (h : isAutose upper name = true) (hp : name ≠ "PYTHONUNBUFFERED") :
    ∀ kv ∈ childEnv upper env b, kv.1 ≠ name := by
  intro kv hkv heq
  unfold childEnv at hkv
  have hin : kv ∈ env.filter (fun kv => !isAutose upper kv.1) := by
    cases b with
    | false => exact hkv
    | true =>
      rcases mem_setKey hkv with hm | hm
      · exact hm
      · subst hm; exact absurd heq.symm hp
  have := (List.mem_filter.mp hin).2
  rw [heq, h] at this
  simp at this

example : isAutose String.toUpper "autose_model" = true := by decide +kernel

/-- DR-073: nothing else is touched: every other name is passed on with its value, and nothing
is added but `PYTHONUNBUFFERED=1` when asked for. -/
@[dr_claim "DR-073.c6"]
theorem only_autose_removed (upper : String → String) (env : Env) (b : Bool) :
    (∀ kv ∈ env, isAutose upper kv.1 = false → kv.1 ≠ "PYTHONUNBUFFERED" →
      kv ∈ childEnv upper env b) ∧
    (∀ kv ∈ childEnv upper env b, kv ∈ env ∨ (b = true ∧ kv = ("PYTHONUNBUFFERED", "1"))) := by
  refine ⟨?_, ?_⟩
  · intro kv hkv hn hp
    have hf : kv ∈ env.filter (fun kv => !isAutose upper kv.1) := List.mem_filter.mpr ⟨hkv, by simp [hn]⟩
    unfold childEnv
    cases b with
    | false => exact hf
    | true =>
      simp only [ite_true]
      unfold setKey
      split
      · apply List.mem_map.mpr
        refine ⟨kv, hf, ?_⟩
        have : (kv.1 == "PYTHONUNBUFFERED") = false := by simpa using hp
        simp [this]
      · exact List.mem_append_left _ hf
  · intro kv hkv
    unfold childEnv at hkv
    cases b with
    | false => left; exact (List.mem_filter.mp hkv).1
    | true =>
      rcases mem_setKey hkv with hm | hm
      · left; exact (List.mem_filter.mp hm).1
      · right; exact ⟨rfl, hm⟩

def replace (k v : String) (kv : String × String) : String × String :=
  if kv.1 == k then (k, v) else kv

theorem get_map_replace (k v : String) (e : Env) (h : e.any (·.1 == k) = true) :
    get (e.map (replace k v)) k = some v := by
  induction e with
  | nil => simp at h
  | cons x t key =>
    unfold get
    rw [List.map_cons, List.find?_cons]
    by_cases hx : x.1 = k
    · simp [replace, hx]
    · have hr : replace k v x = x := by simp [replace, hx]
      have hxk : (x.1 == k) = false := by simpa using hx
      rw [hr, hxk]
      have ht : t.any (·.1 == k) = true := by simpa [hx] using h
      exact key ht

theorem get_map_replace_ne (k k' v : String) (hne : k' ≠ k) : ∀ e : Env,
    get (e.map (replace k v)) k' = get e k'
  | [] => rfl
  | x :: t => by
    have ih := get_map_replace_ne k k' v hne t
    unfold get at ih ⊢
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases hx : x.1 = k
    · have h1 : ((k, v).1 == k') = false := by simp; exact Ne.symm hne
      have h2 : (x.1 == k') = false := by simp [hx]; exact Ne.symm hne
      have hr : replace k v x = (k, v) := by simp [replace, hx]
      rw [hr, h1, h2]; exact ih
    · have hr : replace k v x = x := by simp [replace, hx]
      rw [hr]; split
      · rfl
      · exact ih

theorem get_append_none (e : Env) (k v : String) (h : get e k = none) :
    get (e ++ [(k, v)]) k = some v := by
  unfold get at h ⊢
  rw [List.find?_append]
  have : e.find? (·.1 == k) = none := by simpa using h
  rw [this]; simp

theorem setKey_eq (e : Env) (k v : String) :
    setKey e k v = if e.any (·.1 == k) then e.map (replace k v) else e ++ [(k, v)] := rfl

theorem get_setKey (e : Env) (k v : String) : get (setKey e k v) k = some v := by
  rw [setKey_eq]
  split
  · exact get_map_replace k v e (by assumption)
  · rename_i h
    apply get_append_none
    simp only [Bool.not_eq_true, List.any_eq_false] at h
    simp only [get, Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx hk; rw [h x hx] at hk; exact Bool.false_ne_true hk

theorem get_setKey_ne (e : Env) (k k' v : String) (h : k' ≠ k) :
    get (setKey e k v) k' = get e k' := by
  rw [setKey_eq]
  split
  · exact get_map_replace_ne k k' v h e
  · simp [get, List.find?_append]; cases e.find? (·.1 == k') <;> simp [Ne.symm h]

/-- DR-073: `_unbuffered_environment()` is `child_environment(unbuffered=True)`: stripped, and
with `PYTHONUNBUFFERED=1`. -/
@[dr_claim "DR-073.c4"]
theorem unbuffered_is_child_env (upper : String → String) (env : Env) :
    unbufferedEnv upper env = childEnv upper env true ∧
      get (unbufferedEnv upper env) "PYTHONUNBUFFERED" = some "1" :=
  ⟨rfl, get_setKey _ _ _⟩

theorem get_pathStep_ne (inside : String → Bool) (e : Env) (k : String) (h : k ≠ "PATH") :
    get (pathStep inside e) k = get e k := by
  unfold pathStep
  split
  · exact get_setKey_ne _ _ _ _ h
  · rfl

theorem mem_pathStep {inside : String → Bool} {e : Env} {kv : String × String}
    (h : kv ∈ pathStep inside e) : kv ∈ e ∨ kv.1 = "PATH" := by
  unfold pathStep at h
  split at h
  · rcases mem_setKey h with h | h
    · exact Or.inl h
    · right; subst h; rfl
  · exact Or.inl h

/-- DR-073: `run_git` sets the three `GIT_*` values on top of the stripped copy (and, since
DR-025.c911, the four that keep git from reading any system or global config, and `PATH` with
the workspace's folders removed). -/
@[dr_claim "DR-073.c5"]
theorem git_env (upper : String → String) (env : Env) (inside : String → Bool := fun _ => false) :
    get (gitEnv upper env inside) "GIT_OPTIONAL_LOCKS" = some "0" ∧
      get (gitEnv upper env inside) "GIT_PAGER" = some "cat" ∧
      get (gitEnv upper env inside) "GIT_TERMINAL_PROMPT" = some "0" ∧
      ∀ kv ∈ gitEnv upper env inside, kv ∈ childEnv upper env false ∨
        kv.1 ∈ ["GIT_OPTIONAL_LOCKS", "GIT_PAGER", "GIT_TERMINAL_PROMPT", "GIT_CONFIG_NOSYSTEM",
          "GIT_CONFIG_GLOBAL", "HOME", "XDG_CONFIG_HOME", "GIT_NO_LAZY_FETCH", "PATH"] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gitEnv
    rw [get_pathStep_ne _ _ _ (by decide)]
    rw [get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide),
      get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide),
      get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide), get_setKey]
  · unfold gitEnv
    rw [get_pathStep_ne _ _ _ (by decide)]
    rw [get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide),
      get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide),
      get_setKey_ne _ _ _ _ (by decide), get_setKey]
  · unfold gitEnv
    rw [get_pathStep_ne _ _ _ (by decide)]
    rw [get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide),
      get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide), get_setKey]
  · intro kv hkv
    unfold gitEnv at hkv
    rcases mem_pathStep hkv with hkv | hkv
    rotate_left
    · right; simp [hkv]
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    rcases mem_setKey hkv with hkv | hkv
    rotate_left
    · right; subst hkv; simp
    exact Or.inl hkv

/-- DR-025.c911: git reads no system and no global config file from `run_git`'s calls. -/
theorem git_env_no_outside_config (upper : String → String) (env : Env)
    (inside : String → Bool := fun _ => false) :
    get (gitEnv upper env inside) "GIT_CONFIG_NOSYSTEM" = some "1" ∧
      get (gitEnv upper env inside) "GIT_CONFIG_GLOBAL" = some "/dev/null" := by
  refine ⟨?_, ?_⟩ <;> unfold gitEnv <;> rw [get_pathStep_ne _ _ _ (by decide)]
  · rw [get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide),
      get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide), get_setKey]
  · rw [get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide),
      get_setKey_ne _ _ _ _ (by decide), get_setKey]

/-- DR-025.c911: for a git that ignores `GIT_CONFIG_GLOBAL`, `HOME` and `XDG_CONFIG_HOME` name the
null device too. -/
theorem git_env_home (upper : String → String) (env : Env)
    (inside : String → Bool := fun _ => false) :
    get (gitEnv upper env inside) "HOME" = some "/dev/null" ∧
      get (gitEnv upper env inside) "XDG_CONFIG_HOME" = some "/dev/null" := by
  refine ⟨?_, ?_⟩ <;> unfold gitEnv <;> rw [get_pathStep_ne _ _ _ (by decide)]
  · rw [get_setKey_ne _ _ _ _ (by decide), get_setKey_ne _ _ _ _ (by decide), get_setKey]
  · rw [get_setKey_ne _ _ _ _ (by decide), get_setKey]

/-- DR-025.c911: a partial clone fetches nothing on demand from these calls. -/
theorem git_env_no_lazy_fetch (upper : String → String) (env : Env)
    (inside : String → Bool := fun _ => false) :
    get (gitEnv upper env inside) "GIT_NO_LAZY_FETCH" = some "1" := by
  unfold gitEnv; rw [get_pathStep_ne _ _ _ (by decide), get_setKey]

/-- DR-025.c911: every `PATH` entry git is given is absolute and not in the workspace. -/
theorem kept_path_outside (inside : String → Bool) (path : String) :
    ∀ e ∈ (splitColon path).filter (fun e => e.startsWith "/" && !inside e),
      e.startsWith "/" = true ∧ inside e = false := by
  intro e he
  have := (List.mem_filter.mp he).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this

/-! ## Claims over the sites table -/

/-- DR-073: exactly one site starts a child with no `env=`, so it inherits AutoSE's whole
environment: the Windows `taskkill` in `processes.py`. -/
@[dr_claim "DR-073.c7"]
theorem taskkill_only_inherits :
    sites.filter (·.env == .inherited) = [⟨taskkill, "subprocess.run", .inherited⟩] := by
  decide

/-- DR-064: background commands (the two `Popen` calls in `BackgroundProcess.launch`, POSIX and
Windows) get `_unbuffered_environment()`, which holds `PYTHONUNBUFFERED=1`. That a Python child
then writes each line when it prints it is Python's documented meaning of the variable; the model
covers AutoSE's half, that the variable is set. -/
@[dr_claim "DR-064.c3"]
theorem background_unbuffered (upper : String → String) (env : Env) :
    (∀ s ∈ sites, s.function = "logic.common.processes.BackgroundProcess.launch" →
      s.env = .strippedUnbuffered) ∧
    (sites.filter (·.function == "logic.common.processes.BackgroundProcess.launch")).length = 2 ∧
    get (unbufferedEnv upper env) "PYTHONUNBUFFERED" = some "1" :=
  ⟨by decide, by decide, get_setKey _ _ _⟩

/-- DR-025: every git subcommand goes through `run_git`'s `_invoke` (the one site whose
environment is `run_git`'s; `_read_carried` only reads a config file, in its own environment),
and that environment holds `GIT_OPTIONAL_LOCKS=0`, `GIT_PAGER=cat` and `GIT_TERMINAL_PROMPT=0`.
What git does with them is git's documented behaviour; the model covers AutoSE's half, that they
are set on every call. -/
@[dr_claim "DR-025.c7"]
theorem git_hardened_every_call (upper : String → String) (env : Env) :
    sites.filter (·.env == .strippedGit) =
      [⟨"logic.common.repository._invoke", "subprocess.run", .strippedGit⟩] ∧
    get (gitEnv upper env) "GIT_OPTIONAL_LOCKS" = some "0" ∧
    get (gitEnv upper env) "GIT_PAGER" = some "cat" ∧
    get (gitEnv upper env) "GIT_TERMINAL_PROMPT" = some "0" :=
  let h := git_env upper env
  ⟨by decide, h.1, h.2.1, h.2.2.1⟩

end AutoSE.Tools.Env
