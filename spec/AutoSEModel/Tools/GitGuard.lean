/-
The git tools run no program a repository's config names (DR-025, amended).

`git_status`, `git_diff` and `git_log` run without approval. A repository's `.git/config` names
programs git runs (`core.fsmonitor`, `diff.external`, a textconv driver, hooks), so a config the
agent wrote would run a command nobody approved. Two ends close it: `write_file` and `edit_file`
refuse git's own folder (`Workspace.git_refusal`), and `run_git` switches those programs off on
every call (`_harden`).

Modelled: the argument list `_harden` builds, and the `.git`-part check on the path relative to
the workspace (case is folded in Python; here names are compared as given, and the folder a
`.git` file or link leads to is not modelled).

DR-025.c911 (GHSA-hm4q-8m75-7h35) adds where git's config comes from: the files git reads are
an allowlist, AutoSE's own command line and config files outside the workspace or in git's own
folder there. git's own rules (which files it reads under which variables, which folder it takes
as a repository) are stated as definitions, from git's documentation and source
(`setup.c: is_git_directory`), with the version differences the review found (`GIT_CONFIG_GLOBAL`
since 2.32, `safe.bareRepository` since 2.38) as inputs. Which files git lists as read
(`--show-origin --includes`) is an input too: `run_git` checks that list, it does not compute it.
-/
import AutoSEModel.Trace
import AutoSEModel.Tools.Env

namespace AutoSE.Tools.GitGuard

/-- The first three pins of `_NO_PROGRAMS` (DR-025.c912). -/
def programPins : List String :=
  ["-c", "core.fsmonitor=", "-c", "core.hooksPath=/dev/null", "-c", "diff.external="]

/-- The rest (DR-025.c911): no bare repository found by discovery, no signature check, no
signing program, and no git started inside a submodule. -/
def discoveryAndSigningPins : List String :=
  ["-c", "safe.bareRepository=explicit", "-c", "log.showSignature=false",
   "-c", "gpg.program=", "-c", "gpg.x509.program=", "-c", "gpg.ssh.program=",
   "-c", "diff.submodule=short", "-c", "status.submoduleSummary=false"]

/-- `_NO_PROGRAMS`. -/
def noPrograms : List String := programPins ++ discoveryAndSigningPins

/-- `_DIFFING`. -/
def diffing : List String := ["diff", "log", "show"]

/-- `_SIGNED`. -/
def signed : List String := ["log", "show"]

/-- `_SUBMODULES`. -/
def submodules : List String := ["status", "diff"]

/-- The switches that follow subcommand `s`. -/
def switchesFor (s : String) : List String :=
  (if s ∈ diffing then ["--no-ext-diff", "--no-textconv"] else []) ++
  (if s ∈ signed then ["--no-show-signature"] else []) ++
  (if s ∈ submodules then ["--ignore-submodules=dirty"] else [])

/-- Insert the switches right after the first argument that is not an option. -/
def insertAfterSub : List String → List String
  | [] => []
  | a :: rest =>
    if a.startsWith "-" then a :: insertAfterSub rest
    else a :: (switchesFor a ++ rest)

/-- `_harden`. -/
@[py_mirror "logic.common.repository._harden"]
def harden (args : List String) : List String := noPrograms ++ insertAfterSub args

/-- The subcommand `insertAfterSub` finds: the first argument that is not an option. -/
def subOf : List String → Option String
  | [] => none
  | a :: rest => if a.startsWith "-" then subOf rest else some a

/-- After the subcommand, its switches come next. -/
theorem switches_follow (args : List String) (s : String) (hs : subOf args = some s) :
    ∃ pre post, insertAfterSub args = pre ++ s :: (switchesFor s ++ post) := by
  induction args with
  | nil => simp [subOf] at hs
  | cons a rest ih =>
    by_cases ha : a.startsWith "-" = true
    · simp only [subOf, ha, ↓reduceIte] at hs
      obtain ⟨pre, post, h⟩ := ih hs
      exact ⟨a :: pre, post, by simp [insertAfterSub, ha, h]⟩
    · simp only [subOf, ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨[], rest, by simp [insertAfterSub, ha]⟩

/-- After a diffing subcommand, the two switches come next. -/
theorem switches_follow_diffing (args : List String) (s : String) (hs : subOf args = some s)
    (hd : s ∈ diffing) :
    ∃ pre post, insertAfterSub args = pre ++ s :: "--no-ext-diff" :: "--no-textconv" :: post := by
  obtain ⟨pre, post, h⟩ := switches_follow args s hs
  refine ⟨pre, ((if s ∈ signed then ["--no-show-signature"] else []) ++
    (if s ∈ submodules then ["--ignore-submodules=dirty"] else [])) ++ post, ?_⟩
  rw [h]; simp [switchesFor, hd]

/-- `Workspace.git_refusal`'s part check: a path (as its parts under the workspace) with a `.git`
part is refused. -/
@[py_mirror "logic.common.workspace.Workspace.git_refusal"]
def gitRefused (parts : List String) : Bool := parts.any (· == ".git")

/-- **DR-025.c912.** Every git call AutoSE makes starts by switching off `core.fsmonitor`, hooks
and `diff.external`, a diffing subcommand also gets `--no-ext-diff --no-textconv`, and the edit
tools refuse any path with a `.git` part: `.git/config`, `.git/hooks/…`, a nested repository's. -/
@[dr_claim "DR-025.c912"]
theorem git_runs_no_configured_program :
    (∀ args, (harden args).take 6 = programPins) ∧
    (∀ args s, subOf args = some s → s ∈ diffing →
      ∃ pre post, harden args = noPrograms ++ pre ++ s :: "--no-ext-diff" :: "--no-textconv" :: post) ∧
    (∀ pre post : List String, gitRefused (pre ++ ".git" :: post) = true) := by
  refine ⟨fun args => ?_, fun args s hs hd => ?_, fun pre post => ?_⟩
  · simp [harden, noPrograms, programPins]
  · obtain ⟨pre, post, h⟩ := switches_follow_diffing args s hs hd
    exact ⟨pre, post, by simp [harden, h]⟩
  · simp [gitRefused]

/-- The cases `tests/test_git_config_guard.py::test_harden_matches_the_model` checks. -/
theorem harden_examples :
    harden ["status", "--porcelain"] =
      noPrograms ++ ["status", "--ignore-submodules=dirty", "--porcelain"] ∧
    harden ["--literal-pathspecs", "diff", "--", "."] =
      noPrograms ++ ["--literal-pathspecs", "diff", "--no-ext-diff", "--no-textconv",
        "--ignore-submodules=dirty", "--", "."] ∧
    harden ["--literal-pathspecs", "log", "-n", "5"] =
      noPrograms ++ ["--literal-pathspecs", "log", "--no-ext-diff", "--no-textconv",
        "--no-show-signature", "-n", "5"] ∧
    harden ["rev-parse", "--show-prefix"] = noPrograms ++ ["rev-parse", "--show-prefix"] := by
  decide +kernel

/-- `git_folder_refused`: the paths the test writes to. -/
theorem git_folder_refused :
    gitRefused [".git", "config"] = true ∧ gitRefused ["sub", ".git", "config"] = true ∧
    gitRefused [".git", "hooks", "pre-commit"] = true ∧ gitRefused ["notes", ".gitignore"] = false := by
  decide

/-! ## Where git's config comes from (DR-025.c911) -/

/-- Where a config file is, for the edit tools. -/
inductive Place where
  /-- In git's own folder in the workspace (`git_refusal` refuses it). -/
  | gitFolder
  /-- Anywhere else in the workspace: the edit tools write it. -/
  | workspace
  /-- Outside the workspace, where the edit tools cannot write. -/
  | outside
  deriving DecidableEq, Repr

/-- What git reads: a config file, or AutoSE's own command line. -/
inductive Source where
  | file (place : Place)
  | commandLine
  deriving DecidableEq, Repr

/-- git's test for a folder it opens as a repository (`setup.c: is_git_directory`), on the top
folder's entries: `HEAD`, and `objects` (or `GIT_OBJECT_DIRECTORY`) and `refs` either here or in
the folder `commondir` names. Discovery takes it only when there is no `.git`. -/
def gitTakesBare (entries : List String) (objectsFromEnv headValid : Bool) : Bool :=
  !(entries.contains ".git") && headValid && entries.contains "HEAD" &&
    (entries.contains "commondir" ||
      ((entries.contains "objects" || objectsFromEnv) && entries.contains "refs"))

/-- `_bare_at`: no `.git`, and `HEAD` with `refs` or `commondir`. -/
@[py_mirror "logic.common.repository._bare_at"]
def bareAt (entries : List String) : Bool :=
  !(entries.contains ".git") && entries.contains "HEAD" &&
    (entries.contains "refs" || entries.contains "commondir")

/-- Every top folder git would open as a bare repository, `_bare_at` refuses: whatever the
environment says about `objects`, and whether or not `HEAD` is valid. -/
theorem gitTakesBare_bareAt (entries : List String) (objectsFromEnv headValid : Bool)
    (h : gitTakesBare entries objectsFromEnv headValid = true) : bareAt entries = true := by
  simp only [gitTakesBare, bareAt, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨hg, _⟩, hh⟩, hc | ⟨_, hr⟩⟩ := h
  · exact ⟨⟨hg, hh⟩, Or.inr hc⟩
  · exact ⟨⟨hg, hh⟩, Or.inl hr⟩

/-- Where discovery from the workspace's top folder finds the repository. -/
inductive Found where
  /-- A `.git` at the top folder. -/
  | dotGit
  /-- The top folder itself, as a bare repository. -/
  | top
  /-- A folder above the workspace. -/
  | above
  deriving DecidableEq, Repr

/-- Where the found repository's own config file is. -/
def Found.place : Found → Place
  | .dotGit => .gitFolder
  | .top => .workspace
  | .above => .outside

/-- git's discovery at the top folder: a `.git` first; else the folder itself when git takes it
as a bare repository, unless `safe.bareRepository=explicit` was given to a git that knows the
setting (2.38+), when git stops (`none`); else the folders above. -/
def discover (hasDotGit takesBare knowsExplicit : Bool) (args : List String) : Option Found :=
  if hasDotGit then some .dotGit
  else if takesBare then
    (if knowsExplicit && decide ("safe.bareRepository=explicit" ∈ args) then none else some .top)
  else some .above

/-- git's rule for the system and global files it reads (git-config(1)): none of the system's
under `GIT_CONFIG_NOSYSTEM=1`; for the global one, the file `GIT_CONFIG_GLOBAL` names when git
knows that variable (2.32+), else the files under `HOME` and `XDG_CONFIG_HOME`; the null device
holds none. -/
def outsideFiles (env : Env.Env) (knowsGlobalVar : Bool) : List Source :=
  (if Env.get env "GIT_CONFIG_NOSYSTEM" = some "1" then [] else [.file .outside]) ++
  (if knowsGlobalVar && Env.get env "GIT_CONFIG_GLOBAL" = some "/dev/null" then []
   else if Env.get env "HOME" = some "/dev/null" ∧ Env.get env "XDG_CONFIG_HOME" = some "/dev/null"
   then [] else [.file .workspace])

/-- `run_git`, as config read: `none` when no git subcommand runs. First `_bare_at`; then git
lists the files it reads (`listed`: the found repository's own file and its includes, as places);
any in the workspace outside git's folder refuses the call (`_workspace_config`); else git runs
and reads those, the system and global ones `outsideFiles` allows, and the command line. -/
@[py_mirror "logic.common.repository.run_git" "logic.common.repository._workspace_config"]
def runGitSources (entries : List String) (objectsFromEnv headValid knowsExplicit
    knowsGlobalVar : Bool) (includes : List Place) (upper : String → String) (env : Env.Env)
    (inside : String → Bool) (args : List String) : Option (List Source) :=
  if bareAt entries then none
  else match discover (entries.contains ".git") (gitTakesBare entries objectsFromEnv headValid)
      knowsExplicit (harden args) with
    | none => none
    | some f =>
      if Place.workspace ∈ f.place :: includes then none
      else some (outsideFiles (Env.gitEnv upper env inside) knowsGlobalVar ++
        (f.place :: includes).map Source.file ++ [Source.commandLine])

/-- `_CARRIED`. -/
def carried : List String := ["safe.directory"]

/-- `_carried`: of the system and global files (with where each is), those read for
`safe.directory`: none in the workspace. -/
@[py_mirror "logic.common.repository._carried"]
def carriedFiles (files : List (Place × String)) : List (Place × String) :=
  files.filter (·.1 != .workspace)

/-- `_read_carried`: `git config --get-all` on one file prints the values, one a line; each is
passed on as `name=value`. -/
@[py_mirror "logic.common.repository._read_carried"]
def readCarried (name : String) (values : List String) : List String :=
  values.map (fun v => name ++ "=" ++ v)

/-- The settings `_filter_pins` gives each filter driver. -/
def filterSettings : List String := ["clean=", "smudge=", "process=", "required=false"]

/-- `_filter_pins`, on the filter names the config listing holds (reading them from the listing
is not modelled). -/
@[py_mirror "logic.common.repository._filter_pins"]
def filterPins (names : List String) : List String :=
  names.flatMap (fun n => filterSettings.flatMap (fun st => ["-c", "filter." ++ n ++ "." ++ st]))

/-- Every filter driver the config names is switched off: its clean, smudge and process commands
are empty and it is not required, so git runs none of them. -/
theorem filter_pins_cover (names : List String) (n : String) (hn : n ∈ names) :
    ∀ st ∈ filterSettings, ("filter." ++ n ++ "." ++ st) ∈ filterPins names := by
  intro st hst
  simp only [filterPins, List.mem_flatMap]
  exact ⟨n, hn, st, hst, by simp⟩

/-- `run_git` refuses a call when a filter's name holds `=`: `-c filter.a=b.clean=` would set
`filter.a` instead, so such a filter cannot be switched off on the command line. -/
def filterNamesPinnable (names : List String) : Bool := names.all (fun n => !(n.toList.contains '='))

/-- When the call goes ahead, no filter name holds `=`, so each pin's first `=` is the one
before its value. -/
theorem pinned_names_have_no_eq (names : List String) (h : filterNamesPinnable names = true)
    (n : String) (hn : n ∈ names) : n.toList.contains '=' = false := by
  simp only [filterNamesPinnable, List.all_eq_true, Bool.not_eq_true'] at h
  exact h n hn

/-- **DR-025.c911.** The config a git call reads is an allowlist: AutoSE's own command line and
files outside the workspace or in git's own folder in it; never a file the edit tools write, on
any git version (the bare layout `_bare_at` refuses, `HOME` and `XDG_CONFIG_HOME` point at the
null device). Signature checks are pinned off and every signing program is empty, `log` and
`show` get `--no-show-signature`, `status` and `diff` do not look inside submodules, every filter
driver the config names is switched off, and only `safe.directory` is carried over, read from no
file in the workspace. -/
@[dr_claim "DR-025.c911"]
theorem git_reads_no_workspace_config :
    (∀ entries objectsFromEnv headValid knowsExplicit knowsGlobalVar includes upper env inside
      args srcs,
      runGitSources entries objectsFromEnv headValid knowsExplicit knowsGlobalVar includes upper
        env inside args = some srcs →
      ∀ s ∈ srcs, s ≠ Source.file .workspace) ∧
    (∀ args, (harden args).take noPrograms.length = noPrograms) ∧
    ["safe.bareRepository=explicit", "log.showSignature=false", "gpg.program=",
      "gpg.x509.program=", "gpg.ssh.program=", "diff.submodule=short",
      "status.submoduleSummary=false"].all (noPrograms.contains ·) = true ∧
    (∀ args s, subOf args = some s → s ∈ signed →
      ∃ pre post, harden args = noPrograms ++ pre ++ s ::
        "--no-ext-diff" :: "--no-textconv" :: "--no-show-signature" :: post) ∧
    (∀ args s, subOf args = some s → s ∈ submodules →
      ∃ pre mid post, harden args = noPrograms ++ pre ++ s ::
        (mid ++ "--ignore-submodules=dirty" :: post)) ∧
    (∀ files, ∀ f ∈ carriedFiles files, f.1 ≠ .workspace) ∧
    (∀ name values, name ∈ carried → ∀ v ∈ readCarried name values,
      ∃ value, v = "safe.directory" ++ "=" ++ value) ∧
    (∀ names n, n ∈ names → ∀ st ∈ filterSettings, ("filter." ++ n ++ "." ++ st) ∈ filterPins names) := by
  refine ⟨?_, fun args => ?_, by decide, fun args s hs hd => ?_, fun args s hs hd => ?_,
    fun files f hf => ?_, fun name values hn v hv => ?_, filter_pins_cover⟩
  · intro entries objectsFromEnv headValid knowsExplicit knowsGlobalVar includes upper env inside
      args srcs h s hs
    obtain ⟨hno, hgl⟩ := Env.git_env_no_outside_config upper env inside
    obtain ⟨hh, hx⟩ := Env.git_env_home upper env inside
    unfold runGitSources at h
    generalize Env.gitEnv upper env inside = E at h hno hgl hh hx
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i f _
        split at h
        · cases h
        · rename_i hw
          cases h
          simp only [outsideFiles, hno, hgl, hh, hx, and_self, ↓reduceIte,
            List.nil_append, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hs
          intro e
          subst e
          rcases hs with hs | hs
          · split at hs <;> simp_all
          · simp_all
  · simp [harden]
  · obtain ⟨pre, post, h⟩ := switches_follow args s hs
    have hsw : switchesFor s = ["--no-ext-diff", "--no-textconv", "--no-show-signature"] := by
      simp only [signed, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
    exact ⟨pre, post, by simp [harden, h, hsw]⟩
  · obtain ⟨pre, post, h⟩ := switches_follow args s hs
    refine ⟨pre, (switchesFor s).dropLast, post, ?_⟩
    have hsw : switchesFor s = (switchesFor s).dropLast ++ ["--ignore-submodules=dirty"] := by
      simp only [submodules, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
    rw [harden, h, hsw]
    simp
  · exact fun e => by simpa [carriedFiles, e] using (List.mem_filter.mp hf).2
  · simp only [carried, List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨l, rfl⟩

/-- Not vacuous: an ordinary repository (a `.git`, no includes in the workspace) still runs, and
reads its own config. -/
theorem ordinary_repository_runs :
    runGitSources [".git", "src"] false true true true [.outside] id [] (fun _ => false)
      ["status"] =
      some [.file .gitFolder, .file .outside, .commandLine] := by decide +kernel

/-- What `_bare_at` is for: a git that ignores `safe.bareRepository` (older than 2.38) opens a
top folder laid out with `HEAD` and `commondir` as a repository whose config is in the
workspace. -/
theorem old_git_opens_the_top (args : List String) :
    discover false (gitTakesBare ["HEAD", "commondir"] false true) false args = some .top := by
  have h : gitTakesBare ["HEAD", "commondir"] false true = true := by decide
  simp [discover, h]

/-! ## `run_git`'s steps, as functions of what each check finds -/

/-- `_inside(path, root)`, on the paths' parts: the path is the root or under it. -/
@[py_mirror "logic.common.repository._inside"]
def insideParts (path root : List String) : Bool := root.isPrefixOf path

/-- Split on a character, as `str.split(c)` does. -/
def splitOnChar (c : Char) (s : String) : List String :=
  (s.toList.splitOn c).map String.ofList

/-- Every other element from the first (`fields[0::2]`) and from the second (`fields[1::2]`). -/
def evens : List String → List String
  | a :: _ :: rest => a :: evens rest
  | [a] => [a]
  | [] => []

def odds : List String → List String
  | _ :: b :: rest => b :: odds rest
  | _ => []

/-- `_config_files`: the files named in `git config --list --show-origin -z` output. -/
@[py_mirror "logic.common.repository._config_files"]
def configFiles (listing : String) : List String :=
  ((evens (splitOnChar '\x00' listing)).filter (·.startsWith "file:")).map
    fun o => String.ofList (o.toList.drop 5)

/-- `_filter_names`: the filter drivers named in the listing, each once, in order. An entry is
`key\nvalue`; a key `filter.<name>.<setting>` names `<name>` (up to its last dot). -/
@[py_mirror "logic.common.repository._filter_names"]
def filterNames (listing : String) : List String :=
  let names := (odds (splitOnChar '\x00' listing)).filterMap fun entry =>
    let key := (splitOnChar '\n' entry).headD ""
    if key.startsWith "filter." && (key.toList.filter (· == '.')).length ≥ 2 then
      let rest := key.toList.drop 7
      some (String.ofList (rest.take (rest.length - 1 - (rest.reverse.findIdx (· == '.')))))
    else none
  names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []

/-- `_workspace_config`: the first of the files (each as its parts under the workspace, `none`
when it resolves outside) that is not in git's own folder, shown as its path. -/
@[py_mirror "logic.common.repository._workspace_config"]
def workspaceConfig (files : List (Option (List String))) : Option String :=
  (files.findSome? fun f => match f with
    | some parts => if gitRefused parts then none else some parts
    | none => none).map ("/".intercalate ·)

/-- `_git_program`: the first `PATH` entry, of those `_outside_path` keeps, holding a `git`
whose real path is outside the workspace (each entry: `none` when it holds no `git`, else
whether that `git` is inside). -/
@[py_mirror "logic.common.repository._git_program"]
def gitProgram (entries : List (String × Option Bool)) : Option String :=
  (entries.find? fun (_, g) => g == some false).map (·.1)

/-- `_reading_environment`: the stripped environment with no trace output and no global config;
the system file left to `--system`. -/
@[py_mirror "logic.common.repository._reading_environment"]
def readingEnv (upper : String → String) (env : Env.Env) : Env.Env :=
  let e := Env.setKey (Env.setKey (Env.setKey (Env.setKey (Env.setKey (Env.setKey
    (Env.childEnv upper env false) "GIT_TRACE2" "0") "GIT_TRACE2_EVENT" "0") "GIT_TRACE2_PERF" "0")
    "GIT_CONFIG_GLOBAL" "/dev/null") "HOME" "/dev/null") "XDG_CONFIG_HOME" "/dev/null"
  e.filter (·.1 != "GIT_CONFIG_NOSYSTEM")

/-- How `_invoke`'s `subprocess.run` ended. -/
inductive Ran where
  | notFound | timedOut | osError (msg : String) | exited (code : Nat) (out err : String)
  deriving DecidableEq, Repr

/-- Python's `str.strip()`: the characters `str.isspace` holds for. -/
def stripWs (s : String) : String :=
  let ws (c : Char) : Bool :=
    let n := c.toNat
    (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
      (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
      n == 0x3000
  String.ofList ((s.toList.dropWhile ws).reverse.dropWhile ws).reverse

/-- `_invoke`: `(ok, output or message)`. -/
@[py_mirror "logic.common.repository._invoke"]
def invoke : Ran → Bool × String
  | .notFound => (false, "Error: git is not installed or not on PATH.")
  | .timedOut => (false, "Error: git timed out after 30 seconds.")
  | .osError m => (false, "Error: could not run git: " ++ m)
  | .exited 0 out _ => (true, out)
  | .exited c _ err =>
    let e := stripWs err
    (false, if e = "" then "git exited " ++ toString c else e)

/-- What stops `run_git` before git runs the subcommand, in the order it checks: no sandbox it
must have (`sandbox.refusal`), a bare layout (`_bare_at`), no `git` outside the workspace
(`_git_program`), the config listing failing, a config file in the workspace
(`_workspace_config`), a filter whose name holds `=`. `none`: the subcommand runs. -/
@[py_mirror "logic.common.repository.run_git"]
def runGitRefusal (unconfined : String) (bare : Bool) (gitFound : Bool) (listing : Bool × String)
    (written : Option String) (filters : List String) : Option String :=
  if unconfined != "" then some unconfined
  else if bare then some ("fatal: not a git repository: the workspace's top folder is laid " ++
    "out as a bare repository (HEAD, refs), which AutoSE does not open")
  else if !gitFound then some ("Error: git is not installed, or is found only inside the " ++
    "workspace, which AutoSE does not run it from.")
  else if !listing.1 then some listing.2
  else match written with
    | some w => some ("Error: git's config here includes " ++ w ++ ", a file in the " ++
        "workspace outside git's own folder; the git tools do not run with config the agent " ++
        "could have written. Use run_command, which the person approves.")
    | none =>
      if !filterNamesPinnable filters then some ("Error: git's config here names a filter " ++
        "driver with '=' in its name, which the git tools cannot switch off. Use run_command, " ++
        "which the person approves.")
      else none

/-- `_bare_at`, with whether looking at the top folder failed (`OSError`): a folder that cannot
be read is refused as if it were bare. -/
@[py_mirror "logic.common.repository._bare_at"]
def bareAtChecked (unreadable : Bool) (entries : List String) : Bool := unreadable || bareAt entries

/-- One config file `_carried` reads `safe.directory` from: whether it is in the workspace, and
the values `_read_carried` gives for it. -/
structure CarriedFile where
  inside : Bool
  values : List String
  deriving DecidableEq, Repr

/-- `_carried`: `-c safe.directory=…` for each value of each file outside the workspace (a
global file inside it is not read, a system file inside it is dropped), with a leading `~`
expanded to `home`. -/
@[py_mirror "logic.common.repository._carried"]
def carriedArgs (home : String) (files : List CarriedFile) : List String :=
  (files.filter (!·.inside)).flatMap fun f => f.values.flatMap fun v =>
    let v' := if v = "~" || v.startsWith "~/" then home ++ String.ofList (v.toList.drop 1) else v
    ["-c", "safe.directory=" ++ v']

/-- `_read_carried`, from what each `git config --get-all` run gave (`none`: it raised or exited
non-zero; else its `(origin, value)` pairs): `(file, safe.directory=value)` for each value that
came from a file. -/
@[py_mirror "logic.common.repository._read_carried"]
def readCarriedOut (outs : List (Option (List (String × String)))) : List (String × String) :=
  outs.flatMap fun o => match o with
    | none => []
    | some pairs => (pairs.filter (·.1.startsWith "file:")).map fun (origin, v) =>
        (String.ofList (origin.toList.drop 5), "safe.directory=" ++ v)

end AutoSE.Tools.GitGuard
