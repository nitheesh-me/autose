/-
When commands run in the sandbox, and who chooses (DR-086.c6 to c10): `status`, `wrap`,
`refusal` and `notice` in `src/logic/common/sandbox.py`; the order of the checks in `run_command`
(`src/logic/common/tools/shell.py`); and where `load_config` (`src/logic/config.py`) reads the
`sandbox:` section from.

What is modelled exactly:
* the decisions of `status`, `wrap`, `refusal` and `notice`, with the probe for a working
  bubblewrap (`_probe`) as an oracle input: `works`, or `fails why` with its reason;
* the texts of `refusal` and `notice`, word for word;
* `run_command` from the shell check to the start of a foreground command: the shell check's
  answer (`refuse_escaping_command`) is an oracle input, then the sandbox's refusal, then
  `sandbox.shell`;
* `load_config`'s choice of the `sandbox:` section and of the "is ignored" warning, over the
  documents of `Providers.Config` (`Y`, `overlayWorkspace`).

What is abstracted:
* the argv `wrap` builds (the mount table is `Tools.Sandbox`'s), so `wrap` here says only
  whether the command is wrapped;
* the earlier argument checks of `run_command` (types, a null byte, the working directory) and
  what happens after the start, which do not depend on the sandbox;
* `_sandbox_settings`, the parse of the chosen section, which the differential test applies to
  the section this model chooses.
-/
import AutoSEModel.Trace
import AutoSEModel.Providers.Config
import AutoSEModel.Approval.GateClaims
import AutoSEModel.Tools.Env

namespace AutoSE.Tools.SandboxRun
open AutoSE.Providers.Config (Y lookupY overlayWorkspace)

/-- `MODES`. -/
inductive Mode where
  | auto | require | off
  deriving DecidableEq, Repr

/-- `SandboxSettings`, as far as these decisions read it.
py_state logic.common.sandbox.SandboxSettings: expose=-(an input of the mount table, `Tools.Sandbox`; no decision here reads it), hide=-(an input of the mount table, `Tools.Sandbox`; no decision here reads it) -/
structure Settings where
  mode : Mode
  network : Bool
  deriving DecidableEq, Repr

/-- What `_probe` found for a network setting: a working bubblewrap, or why there is none. -/
inductive Probe where
  | works
  | fails (why : String)
  deriving DecidableEq, Repr

/-- `SandboxStatus`.
py_state logic.common.sandbox.SandboxStatus: backend=-("bubblewrap" exactly when active, the only backend), settings=-(the settings passed in, handed back unchanged) -/
structure Status where
  active : Bool
  reason : String
  deriving DecidableEq, Repr

/-- `status`: off by choice, or whatever the probe for the network setting found. -/
@[py_mirror "logic.common.sandbox.status"]
def status (s : Settings) (probe : Bool → Probe) : Status :=
  if s.mode = .off then ⟨false, "sandbox.mode is off"⟩
  else match probe s.network with
    | .fails why => ⟨false, why⟩
    | .works => ⟨true, ""⟩

/-- `wrap` (and `shell`, which calls it): whether the command is put inside bubblewrap. `false`
is `None`: run it as it is. -/
@[py_mirror "logic.common.sandbox.wrap" "logic.common.sandbox.shell"]
def wrap (s : Settings) (probe : Bool → Probe) : Bool :=
  if s.mode = .off then false
  else match probe s.network with
    | .fails _ => false
    | .works => true

/-- `refusal`'s text, for the reason the status gives. -/
def refusalText (why : String) : String :=
  "Error: commands run only inside the sandbox here (sandbox.mode: require), " ++
    "and there is none: " ++ why ++ ". Nothing ran."

/-- `refusal`: only under `require`, and only when there is no sandbox. -/
@[py_mirror "logic.common.sandbox.refusal"]
def refusal (s : Settings) (probe : Bool → Probe) : Option String :=
  if s.mode ≠ .require then none
  else
    let found := status s probe
    if found.active then none else some (refusalText found.reason)

def offText : String :=
  "Commands run without the sandbox (sandbox.mode: off): only the shell " ++
    "check stands between a command and the rest of this machine, so no " ++
    "standing allowance covers a command: each is put to you unless " ++
    "auto-approval is on."

def requireText (why : String) : String :=
  "No sandbox for commands: " ++ why ++ ". sandbox.mode is require, so " ++
    "run_command will refuse every command."

/-- The text before and after the reason, when there is no backend under `auto`. -/
def autoPre : String := "No sandbox for commands: "
def autoPost : String :=
  ". They run under the shell check " ++
    "alone, which cannot recognise every command that reaches outside the " ++
    "workspace, so no standing allowance covers a command: each is put to " ++
    "you unless auto-approval is on. Install bubblewrap, or set " ++
    "sandbox.mode: require to refuse commands instead."

def autoText (why : String) : String := autoPre ++ why ++ autoPost

/-- `notice`: what the start-up warnings say when commands will not be sandboxed. -/
@[py_mirror "logic.common.sandbox.notice"]
def notice (s : Settings) (probe : Bool → Probe) : Option String :=
  let found := status s probe
  if found.active then none
  else match s.mode with
    | .off => some offText
    | .require => some (requireText found.reason)
    | .auto => some (autoText found.reason)

/-- What `run_command` does once its arguments are well formed: refuses with a message
(`NothingStarted`), or starts the command, in the sandbox or not. -/
inductive Run where
  | refused (msg : String)
  | ran (boxed : Bool)
  deriving DecidableEq, Repr

/-- `run_command` from the shell check to the start of a foreground command: the shell check
(`check`, `refuse_escaping_command`'s answer), then `sandbox.refusal()`, then
`sandbox.shell(...)`, whose answer decides whether the command runs inside bubblewrap. -/
@[py_mirror "logic.common.tools.shell.run_command"]
def runCommand (check : Option String) (s : Settings) (probe : Bool → Probe) : Run :=
  match check with
  | some msg => .refused msg
  | none =>
    match refusal s probe with
    | some msg => .refused msg
    | none => .ran (wrap s probe)

/-! ## Where the settings come from -/

/-- Python's `==` on two loaded YAML values: mappings compare by keys and values, whatever
their order. *fuel* bounds the depth. -/
def yEq : Nat → Y → Y → Bool
  | _, .leaf a, .leaf b => a == b
  | fuel + 1, .map xs, .map ys =>
    xs.length == ys.length &&
      xs.all fun (k, v) => match lookupY ys k with
        | some w => yEq fuel v w
        | none => false
  | _, _, _ => false

/-- A YAML null (`sandbox:` with nothing after it), as the documents here hold it. Python's
`document.get("sandbox")` gives `None` for it and for a missing key alike. -/
def nullY : Y := .leaf "\x00null"

/-- `document.get(key)`: a null value reads as a missing one. -/
def pyGet (doc : List (String × Y)) (k : String) : Option Y :=
  match lookupY doc k with
  | some (.leaf s) => if s = "\x00null" then none else some (.leaf s)
  | v => v

def oyEq : Option Y → Option Y → Bool
  | none, none => true
  | some a, some b => yEq 8 a b
  | _, _ => false

/-- Which file's `sandbox:` section the warnings say is ignored. -/
inductive Ignored where
  | none
  /-- the file the search found, when it is a workspace's -/
  | found
  /-- the workspace's own `.autose/config.yaml`, laid over the file found -/
  | workspace
  deriving DecidableEq, Repr

structure Chosen where
  /-- The section `_sandbox_settings` reads; `none` reads as `{}`, the defaults. -/
  used : Option Y
  ignored : Ignored

/-- `load_config`'s handling of the `sandbox:` section. *inWorkspace*: the file found is a
workspace's (or sits in a `.autose` folder); *doc* is that file; *exists_*, *sameFile* and
*overlay* are the workspace's own file, as `overlayWorkspace` takes them. -/
@[py_mirror "logic.config.load_config"]
def chooseSandbox (inWorkspace : Bool) (doc : List (String × Y)) (exists_ sameFile : Bool)
    (overlay : List (String × Y)) : Chosen :=
  let own := pyGet doc "sandbox"
  let used := if inWorkspace then none else own
  let ignored :=
    if inWorkspace && own.isSome then Ignored.found
    else if !oyEq (pyGet (overlayWorkspace doc exists_ sameFile overlay) "sandbox") own then
      Ignored.workspace
    else Ignored.none
  ⟨used, ignored⟩

/-! ## Claims -/

/-- **DR-086.c7.** The section the sandbox is set from never comes from a workspace's
`.autose/config.yaml`: whatever the workspace's own file holds, the section used is the same,
and when the file the search found is itself a workspace's, no section is used (the defaults
and the environment). -/
@[dr_claim "DR-086.c7"]
theorem workspace_file_never_sets_sandbox (inWorkspace : Bool) (doc : List (String × Y))
    (exists_ sameFile exists' sameFile' : Bool) (overlay overlay' : List (String × Y)) :
    (chooseSandbox inWorkspace doc exists_ sameFile overlay).used =
      (chooseSandbox inWorkspace doc exists' sameFile' overlay').used ∧
    (inWorkspace = true → (chooseSandbox inWorkspace doc exists_ sameFile overlay).used = none) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [chooseSandbox, h]

/-- **DR-086.c8.** Without a backend under `auto`, a command the shell check passes runs as
before, unwrapped (a command it refuses is refused as before), and the start-up notice says so,
with the probe's reason in it. The notice is a function of the settings and the probe alone, so
`load_config` makes it once, at start-up; no command adds to it. -/
@[dr_claim "DR-086.c8"]
theorem without_backend_runs_as_before (s : Settings) (probe : Bool → Probe) (why : String)
    (hm : s.mode = .auto) (hp : probe s.network = .fails why) (check : Option String) :
    runCommand check s probe = (match check with | some m => .refused m | none => .ran false) ∧
    notice s probe = some (autoPre ++ why ++ autoPost) := by
  have hw : wrap s probe = false := by simp [wrap, hm, hp]
  have hr : refusal s probe = none := by simp [refusal, hm]
  refine ⟨?_, ?_⟩
  · cases check <;> simp [runCommand, hr, hw]
  · simp [notice, status, hm, hp, autoText]

/-- **DR-086.c10.** A command is approved, then checked, then run in the sandbox. Approved:
`run_command` is gated by every policy (`ApprovalPolicy.default`, and `resolve` either way), so
its handler runs only after the gate said yes to that very call (DR-012.c3,
`gated_handler_runs_only_after_yes`). Checked, then sandboxed: inside the handler, a command
starts only when the shell check passed it, and it starts inside bubblewrap exactly when the
mode is not `off` and the probe found a working one. -/
@[dr_claim "DR-086.c10"]
theorem approved_then_checked_then_boxed :
    (∀ e, (Approval.Gate.Policy.resolve e).requires "run_command" = true) ∧
    (∀ (tools : List String) (gate : Option Approval.Gate.Gate) (call : Approval.Gate.Call)
        (e : Bool) (args : Approval.Gate.Args), call.name = "run_command" →
        Approval.Gate.Ev.handlerRan call.name args ∈
          (Approval.Gate.execute tools (Approval.Gate.Policy.resolve e) gate call).2 →
        Approval.Gate.approves gate ⟨call.name, args⟩) ∧
    (∀ check s probe b, runCommand check s probe = .ran b →
        check = none ∧ (b = true ↔ (s.mode ≠ .off ∧ probe s.network = .works))) := by
  have hreq : ∀ e, (Approval.Gate.Policy.resolve e).requires "run_command" = true := by
    intro e; cases e <;> decide
  refine ⟨hreq, fun tools gate call e args hn hr => ?_, fun check s probe b h => ?_⟩
  · have := Approval.Gate.gated_handler_runs_only_after_yes tools _ gate call
      (by rw [hn]; exact hreq e) args hr
    exact this.2.1
  · cases check with
    | some m => simp [runCommand] at h
    | none =>
      simp only [runCommand] at h
      cases hrf : refusal s probe with
      | some m => simp [hrf] at h
      | none =>
        simp only [hrf, Run.ran.injEq] at h
        subst h
        refine ⟨rfl, ?_⟩
        unfold wrap
        by_cases ho : s.mode = .off
        · simp [ho]
        · cases probe s.network <;> simp [ho]

/-! ## Which children run inside the sandbox (DR-086.c6) -/

/-- How a call that starts a child forms what it runs. -/
inductive Boxed where
  /-- `boxed or …`, with `boxed` from `sandbox.shell(...)` or `sandbox.wrap(...)` in the same
  function: inside bubblewrap whenever there is one. -/
  | wrapped
  /-- `self._argv or self.command`: the argv its starter handed `ProcessManager.start`. -/
  | callerArgv
  /-- Anything else: run as it is. -/
  | plain
  deriving DecidableEq, Repr

/-- A call in `src/` that starts a child (the same calls as `Env.sites`), with how it forms its
argv and whether it sits under `if sys.platform == "win32":`, where there is no backend
(`_bwrap` is `None` off Linux). -/
structure BoxSite where
  function : String
  call : String
  boxed : Boxed
  windows : Bool
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.shell.run_command" "logic.common.processes.BackgroundProcess.launch"
  "logic.automation.run_watch_command" "logic.common.repository._invoke"]
def boxSites : List BoxSite :=
  [ ⟨"gui.cli._open_browser", "subprocess.run", .plain, false⟩,
    ⟨"logic.automation.run_watch_command", "subprocess.run", .wrapped, false⟩,
    ⟨"logic.common.processes.BackgroundProcess._signal_windows", "subprocess.run", .plain, false⟩,
    ⟨"logic.common.processes.BackgroundProcess.launch", "subprocess.Popen", .plain, true⟩,
    ⟨"logic.common.processes.BackgroundProcess.launch", "subprocess.Popen", .callerArgv, false⟩,
    ⟨"logic.common.repository._invoke", "subprocess.run", .wrapped, false⟩,
    ⟨"logic.common.repository._read_carried", "subprocess.run", .plain, false⟩,
    ⟨"logic.common.sandbox._has_overlays", "subprocess.run", .plain, false⟩,
    ⟨"logic.common.sandbox._probe", "subprocess.run", .plain, false⟩,
    ⟨"logic.common.tools.filesystem._match_in_child", "subprocess.Popen", .plain, false⟩,
    ⟨"logic.common.tools.shell.run_command", "subprocess.run", .wrapped, false⟩ ]

/-- A call of `ProcessManager.start` (`….processes.start(...)`): whether it hands over an argv
built by `sandbox.shell` (`argv=`, made when the workspace root is given). -/
structure Start where
  function : String
  sandboxArgv : Bool
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.background.start_in_background"
  "gui.bridge.SessionBridge._start_for_person"]
def starts : List Start :=
  [ ⟨"gui.bridge.SessionBridge._start_for_person", false⟩,
    ⟨"logic.common.tools.background.start_in_background", true⟩ ]

/-- A call of `start_in_background`: whether it passes the workspace root (`root=`). -/
structure BackgroundCall where
  function : String
  passesRoot : Bool
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.shell.run_command"]
def backgroundCalls : List BackgroundCall :=
  [ ⟨"logic.common.tools.shell.run_command", true⟩ ]

/-- The children DR-086 item 1 names as run for the agent: `run_command` in the foreground and,
through `start_in_background`, in the background (`launch`); a watcher's command; AutoSE's own
git calls (`run_git` runs them in `_invoke`). Not: the probe for bubblewrap, the regex matcher's
child, the browser, `taskkill`, and `_read_carried`, which reads git's config files with no
includes from `/` and starts no program a file names. -/
def agentRuns : List String :=
  [ "logic.common.tools.shell.run_command", "logic.common.processes.BackgroundProcess.launch",
    "logic.automation.run_watch_command", "logic.common.repository._invoke" ]

/-- The calls of `ProcessManager.start` that start the person's own commands: the dashboard's
`_start_for_person` (DR-064), which DR-086 item 1 leaves out. Every other starter in `starts`
counts as the agent's, so a new one is the agent's until it is listed here. -/
def personStarters : List String := ["gui.bridge.SessionBridge._start_for_person"]

/-- The one agent-side starter the proofs allow: `start_in_background`. A second agent-side call
of `ProcessManager.start` breaks `agent_commands_are_boxed` and `require_refuses_every_command`
until it is modelled. -/
def backgroundStarter : String := "logic.common.tools.background.start_in_background"

/-- **DR-086.c6.** Every command AutoSE runs for the agent runs in the sandbox where one is
available: each call that starts one, off Windows (where there is no backend), runs what
`sandbox.shell`/`sandbox.wrap` returned, or (`launch`) the argv its starter gave; the agent's
starter gives the sandbox's argv, and every call of it passes the root that argv needs. The
table holds the same calls as `Env.sites`. -/
@[dr_claim "DR-086.c6"]
theorem agent_commands_are_boxed :
    (∀ s ∈ boxSites, s.function ∈ agentRuns → s.windows = false →
      s.boxed = .wrapped ∨ s.boxed = .callerArgv) ∧
    (∀ s ∈ boxSites, s.boxed = .callerArgv →
      ∀ st ∈ starts, st.function ∉ personStarters →
        st.function = backgroundStarter ∧ st.sandboxArgv = true) ∧
    (∀ c ∈ backgroundCalls, c.passesRoot = true) ∧
    (∀ s ∈ boxSites, s.boxed = .callerArgv → s.function ∈ agentRuns) ∧
    (let a := boxSites.map (fun s => (s.function, s.call))
     let b := Env.sites.map (fun s => (s.function, s.call))
     a.length = b.length ∧ a.all (fun x => a.count x == b.count x) = true) := by
  decide +kernel


/-- An entry point that starts the agent's commands, and whether it asks `sandbox.refusal()`
and returns that refusal before any call that leads to a wrap (`sandbox.shell`, `sandbox.wrap`,
`start_in_background`, `_invoke`). -/
structure Guard where
  function : String
  refusesFirst : Bool
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.shell.run_command" "logic.automation.run_watch_command"
  "logic.common.repository.run_git"]
def guards : List Guard :=
  [ ⟨"logic.automation.run_watch_command", true⟩,
    ⟨"logic.common.repository.run_git", true⟩,
    ⟨"logic.common.tools.shell.run_command", true⟩ ]

/-- Who calls what, on the way from an entry point to a child the agent's commands start:
`_invoke` is called only by `run_git`; `launch` only by `ProcessManager.start`, which the agent's
side calls only from `start_in_background` (`starts`), which only `run_command` calls
(`backgroundCalls`). Checked against the source. -/
def callers : List (String × String) :=
  [ ("logic.common.repository._invoke", "logic.common.repository.run_git"),
    ("logic.common.processes.BackgroundProcess.launch",
      "logic.common.processes.ProcessManager.start") ]

/-- An entry point in `guards` that returns the refusal first. -/
def guarded (f : String) : Bool := guards.any (fun g => g.function == f && g.refusesFirst)

/-- Every way to a child in `agentRuns` passes a guard, read from the checked tables: the child's
own function is a guard, or every function that calls it (`callers`) is one, or is
`ProcessManager.start`, each of whose callers other than the person's (`starts`,
`personStarters`) is `start_in_background`, which is called only from
guards (`backgroundCalls`). -/
def reachedOnlyFromGuards (r : String) : Bool :=
  guarded r ||
    (callers.any (·.1 == r) &&
      callers.all fun c => c.1 != r || guarded c.2 ||
        (c.2 == "logic.common.processes.ProcessManager.start" &&
          starts.all (fun st => personStarters.contains st.function ||
            st.function == backgroundStarter &&
            backgroundCalls.all (fun b => guarded b.function))))

/-- **DR-086.c9.** Under `require` with no backend, `refusal` gives its text, with the probe's
reason; every entry point that starts the agent's commands (`run_command` in the foreground and
the background, a watcher's command, `run_git`) returns that refusal before anything that leads
to a start; and in `run_command`, every command the shell check passes is refused with it. -/
@[dr_claim "DR-086.c9"]
theorem require_refuses_every_command (s : Settings) (probe : Bool → Probe) (why : String)
    (hm : s.mode = .require) (hp : probe s.network = .fails why) (check : Option String) :
    refusal s probe = some (refusalText why) ∧
    (∀ r ∈ agentRuns, reachedOnlyFromGuards r = true) ∧
    (∀ b, runCommand check s probe ≠ .ran b) ∧
    (check = none → runCommand check s probe = .refused
      ("Error: commands run only inside the sandbox here (sandbox.mode: require), " ++
        "and there is none: " ++ why ++ ". Nothing ran.")) := by
  have hr : refusal s probe = some (refusalText why) := by
    simp [refusal, status, hm, hp]
  refine ⟨hr, by decide +kernel, fun b => ?_, fun hc => ?_⟩
  · cases check <;> simp [runCommand, hr]
  · subst hc; simp [runCommand, hr, refusalText]

end AutoSE.Tools.SandboxRun
