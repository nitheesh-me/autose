/-
DR-084 (five fixes for small local models) and the rest of DR-083 (craft and forge without a
Validate stage).

* `Workspace.resolve`'s rule for a workspace path written without its leading `/`
  (`src/logic/common/workspace.py`).
* The repetition stop both streaming readers share (`_RepetitionCheck.repeating`), with the
  compressor as an oracle, and which providers' streams run it.
* Numbers in error results and the no-progress digest (`Tools.FailedWrite.evidenceText`).
* The shell check (`SmallModels.Shell.refuse`).
* `run_command`'s child-process settings, and the DR-083 prompt and constructor facts, as
  tables a test recomputes from the source.
-/
import AutoSEModel.Trace
import AutoSEModel.Staged
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Providers.Config
import AutoSEModel.Tools.FailedWrite
import AutoSEModel.SmallModels.Shell

namespace AutoSE.SmallModels
open AutoSE.SmallModels.Shell

/-! ## DR-084.1: a workspace path without its leading slash -/

/-- `PurePath` parts: empty and `.` parts dropped, `..` kept. -/
def pathParts (p : List Char) : List (List Char) :=
  (splitSlash p).filter fun c => decide (c ≠ [] ∧ c ≠ ['.'])

/-- `resolved.relative_to(self.root)`, or `WorkspaceEscapeError` (`none`). -/
def confine (root resolved : List (List Char)) : Option (List (List Char)) :=
  if root.isPrefixOf resolved then some resolved else none

/-- `Workspace.resolve` for a path `p`. `root` is the (resolved) root's components and `exists_`
is `(root / p).exists()`. No symbolic links. `none` is `WorkspaceEscapeError`. -/
@[py_mirror "logic.common.workspace.Workspace.resolve"]
def wsResolve (root : List (List Char)) (exists_ : Bool) (p : List Char) :
    Option (List (List Char)) :=
  let absolute := p.head? = some '/'
  let rooted := pathParts p
  -- `path == self.root or self.root in path.parents` for `rooted` normalised (`..` collapsed,
  -- #68), which is the root as a prefix, or for `rooted` as written.
  let useRooted := !absolute && !exists_ &&
    (root.isPrefixOf (normAbs rooted) ||
      (rooted == root || (root.isPrefixOf rooted && decide (rooted.length > root.length))))
  confine root
    (if absolute || useRooted then normAbs (pathParts p) else normAbs (root ++ pathParts p))

/-- `Workspace.resolve` before #68: whether the path with `/` in front lies inside was decided
on the path as written, `..` not collapsed. -/
def wsResolveBefore (root : List (List Char)) (exists_ : Bool) (p : List Char) :
    Option (List (List Char)) :=
  let absolute := p.head? = some '/'
  let rooted := pathParts p
  let useRooted := !absolute && !exists_ &&
    (rooted == root || (root.isPrefixOf rooted && decide (rooted.length > root.length)))
  confine root
    (if absolute || useRooted then normAbs (pathParts p) else normAbs (root ++ pathParts p))

def comps (s : String) : List (List Char) := pathParts s.toList

/-- `/home/me/proj` -/
def proj : List (List Char) := comps "home/me/proj"

theorem confine_prefix {root x r : List (List Char)} (h : confine root x = some r) :
    root.isPrefixOf r = true := by
  unfold confine at h
  split at h
  · cases h; assumption
  · cases h

/-- Whatever the path, the result is inside the workspace or refused. -/
theorem resolve_confined (root : List (List Char)) (e : Bool) (p : List Char)
    (r : List (List Char)) (h : wsResolve root e p = some r) : root.isPrefixOf r = true := by
  dsimp only [wsResolve] at h
  exact confine_prefix h

/-- DR-084.1: "When no file or folder of that name exists and the path with `/` in front lies
inside the workspace, that is the path used." For any relative path whose name does not exist,
when the path with `/` in front, `..` collapsed, is the root or below it, that path is used. -/
@[dr_claim "DR-084.c1"]
theorem rooted_path_used_when_inside (root : List (List Char)) (p : List Char)
    (hrel : p.head? ≠ some '/') (hin : root.isPrefixOf (normAbs (pathParts p)) = true) :
    wsResolve root false p = some (normAbs (pathParts p)) := by
  simp [wsResolve, hrel, hin, confine]

/-- The #68 witness on `Workspace.resolve` as it was: `home/me/x/../proj/a.py` with `/` in
front is `/home/me/proj/a.py`, inside the workspace `/home/me/proj`, but its lexical parents did
not include the root, so the path was read as relative: a nested `home/me/proj/a.py` under the
workspace. Untagged: the claim is now proved above. -/
theorem rooted_path_with_dots_nested :
    let p := "home/me/x/../proj/a.py".toList
    proj.isPrefixOf (normAbs (pathParts p)) = true ∧
    wsResolveBefore proj false p = some (proj ++ comps "home/me/proj/a.py") := by
  decide +kernel

example : wsResolve proj false "home/me/x/../proj/a.py".toList = some (comps "home/me/proj/a.py") := by
  decide +kernel

example : wsResolve proj false "home/me/proj/a.py".toList = some (comps "home/me/proj/a.py") := by
  decide +kernel

/-! ## DR-084.2: a reply that keeps repeating itself -/

def repeatWindow : Nat := 1500
def repeatEvery : Nat := 300

/-- `_RepetitionCheck.repeating`, which the SSE and the Ollama readers share: given how many characters of text and tool arguments have
been written, where the last check was, and whether the latest 1,500 characters compress below
12% (the oracle), whether the stream stops and where the last check now is. -/
@[py_mirror "logic.inference.openai_compatible._RepetitionCheck.repeating"]
def repeating (written checkedAt : Nat) (compressesBelow : Bool) : Bool × Nat :=
  if written < repeatWindow || written - checkedAt < repeatEvery then (false, checkedAt)
  else (compressesBelow, written)

/-- The `stream` loop's check after each chunk (`_stop_if_repeating`, called by both readers):
the chunk sizes and each window's verdict; the index of the chunk after which the reply is
stopped, if any. -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel.stream"
  "logic.inference.ollama_chat.OllamaChatModel.stream"
  "logic.inference.openai_compatible._stop_if_repeating"]
def stopsAt : List (Nat × Bool) → Nat → Nat → Nat → Option Nat
  | [], _, _, _ => none
  | (n, below) :: rest, written, checkedAt, i =>
    let w := written + n
    let (stop, c) := repeating w checkedAt below
    if stop then some i else stopsAt rest w c (i + 1)

/-- DR-084.2: once at least 1,500 characters are written, a window that compresses below 12% at
a check stops the reply there. Checks fall every 300 characters, so "once" is at the next check
point. -/
@[dr_claim "DR-084.c3"]
theorem repeating_window_stops (written checkedAt : Nat) (hw : written ≥ repeatWindow)
    (hc : written - checkedAt ≥ repeatEvery) :
    repeating written checkedAt true = (true, written) ∧
      ∀ (w : Nat) (b : Bool), w < repeatWindow → (repeating w checkedAt b).1 = false := by
  refine ⟨?_, fun w b h => ?_⟩
  · simp [repeating, Nat.not_lt.mpr hw, Nat.not_lt.mpr hc]
  · simp [repeating, h]

/-- The chat model class each registered provider streams through (`registry.py`), and whether
that class's `stream` runs the repetition check (recomputed from the source by a test). -/
def providerModels : List (String × String) :=
  [("ollama", "OllamaChatModel"), ("ollama-cloud", "OllamaChatModel"),
   ("lm-studio", "OpenAICompatibleChatModel"), ("vllm", "OpenAICompatibleChatModel"),
   ("llama-cpp", "OpenAICompatibleChatModel"), ("openai-compatible", "OpenAICompatibleChatModel"),
   ("campus", "OpenAICompatibleChatModel")]

def streamChecksRepetition : List (String × Bool) :=
  [("OpenAICompatibleChatModel", true), ("OllamaChatModel", true)]

def checksRepetition (provider : String) : Bool :=
  ((List.lookup provider providerModels).bind fun m => List.lookup m streamChecksRepetition).getD
    false

/-- Before #69 only the OpenAI-compatible reader checked: `OllamaChatModel` overrides `stream`
with Ollama's native `/api/chat` reader, which had no such check, so on `ollama`, the default
provider, and on `ollama-cloud` a runaway reply ran to the output cap. The old witness of #69,
now: both readers call the shared check, so every provider's stream runs it. -/
theorem ollama_stream_now_checked :
    Providers.Config.defaultProvider = "ollama" ∧ checksRepetition "ollama" = true ∧
      checksRepetition "ollama-cloud" = true ∧ checksRepetition "vllm" = true := by
  decide +kernel

/-- A reply whose every window compresses below 12% (one that keeps repeating itself) is stopped
at some chunk, once at least 1,500 characters are written in all. Before then the check has not run, so nothing has
moved the last check point from 0. -/
theorem stops_once_long_enough :
    ∀ (chunks : List (Nat × Bool)) (written i : Nat), written < repeatWindow →
      (∀ c ∈ chunks, c.2 = true) → written + (chunks.map Prod.fst).sum ≥ repeatWindow →
      (stopsAt chunks written 0 i).isSome = true
  | [], written, _, hw, _, hs => by simp at hs; omega
  | (n, b) :: rest, written, i, hw, hb, hs => by
    have hb' : b = true := hb (n, b) (List.mem_cons_self ..)
    subst hb'
    by_cases h : written + n < repeatWindow
    · have hr : repeating (written + n) 0 true = (false, 0) := by simp [repeating, h]
      simp only [stopsAt, hr]
      exact stops_once_long_enough rest (written + n) (i + 1) h
        (fun c hc => hb c (List.mem_cons_of_mem _ hc))
        (by simp only [List.map_cons, List.sum_cons] at hs; omega)
    · have h' : repeatWindow ≤ written + n := Nat.not_lt.mp h
      have he : repeatEvery ≤ written + n := by
        unfold repeatWindow at h'; unfold repeatEvery; omega
      have hr : repeating (written + n) 0 true = (true, written + n) := by
        simp [repeating, h, he]
      simp [stopsAt, hr]

/-- DR-084.2: "A streamed reply that keeps repeating itself is stopped." Every registered
provider streams through a reader that runs the check (#69), and a reply that keeps repeating
itself is stopped once 1,500 characters are written. -/
@[dr_claim "DR-084.c2"]
theorem every_stream_checks_repetition :
    (∀ p ∈ providerModels, checksRepetition p.1 = true) ∧
      ∀ (chunks : List (Nat × Bool)), (∀ c ∈ chunks, c.2 = true) →
        (chunks.map Prod.fst).sum ≥ repeatWindow → (stopsAt chunks 0 0 0).isSome = true :=
  ⟨by decide +kernel, fun chunks hb hs =>
    stops_once_long_enough chunks 0 0 (by decide) hb (by simpa using hs)⟩

/-- DR-084's amendment for #69: "Ollama's own reader now runs the same check." Ollama's reader
class runs the check, as the OpenAI-compatible one does, and so does every provider that streams
through it. That it is the *same* check is `stopsAt`'s mirroring of both `stream`s (checked by
`test_repeating` on both accumulators) and `readers_share_one_check`. -/
@[dr_claim "DR-084.c13"]
theorem ollama_runs_the_same_check :
    List.lookup "OllamaChatModel" streamChecksRepetition =
        List.lookup "OpenAICompatibleChatModel" streamChecksRepetition ∧
      ∀ p ∈ providerModels, p.2 = "OllamaChatModel" → checksRepetition p.1 = true := by
  decide +kernel

/-- Whether each reader's accumulator is a `_RepetitionCheck` (recomputed from the source by a
test). With `streamChecksRepetition`, which records that each `stream` calls
`_stop_if_repeating`, this is what "share one check" means. -/
structure SharedCheckFacts where
  sseAccumulatorIsRepetitionCheck : Bool
  nativeAccumulatorIsRepetitionCheck : Bool
  /-- Neither accumulator defines its own `repeating`: both run `_RepetitionCheck.repeating`. -/
  sseKeepsSharedRepeating : Bool
  nativeKeepsSharedRepeating : Bool
  deriving DecidableEq, Repr

def sharedCheckFacts : SharedCheckFacts := ⟨true, true, true, true⟩

/-- DR-084's amendment for #69: "Both readers now share one check (`_RepetitionCheck` and
`_stop_if_repeating` in `openai_compatible.py`)." Both accumulators are `_RepetitionCheck`s that
do not override `repeating`, and both readers' `stream` call `_stop_if_repeating`. -/
@[dr_claim "DR-084.c15"]
theorem readers_share_one_check :
    sharedCheckFacts.sseAccumulatorIsRepetitionCheck = true ∧
      sharedCheckFacts.nativeAccumulatorIsRepetitionCheck = true ∧
      sharedCheckFacts.sseKeepsSharedRepeating = true ∧
      sharedCheckFacts.nativeKeepsSharedRepeating = true ∧
      streamChecksRepetition.all (·.2) = true := by
  decide +kernel

/-- What Ollama's accumulator counts for a tool call (recomputed from the source by a test):
`_NativeAccumulator._written_parts` reads each call's `raw_arguments`, and `ToolCall.from_payload`
sets `raw_arguments` of an object to its `json.dumps`. -/
structure NativeArgFacts where
  writtenPartsReadsRawArguments : Bool
  objectArgumentsDumpedAsJson : Bool
  deriving DecidableEq, Repr

@[py_mirror "logic.inference.ollama_chat._NativeAccumulator._written_parts"]
def nativeArgFacts : NativeArgFacts := ⟨true, true⟩

/-- DR-084's amendment for #69: "A tool call Ollama sends whole is counted by its arguments'
JSON text." The count is of characters, which the model abstracts to chunk sizes, so this is
stated over the source facts. -/
@[dr_claim "DR-084.c14"]
theorem ollama_tool_arguments_counted_as_json :
    nativeArgFacts.writtenPartsReadsRawArguments = true ∧
      nativeArgFacts.objectArgumentsDumpedAsJson = true := by
  decide

/-! ## DR-084.3: numbers in errors -/

open AutoSE.Tools.FailedWrite in
/-- DR-084.3: digits in an error result are replaced before the digest; any other result is
digested as it is. -/
@[dr_claim "DR-084.c4"]
theorem error_digits_replaced (content : String) :
    (isErrorResult content = true →
      evidenceText content = String.ofList (subDigits content.toList)) ∧
    (isErrorResult content = false → evidenceText content = content) := by
  constructor <;> intro h <;> simp [evidenceText, h]

open AutoSE.Tools.FailedWrite in
/-- DR-084.3: an error that differs from one already seen only in its numbers is not new
evidence, so it is not progress. -/
@[dr_claim "DR-084.c5"]
theorem number_only_error_not_progress (seen : List (String × String)) (a : String) (c : Call)
    (ha : isErrorResult a = true) (hb : isErrorResult c.result = true)
    (hsame : subDigits a.toList = subDigits c.result.toList)
    (hseen : (c.tool, evidenceText a) ∈ seen) :
    newEvidence seen c = false := by
  simp only [newEvidence, evidenceText, ha, hb, ↓reduceIte] at hseen ⊢
  rw [hsame] at hseen
  simp [hseen]

open AutoSE.Tools.FailedWrite in
example : newEvidence [("process_output", evidenceText "Error: there is no background process 'p473' here")]
    ⟨.other, "process_output", none, "Error: there is no background process 'p474' here", true, true, false, true⟩
    = false := by decide +kernel

/-! ## DR-084.4: the shell check -/

def machineNames : List (List Char) := ["etc".toList, "home".toList, "tmp".toList, "usr".toList]
def onMachine (first : List Char) : Bool := machineNames.contains first

/-- Before #70: DR-084.4 said "… resolves those that start with `/`, `~` or `..`, or follow `cd`,
and refuses only what lands outside the workspace." A word starting with `~` is refused without
being resolved, so a path into a workspace under the home directory is refused although it lands
inside: in the workspace `/home/me/proj`, `cat ~/proj/notes.txt`. Kept as the record of the
finding. -/
theorem home_path_inside_refused_before :
    landsInside (some proj) (comps "home/me" ++ splitSlash "proj/notes.txt".toList) = true ∧
    refuse false onMachine (some proj) proj ["cat", "~/proj/notes.txt"] = some .home := by
  decide +kernel

/-- DR-084.4 (amended, #70): in the workspace `/home/me/proj`, a path that starts with `/` or
contains `..` is judged by where it lands (inside passes, outside is refused), and a word that
starts with `~` is refused without being resolved, wherever it would land. -/
@[dr_claim "DR-084.c6"]
theorem home_path_always_refused :
    refuse false onMachine (some proj) proj ["cat", "/home/me/proj/notes.txt"] = none ∧
    refuse false onMachine (some proj) proj ["cat", "/etc/hosts"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["cat", "sub/../notes.txt"] = none ∧
    refuse false onMachine (some proj) proj ["cat", "../other/x"] = some .parent ∧
    refuse false onMachine (some proj) proj ["cat", "~/proj/notes.txt"] = some .home ∧
    refuse false onMachine (some proj) proj ["cat", "~/other/notes.txt"] = some .home := by
  decide +kernel

/-- `cd` into any directory that lands inside the workspace, whose name is not itself refused as
a word (its candidates and inner pieces), is not refused. The target is a directory, not an
option (`-P`) or a `~` path. -/
theorem cd_inside_allowed (m : List Char → Bool) (root : List (List Char))
    (base : List (List Char)) (t : String) (hop : t ∉ operators)
    (hne : t ≠ "") (hdash : t.toList.head? ≠ some '-') (htilde : t.toList.head? ≠ some '~')
    (hcd' : t ≠ "cd")
    (hword : firstRefusal (refuseWord m (some root) base) (candidates t) = none)
    (hinner : refuseInner m (some root) base t.toList = none)
    (hin : landsInside (some root) (resolve (asParents t.toList true) base) = true) :
    refuse false m (some root) base ["cd", t] = none := by
  have hcd : candidates "cd" = ["cd".toList] := by decide
  have hw : refuseWord m (some root) base "cd".toList = none := by
    simp (config := { decide := true }) [refuseWord, refuseView, asParents, splitSlash]
  have hi : refuseInner m (some root) base "cd".toList = none := by
    simp (config := { decide := true }) [refuseInner, refuseInner.go, pieces]
  have hm : t ≠ "-" := by
    intro h; apply hdash; rw [h]; decide
  have ht : cdTarget [t] = t := by
    simp [cdTarget, hop, hdash]
  simp only [refuse, Bool.false_eq_true, ↓reduceIte, wordsLoop, hcd, firstRefusal, hw, hi, hword,
    hinner]
  simp [cdLoop, ht, hne, hm, htilde, hin, hcd']

/-- DR-084 (consequence): "Execute can check its work with ordinary commands (`cd`, inline
Python, here-documents) without being refused." A `cd` that stays inside, inline Python with a
`/` in it, a grep for `/api`, Python fed through a here-document, and a file written through
`cat` whose text names `/usr/bin/env` (shlex words as Python gives them). -/
@[dr_claim "DR-084.c8"]
theorem ordinary_checks_allowed :
    (∀ (m : List Char → Bool) (root base : List (List Char)) (t : String), t ∉ operators →
      t ≠ "" → t.toList.head? ≠ some '-' → t.toList.head? ≠ some '~' → t ≠ "cd" →
      firstRefusal (refuseWord m (some root) base) (candidates t) = none →
      refuseInner m (some root) base t.toList = none →
      landsInside (some root) (resolve (asParents t.toList true) base) = true →
      refuse false m (some root) base ["cd", t] = none) ∧
    refuse false onMachine (some proj) proj ["python3", "-c", "print(10 / 2)"] = none ∧
    refuse false onMachine (some proj) proj ["grep", "/api", "app.py"] = none ∧
    splitHeredocs (fun t => if t = "python3 - <<'EOF'".toList then ["python3", "-", "<<", "EOF"]
        else ["python3", "-", "<<", "EOF", "\n"])
      "python3 - <<'EOF'\nprint(10 / 2)\nEOF".toList =
      ("python3 - <<'EOF'\n".toList, [("python3", "print(10 / 2)".toList)]) ∧
    refuseCommand (fun t => if t = "python3 - <<'EOF'".toList then ["python3", "-", "<<", "EOF"]
        else ["python3", "-", "<<", "EOF", "\n"]) (fun _ => false) onMachine (some proj) proj 5
      "python3 - <<'EOF'\nprint(10 / 2)\nEOF".toList = none ∧
    refuseCommand (fun t => if t = "cat > a.py <<'EOF'".toList then ["cat", ">", "a.py", "<<", "EOF"]
        else ["cat", ">", "a.py", "<<", "EOF", "\n"]) (fun _ => false) onMachine (some proj) proj 5
      "cat > a.py <<'EOF'\n#!/usr/bin/env python3\nEOF".toList = none := by
  refine ⟨fun m root base t h1 h2 h3 h4 h5 h6 h7 h8 =>
    cd_inside_allowed m root base t h1 h2 h3 h4 h5 h6 h7 h8,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- What the check still refuses: an absolute path, a parent path and a `cd` out of the
workspace, and the home directory. -/
example :
    refuse false onMachine (some proj) proj ["cat", "/etc/passwd"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["cat", "a/../../x"] = some .parent ∧
    refuse false onMachine (some proj) proj ["cd", ".."] = some .parent ∧
    refuse false onMachine (some proj) proj ["cd", "/tmp"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["cd", "-"] = some .cd ∧
    refuse true onMachine (some proj) proj ["ls"] = some .home := by
  decide +kernel

/-! ## DR-084.5: run_command's child process -/

/-- `run_command`'s `subprocess.run` and `BackgroundProcess.launch`'s `Popen` (recomputed from
the source by a test). -/
structure ChildFacts where
  runStdinDevnull : Bool
  runErrorsReplace : Bool
  backgroundStdinDevnull : Bool
  backgroundErrorsReplace : Bool
  deriving DecidableEq, Repr

def childFacts : ChildFacts := ⟨true, true, true, true⟩

/-- DR-084.5: a foreground command gets no terminal input and its output is decoded with
replacement, as a background process's already was. -/
@[dr_claim "DR-084.c10"]
theorem command_reads_no_terminal :
    childFacts.runStdinDevnull = true ∧ childFacts.runErrorsReplace = true ∧
    childFacts.backgroundStdinDevnull = true ∧ childFacts.backgroundErrorsReplace = true := by
  decide

/-! ## DR-083: the rest -/

/-- The prompts, the constructor and the Validate code (recomputed from the source by a test).
Text checks are on whitespace-normalised prompts. -/
structure Dr083Facts where
  /-- `EXECUTE_PROMPT` contains "Nothing checks your work after you". -/
  executeNothingChecks : Bool
  /-- … "check it against the original request, not only the plan". -/
  executeAgainstRequest : Bool
  /-- … "run what you changed and fix what fails". -/
  executeRunAndFix : Bool
  /-- … "Leave no test data or scratch files behind in the user's files". -/
  executeNoScratch : Bool
  /-- … "a later stage will verify". -/
  executeSaysLaterVerify : Bool
  /-- … "finding sent back to you". -/
  executeFindingsParagraph : Bool
  /-- `PLAN_PROMPT` contains "does not exist yet is part of the plan, not a reason to stop". -/
  planMissingFile : Bool
  /-- `staged.py` still raises "has no validation stage to gate on". -/
  initRequiresValidate : Bool
  /-- `STAGES` still has `validate`; `verdict.py` still exists. -/
  validateRegistered : Bool
  verdictModule : Bool
  deriving DecidableEq, Repr

def dr083 : Dr083Facts := ⟨true, true, true, true, false, false, true, false, true, true⟩

/-- DR-083: the run ends when Execute reports. With craft's stages, two stages that nobody
stops are followed by `completed`, having run Plan then Execute. -/
@[dr_claim "DR-083.c3"]
theorem ends_after_execute (o₁ o₂ o₃ : Staged.Obs) (os : List Staged.Obs)
    (h₁ : o₁.stopRequested = false) (h₂ : o₂.stopRequested = false) :
    let r := Staged.run [.plan, .execute] {} (o₁ :: o₂ :: o₃ :: os) {}
    r.1 = .completed ∧ r.2.route = [.plan, .execute] := by
  simp [Staged.run, Staged.overBudget, h₁, h₂]

/-- DR-083: the constructor no longer requires Validate; with none in the list the runner
completes after its last stage (forge's three stages here). -/
@[dr_claim "DR-083.c4"]
theorem no_validate_required (o₁ o₂ o₃ o₄ : Staged.Obs) (os : List Staged.Obs)
    (h₁ : o₁.stopRequested = false) (h₂ : o₂.stopRequested = false)
    (h₃ : o₃.stopRequested = false) :
    dr083.initRequiresValidate = false ∧
    (Staged.run [.design, .plan, .execute] {} (o₁ :: o₂ :: o₃ :: o₄ :: os) {}).1 =
      .completed := by
  refine ⟨rfl, ?_⟩
  simp [Staged.run, Staged.overBudget, h₁, h₂, h₃]

/-- DR-083: Execute's prompt says nothing checks the work after it, to check against the
original request by running what changed and fixing what fails, and to leave no test data. -/
@[dr_claim "DR-083.c5"]
theorem execute_checks_own_work :
    dr083.executeNothingChecks = true ∧ dr083.executeAgainstRequest = true ∧
    dr083.executeRunAndFix = true ∧ dr083.executeNoScratch = true := by decide

/-- DR-083: no later stage is promised, and the paragraph about Validate's findings is gone. -/
@[dr_claim "DR-083.c6" "DR-083.c9"]
theorem no_later_check_promised :
    dr083.executeSaysLaterVerify = false ∧ dr083.executeFindingsParagraph = false := by decide

/-- DR-083: Plan's sentence on a file that does not exist yet. -/
@[dr_claim "DR-083.c7"]
theorem plan_missing_file_sentence : dr083.planMissingFile = true := by decide

/-- DR-083: the Validate stage is left in place, unused: still registered, its verdict module
still there, and in no tier's stage list. -/
@[dr_claim "DR-083.c8"]
theorem validate_left_unused :
    dr083.validateRegistered = true ∧ dr083.verdictModule = true ∧
    (Pipeline.Facts.tierSpecStages.all fun t => !t.2.contains "validate") = true := by
  decide

end AutoSE.SmallModels
