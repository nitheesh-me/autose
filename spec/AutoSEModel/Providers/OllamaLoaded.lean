/-
The window a model is loaded with now, as Ollama reports it (DR-059): `OllamaCatalog.loaded_window`
and `_loaded` (`src/logic/inference/ollama.py`).

The HTTP fetch is an oracle: `fetch path` is what `fetch_json(f"{root}{path}")` gives `_loaded`,
the `/api/ps` entries, or `none` when it raised or `models` is not a list (`_loaded` swallows both
as "nothing loaded"). Each request is recorded, so what the code asks the server for is part of the
result. An entry keeps the fields `_loaded` reads; each is read as `Context.Advice.loadedEntry`
does (DR-022, DR-034). The result has the shape `Context.Window.matchLoaded` takes as `loaded`.
-/
import AutoSEModel.Trace
import AutoSEModel.Context.Advice

namespace AutoSE.Providers.OllamaLoaded
open AutoSE.Context.Advice (loadedEntry)

/-- One `/api/ps` entry (a JSON object); an absent field is `none`. -/
structure PsEntry where
  name : Option String := none
  model : Option String := none
  length : Option Int := none     -- `context_length`
  size : Option Int := none
  vram : Option Int := none       -- `size_vram`, when it is a number
  deriving DecidableEq, Repr, Inhabited

/-- A served window and its GPU share, as `loadedEntry` gives it. -/
abbrev Loaded := Nat × Option (Nat × Nat)

/-- Python truthiness of an optional string. -/
def nonEmpty : Option String → Option String
  | some s => if s = "" then none else some s
  | none => none

/-- `entry.get("name") or entry.get("model")`, kept only when truthy. -/
def entryName (e : PsEntry) : Option String :=
  match nonEmpty e.name with
  | some n => some n
  | none => nonEmpty e.model

/-- The dict `_loaded` builds, in insertion order (a later entry of the same name replaces an
earlier one, which `lookup` honours by reading the last). -/
def table (es : List PsEntry) : List (String × Loaded) :=
  es.filterMap fun e => match entryName e, loadedEntry e.length e.size e.vram with
    | some n, some l => some (n, l)
    | _, _ => none

/-- `dict.get`: the value last assigned to `k`. -/
def lookup (k : String) (t : List (String × Loaded)) : Option Loaded :=
  (t.reverse.find? (·.1 = k)).map (·.2)

/-- A request the catalog made, and the oracle that answers it. -/
abbrev Fetch := String → Option (List PsEntry)

/-- `_loaded`: one request, for `/api/ps`. -/
@[py_mirror "logic.inference.ollama.OllamaCatalog._loaded"]
def loaded (fetch : Fetch) : List (String × Loaded) × List String :=
  (match fetch "/api/ps" with
   | some es => table es
   | none => [], ["/api/ps"])

/-- `loaded_window(name)`: what `_loaded` says about `name`, or about `name:latest` when the
name carries no tag. Returns the window (`none`: not loaded, or unknown) and the paths requested. -/
@[py_mirror "logic.inference.ollama.OllamaCatalog.loaded_window"]
def loadedWindow (fetch : Fetch) (name : String) : Option Loaded × List String :=
  let (t, paths) := loaded fetch
  let found := match lookup name t with
    | some l => some l
    | none => if name.toList.contains ':' then none else lookup (name ++ ":latest") t
  (found, paths)

/-- The model-call endpoints of Ollama's native and OpenAI-compatible APIs. -/
def modelCalls : List String :=
  ["/api/chat", "/api/generate", "/api/embed", "/api/embeddings", "/v1/chat/completions",
   "/v1/completions"]

/-- DR-059: "Ollama implements it with `/api/ps` alone: one small request, no model call."
Whatever the server answers (or if it cannot be reached), `loaded_window` makes exactly one
request, for `/api/ps`, and so none to an endpoint that runs the model; the answer is the
`/api/ps` entry for the name, or for its `:latest` when the name has no tag. -/
@[dr_claim "DR-059.c8"]
theorem loaded_window_ps_alone (fetch : Fetch) (name : String) :
    (loadedWindow fetch name).2 = ["/api/ps"] ∧
    (∀ p ∈ (loadedWindow fetch name).2, p ∉ modelCalls) ∧
    (loadedWindow fetch name).1 =
      (match lookup name (loaded fetch).1 with
       | some l => some l
       | none => if name.toList.contains ':' then none
                 else lookup (name ++ ":latest") (loaded fetch).1) := by
  refine ⟨rfl, ?_, rfl⟩
  intro p hp
  have : p = "/api/ps" := by simpa [loadedWindow, loaded] using hp
  subst this; decide

/-- `qwen3` finds `qwen3:latest`; `qwen3:8b` does not fall back; the exact name wins; an
unreachable server is "not loaded". -/
def demoPs : Fetch := fun _ => some [{ name := some "qwen3:latest", length := some 8192 },
  { model := some "llama3", length := some 4096, size := some 10, vram := some 5 }]

example :
    loadedWindow demoPs "qwen3" = ((some (8192, none) : Option Loaded), ["/api/ps"]) ∧
    loadedWindow demoPs "qwen3:8b" = ((none : Option Loaded), ["/api/ps"]) ∧
    loadedWindow demoPs "llama3" = ((some (4096, some (5, 10)) : Option Loaded), ["/api/ps"]) ∧
    loadedWindow (fun _ => none) "qwen3" = ((none : Option Loaded), ["/api/ps"]) := by
  decide +kernel

end AutoSE.Providers.OllamaLoaded
