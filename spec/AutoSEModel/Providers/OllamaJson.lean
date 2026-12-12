/-
JSON entry points for `autose-model` (`spec/Main.lean`), used by
`tests/model/test_differential_ollama.py`: Ollama's stream and retried request
(`Providers.OllamaStream`) and `loaded_window` (`Providers.OllamaLoaded`). Attempts are encoded as
for `providers_stream` (`Providers.Json.attempt`).
-/
import Lean
import AutoSEModel.Providers.Json
import AutoSEModel.Providers.OllamaStream
import AutoSEModel.Providers.OllamaLoaded

namespace AutoSE.Providers.OllamaJson
open Lean
open Network OllamaStream OllamaLoaded
open Providers.Json (str strs bool optStr attempt oracle errJson)

def oerrJson : Option OErr → Json
  | none => Json.null
  | some .malformedToolCall => "malformed_tool_call"
  | some (.net e) => errJson (some e)

/-- `{"phase": "error_line", "hints": [...]}`, or any attempt `providers_stream` takes. -/
def first (j : Json) : Except String First := do
  match ← str j "phase" with
  | "error_line" => return .errorLine (← strs j "hints")
  | _ => return .net (← attempt j)

def optInt (j : Json) (k : String) : Except String (Option Int) :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure none
  | .ok v => v.getInt? |>.map some

def entry (j : Json) : Except String PsEntry := do
  return { name := ← optStr j "name", model := ← optStr j "model", length := ← optInt j "length",
           size := ← optInt j "size", vram := ← optInt j "vram" }

def loadedJson : Option Loaded → Json
  | none => Json.null
  | some (len, gpu) => Json.mkObj [("length", toJson len), ("gpu", match gpu with
      | none => Json.null
      | some (v, s) => toJson [v, s])]

def evalFn (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "ollama_post" =>
    let run := opost (← oracle j "attempts") (← bool j "reached")
    return Json.mkObj [("result", oerrJson run.result), ("sleeps", toJson run.sleeps),
      ("attempts", toJson run.attempts)]
  | "ollama_stream" =>
    return oerrJson (ostream (← bool j "reached") (← first (← j.getObjVal? "first"))
      (← oracle j "attempts"))
  | "ollama_loaded_window" =>
    -- `ps`: the `/api/ps` entries, or `null` when the request fails.
    let ps : Option (List PsEntry) ← match j.getObjVal? "ps" with
      | .ok Json.null | .error _ => pure none
      | .ok v => do pure (some (← (← v.getArr?).toList.mapM entry))
    let (found, paths) := loadedWindow (fun p => if p = "/api/ps" then ps else none)
      (← str j "name")
    return Json.mkObj [("window", loadedJson found), ("paths", toJson paths)]
  | _ => throw s!"unknown function {fn}"

end AutoSE.Providers.OllamaJson
