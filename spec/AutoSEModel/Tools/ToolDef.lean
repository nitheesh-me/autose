/-
A model-callable tool (`src/logic/common/tool.py`): `Tool.__call__`, `Tool.clone`,
`Tool.to_openai_schema` and `tools_schema`.

What is modelled: the schema as JSON (the parameters' JSON Schema passes through as it is), the
handler and its precheck as names, and which handler and precheck a clone gets. What is
abstracted: what a handler does (an oracle from the call's arguments to its text), and the
copying of containers, which the Python tests check by identity (`is not`).
-/
import Lean.Data.Json
import AutoSEModel.Trace

namespace AutoSE.Tools.ToolDef
open Lean

/-- `Tool`.
py_state logic.common.tool.Tool: fn=handler -/
structure ToolDef where
  name : String
  description : String
  /-- The JSON Schema `properties` mapping, as given. -/
  parameters : Json
  required : List String
  /-- The handler, by name. -/
  handler : String
  /-- The handler's own refusal, by name, if it has one. -/
  precheck : Option String
  deriving Inhabited

/-- `Tool.__call__(**kwargs)`: the handler's answer to the arguments. -/
@[py_mirror "logic.common.tool.Tool.__call__"]
def ToolDef.call {α β : Type} (run : String → α → β) (t : ToolDef) (args : α) : β :=
  run t.handler args

/-- A replacement handler for `clone`: its name, whether its class defines a callable
`precheck`, and that precheck's name. -/
structure Replacement where
  handler : String
  classHasPrecheck : Bool
  precheck : Option String

/-- `Tool.clone(fn)`: the same schema; the replacement's handler when one is given, and its
precheck when its class defines one, else the tool's own. -/
@[py_mirror "logic.common.tool.Tool.clone"]
def ToolDef.clone (t : ToolDef) : Option Replacement → ToolDef
  | none => t
  | some r => { t with handler := r.handler,
                       precheck := if r.classHasPrecheck then r.precheck else t.precheck }

/-- `Tool.to_openai_schema()`. -/
@[py_mirror "logic.common.tool.Tool.to_openai_schema"]
def ToolDef.schema (t : ToolDef) : Json :=
  Json.mkObj [("type", "function"),
    ("function", Json.mkObj [("name", toJson t.name), ("description", toJson t.description),
      ("parameters", Json.mkObj [("type", "object"), ("properties", t.parameters),
        ("required", toJson t.required)])])]

/-- `tools_schema(tools)`: each tool's schema, in order (a mapping's values in its order). -/
@[py_mirror "logic.common.tool.tools_schema"]
def toolsSchema (tools : List ToolDef) : Json := toJson (tools.map ToolDef.schema)

/-- A clone without a replacement is the tool itself; with one, the schema is unchanged. -/
theorem clone_keeps_schema (t : ToolDef) (r : Option Replacement) :
    (t.clone r).schema.compress = t.schema.compress := by
  cases r <;> rfl

end AutoSE.Tools.ToolDef
