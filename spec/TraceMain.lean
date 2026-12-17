/-
`lake exe trace` — print every traceability tag in the model as JSON, with the axioms each
tagged declaration depends on. `scripts/trace.py` consumes this.
-/
import Lean
import AutoSEModel

open Lean

def tagJson : AutoSE.Trace.Tag → Json
  | .mirror py => Json.mkObj [("kind", "mirror"), ("python", py)]
  | .claim id => Json.mkObj [("kind", "claim"), ("claim", id)]
  | .refutes id issue =>
    Json.mkObj [("kind", "refutes"), ("claim", id),
                ("issue", match issue with | some n => toJson n | none => Json.null)]
  | .refines py => Json.mkObj [("kind", "refines"), ("python", py)]

unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `AutoSEModel }] {} (loadExts := true)
  let entries := AutoSE.Trace.entries env
  let mut out : Array Json := #[]
  for e in entries do
    let ctx : Core.Context := { fileName := "<trace>", fileMap := default }
    let st : Core.State := { env }
    let (axs, _) ← (Lean.collectAxioms (m := CoreM) e.decl).toIO ctx st
    let module := match env.getModuleIdxFor? e.decl with
      | some idx => toString env.header.moduleNames[idx.toNat]!
      | none => "AutoSEModel"
    let isTheorem := match env.find? e.decl with
      | some (.thmInfo _) => true
      | _ => false
    -- The constants its statement names (a bridge must name both sides: scripts/trace.py).
    let consts : Array String := match env.find? e.decl with
      | some ci => ci.type.getUsedConstants.map toString
      | none => #[]
    out := out.push <| Json.mkObj [
      ("decl", toString e.decl), ("module", module), ("theorem", isTheorem),
      ("tag", tagJson e.tag),
      ("axioms", toJson (axs.map toString)),
      ("sorry", axs.contains ``sorryAx), ("consts", toJson consts)]
  IO.println (Json.pretty (Json.arr out))
