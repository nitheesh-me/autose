/-
Traceability tags that link the Lean model to AutoSE's Decision Records and Python code.

* `@[py_mirror "logic.tiers.ratchet"]` on a definition: this definition models that Python
  function or class, written as the qualified name under `src/`.
* `@[dr_claim "DR-003.c1"]` on a theorem: the theorem proves that DR claim of the model.
* `@[dr_refutes "DR-017.c4"]` on a theorem: the theorem proves the negation of the claim, with
  a concrete witness, about the model of the code as written. The GitHub issue number is added
  as `@[dr_refutes "DR-017.c4" 12]` once the issue is filed; a privately reported finding names
  its security advisory instead, as an extra string: `@[dr_refutes "DR-048.c4" "GHSA-…"]`.
* `@[py_refines "logic.tiers.ratchet"]` on a theorem: a bridge — the function translated
  mechanically from that Python (`spec/PyExtracted`) computes what its `py_mirror` here does, so
  the claims proved of the mirror hold of the translated code.

`lake exe trace` dumps every tag together with the axioms each tagged declaration depends on,
so `scripts/trace.py` can derive coverage and reject a "proved" claim that rests on `sorryAx`.
-/
import Lean

namespace AutoSE.Trace
open Lean

inductive Tag where
  | mirror (python : String)
  | claim (id : String)
  | refutes (id : String) (issue : Option Nat)
  | refines (python : String)
  deriving Inhabited, Repr

structure Entry where
  decl : Name
  tag : Tag
  deriving Inhabited, Repr

initialize traceExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrays => arrays.foldl (· ++ ·) #[]
  }

syntax (name := py_mirror) "py_mirror " str+ : attr
syntax (name := dr_claim) "dr_claim " str+ : attr
syntax (name := dr_refutes) "dr_refutes " str+ (num)? : attr
syntax (name := py_refines) "py_refines " str+ : attr

private def strings (stx : Syntax) : Array String :=
  stx[1].getArgs.filterMap (·.isStrLit?)

private def record (decl : Name) (tag : Tag) : AttrM Unit :=
  modifyEnv (traceExt.addEntry · { decl, tag })

initialize
  registerBuiltinAttribute {
    name := `py_mirror
    descr := "this definition models the named Python function or class"
    add := fun decl stx _ => do
      for s in strings stx do record decl (.mirror s)
  }
  registerBuiltinAttribute {
    name := `dr_claim
    descr := "this theorem proves the named Decision Record claim(s) of the model"
    add := fun decl stx _ => do
      for s in strings stx do record decl (.claim s)
  }
  registerBuiltinAttribute {
    name := `dr_refutes
    descr := "this theorem refutes the named Decision Record claim on the model of the code"
    add := fun decl stx _ => do
      let issueNo := if stx[2].getNumArgs > 0 then stx[2][0].isNatLit? else none
      for id in strings stx do record decl (.refutes id issueNo)
  }
  registerBuiltinAttribute {
    name := `py_refines
    descr := "this theorem shows the extracted Python function computes what its mirror does"
    add := fun decl stx _ => do
      for s in strings stx do record decl (.refines s)
  }

def entries (env : Environment) : Array Entry :=
  traceExt.getState env

end AutoSE.Trace
