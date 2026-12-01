/-
Every provider, probed in parallel (DR-036): `logic.connections.list_connections` and
`_connection`. The probe is an oracle: it answers with a `DetectedRuntime`, or raises.
-/
import AutoSEModel.Trace

namespace AutoSE.Providers.Connections

inductive Probe where
  /-- `probe_runtime` returned: reachable, the models, and its error text. -/
  | answered (reachable : Bool) (models : List String) (error : String)
  /-- `probe_runtime` raised, with this message. -/
  | raised (message : String)
  deriving DecidableEq, Repr

structure Row where
  reachable : Bool
  models : List String
  error : String
  deriving DecidableEq, Repr

/-- One provider's row and whether it was contacted. `url` is the address after
`rstrip("/")`, `key` the resolved key (stored, environment, or configured). -/
@[py_mirror "logic.connections._connection" "logic.connections.list_connections"]
def connection (url : String) (requiresKey : Bool) (key : String) (probe : Probe) : Row × Bool :=
  if url = "" then (⟨false, [], "no conventional address; set a base_url to use it"⟩, false)
  else if requiresKey && key == "" then (⟨false, [], "add an API key to list its models"⟩, false)
  else match probe with
    | .answered r ms e => (⟨r, ms, e⟩, true)
    -- `list_connections`' `one` turns anything raised into a row.
    | .raised m => (⟨false, [], "could not be checked: " ++ m⟩, true)

/-- A provider that raises is a row with an error; one that needs a key and has none is not
contacted at all. -/
@[dr_claim "DR-036.c9"]
theorem failing_is_a_row_keyless_not_contacted (url : String) (requiresKey : Bool) (key : String)
    (probe : Probe) :
    ((connection url requiresKey key probe).2 = true → requiresKey = true → key ≠ "") ∧
    (∀ m, (connection url requiresKey key probe).2 = true → probe = .raised m →
      (connection url requiresKey key probe).1 = ⟨false, [], "could not be checked: " ++ m⟩) ∧
    (∀ ms e, (connection url requiresKey key probe).2 = true → probe = .answered false ms e →
      (connection url requiresKey key probe).1.reachable = false ∧
      (connection url requiresKey key probe).1.error = e) := by
  unfold connection
  by_cases hu : url = ""
  · simp [hu]
  · by_cases hk : (requiresKey && key == "") = true
    · simp [hu, hk]
    · simp only [hu, hk, ite_false]
      refine ⟨fun _ hr he => ?_, fun m _ hp => by simp [hp], fun ms e _ hp => by simp [hp]⟩
      simp [hr, he] at hk

end AutoSE.Providers.Connections
