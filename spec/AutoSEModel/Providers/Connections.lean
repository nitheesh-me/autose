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

/-- A provider's row, as far as the probe decides it.
py_state logic.connections.Connection: provider=-(one row per provider; the model takes one provider at a time), description=-(the registry's text, copied as it is), is_local=-(the registry's flag, copied as it is), requires_api_key=-(an input of `connection`, `requiresKey`, copied as it is), key=-(the masked view of the stored key, which the page shows; `connection` takes the key itself), base_url=-(an input of `connection`, `url`, copied as it is), serves_requested_window=-(the registry's flag, copied as it is) -/
structure Row where
  reachable : Bool
  models : List String
  error : String
  deriving DecidableEq, Repr

/-- `Connection.usable`: a listing was attempted and answered, and it holds a model. -/
@[py_mirror "logic.connections.Connection.usable"]
def Row.usable (r : Row) : Bool := r.reachable && !r.models.isEmpty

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
