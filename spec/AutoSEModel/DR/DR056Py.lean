/-
DR-056 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Persistence

namespace AutoSE.DR.DR_056

/-- "each waiting request's id, prompt, tier and when it was queued." (DR-056.c10): a stored
queued request is exactly those four fields. -/
@[dr_claim "DR-056.c10"]
theorem queued_request_fields (q : Py.«logic».«persistence».«QueuedRequest») :
    Py.«logic».«persistence».«QueuedRequest».«to_dict» q =
      pure (Py.Dict.ofList [("id", Py.toValue q.«id»), ("prompt", Py.toValue q.«prompt»),
        ("tier", Py.toValue q.«tier»), ("queued_at", Py.toValue q.«queued_at»)]) := rfl

end AutoSE.DR.DR_056
