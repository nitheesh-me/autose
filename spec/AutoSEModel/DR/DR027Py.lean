/-
DR-027 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.ValueLemmas
import PyExtracted.Src.Tui.Headless

namespace AutoSE.DR.DR_027

/-- DR-027.c2 on the extracted `_event`: "Events pass through as data rather than being
interpreted." Each `event` line carries the event's type, message, data and timestamp as they
are: nothing is dropped, renamed or worded. -/
@[dr_claim "DR-027.c2"]
theorem extracted_event_passes_through (e : Py.«logic».«common».«events».«Event») :
    Py.«tui».«headless».«_event» e = pure (Py.Dict.ofList
      [("type", Py.toValue "event"), ("event", Py.toValue e.«type»),
       ("message", Py.toValue e.«message»),
       ("data", Py.toValue (Py.Dict.ofList (e.«data».entries.map fun (k, v) => (Py.Value.str k, v)))),
       ("timestamp", Py.toValue e.«timestamp»)]) := by
  simp [Py.«tui».«headless».«_event», Py.fromValue_toValue_dict]

end AutoSE.DR.DR_027
