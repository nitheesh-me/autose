/-
DR-033 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import PyExtracted.Src.Gui.Bridge

namespace AutoSE.DR.DR_033

open Py Py.Effects

/-- A retained frame: its id and payload. -/
abbrev Entry := Int × Py.Dict String Py.Value

/-- A call puts a frame on a subscriber's queue only if the frame is newer than `since`. -/
def OnlyNewer (since : Int) (c : Py.Call) : Prop :=
  c.name = "queue.Queue.put_nowait" → ∃ q, ∃ e : Entry, c.args = [q, toValue e] ∧ since < e.1

/-- An outside object's `__str__` is not a queue put. -/
theorem str_call_ne (cls : String) : cls ++ ".__str__" ≠ "queue.Queue.put_nowait" := by
  intro h
  have := congrArg (fun s => s.toList.reverse.head?) h
  simp at this

theorem onlyNewer_str (since : Int) (cls : String) (args : List Value) :
    OnlyNewer since ⟨cls ++ ".__str__", args⟩ := fun h => absurd h (str_call_ne cls)

/-- DR-033.c5 on the extracted `_Bus.subscribe`, the half that replay draws nothing twice: whatever
the oracle answers (the retained history, the queue), every frame it puts on the new subscriber's
queue is newer than `since`, the last frame the browser drew. -/
@[dr_claim "DR-033.c5"]
theorem subscribe_replays_newer (self : Value) (since : Int) :
    Triple (fun _ => True) (Py.«gui».«bridge».«_Bus».«subscribe» self since) (fun _ => True)
      (OnlyNewer since) := by
  unfold Py.«gui».«bridge».«_Bus».«subscribe»
  have lit : ∀ (n : String) (a : List Value), n ≠ "queue.Queue.put_nowait" → OnlyNewer since ⟨n, a⟩ :=
    fun n a hn h => absurd h hn
  have hstr := onlyNewer_str since
  have sub : ∀ o, Triple (fun _ => True) (Py.«gui».«bridge».«_Subscriber».«__init__» o)
      (fun _ => True) (OnlyNewer since) := fun o => by
    unfold Py.«gui».«bridge».«_Subscriber».«__init__»
    exact triple_seq (triple_seq (triple_ext _ _ (lit _ _ (by decide))) fun v =>
      triple_of_silent (silent_setAttr _ _ _)) fun _ =>
      triple_seq (triple_of_silent (silent_setAttr _ _ _)) fun _ => triple_pure _ trivial
  have berr : ∀ o, Triple (fun _ => True)
      (Py.«gui».«bridge».«BridgeError».«__init__» o "too many dashboards are connected to this session" 503)
      (fun _ => True) (OnlyNewer since) := fun o => by
    unfold Py.«gui».«bridge».«BridgeError».«__init__»
    exact triple_seq (triple_of_silent (silent_setAttr _ _ _)) fun _ =>
      triple_seq (triple_of_silent (silent_setAttr _ _ _)) fun _ => triple_pure _ trivial
  have subs : Triple (fun _ => True) (do
      let v2 ← Py.getAttr self "_subscribers"
      (fromValue v2 : M (List Value))) (fun _ => True) (OnlyNewer since) :=
    triple_seq (triple_of_silent (silent_getAttr _ _)) fun v => quiet_list quiet_value v _ _
  have hist : Triple (fun _ => True) (do
        let v6 ← (do let v5 ← Py.getAttr self "_history"; Py.ext "collections.deque.__iter__" [v5])
        (fromValue v6 : M (List Entry))) (fun _ => True) (OnlyNewer since) :=
    triple_seq (triple_seq (triple_of_silent (silent_getAttr _ _)) fun v5 =>
      triple_ext _ _ (lit _ _ (by decide))) fun v6 =>
        quiet_list (quiet_prod quiet_int (quiet_dict quiet_string quiet_value)) v6 _ _
  have loop : ∀ (sub : Value) (l : List Entry), Triple (fun _ => True) (
      forIn l PUnit.unit fun (entry : Entry) _ =>
        if decide (entry.fst > since) = true then do
          tryCatch (do
              let _ ← (do
                let v9 ← (do let v8 ← Py.getAttr sub "frames"; Py.ext "queue.Queue.put_nowait" [v8, toValue entry])
                (fromValue v9 : M Unit))
              pure ())
            (fun e7 => if e7.isa "Full" = true then Py.setAttr sub "lagged" (toValue true) else throw e7)
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) (fun _ => True) (OnlyNewer since) := fun sub l => by
    refine triple_forIn _ (fun entry _ => ?_) _ _
    split
    · rename_i hgt
      refine triple_seq (triple_tryCatch ?_ fun e7 => ?_) fun _ => triple_pure _ trivial
      · refine triple_seq (triple_seq (triple_seq (triple_of_silent (silent_getAttr _ _)) fun v8 =>
          triple_ext _ _ ?_) fun v9 => quiet_unit v9 _ _) fun _ => triple_pure _ trivial
        intro _
        exact ⟨_, entry, rfl, by simpa using hgt⟩
      · split
        · exact triple_of_silent (silent_setAttr _ _ _)
        · exact triple_throw _
    · exact triple_pure _ trivial
  refine triple_bind (Q := fun _ => True) (triple_seq (triple_of_silent (silent_alloc _)) fun o =>
    triple_seq (sub o) fun _ => triple_pure _ trivial) fun sub _ => ?_
  refine triple_seq (triple_of_silent (silent_getAttr _ _)) fun cm => ?_
  refine triple_seq (triple_ext _ _ (lit _ _ (by decide))) fun _ => ?_
  refine triple_seq (triple_of_silent silent_token) fun tok => ?_
  refine triple_seq (triple_tryFinally (triple_tryCatch ?_ fun e1 => ?_) ?_) fun _ => triple_pure _ trivial
  · refine triple_bind (Q := fun _ => True) (triple_seq (triple_seq subs fun l =>
      triple_weaken (triple_of_eq_pure (Py.len_list l)) (fun _ _ => trivial) (fun _ h => h)) fun _ => triple_pure _ trivial) fun d _ => ?_
    split
    · refine triple_seq ?_ fun _ => triple_seq hist fun l => triple_seq (loop sub l) fun _ =>
        triple_seq (triple_seq (triple_seq (triple_seq subs fun _ => triple_pure _ trivial) fun _ =>
          triple_pure _ trivial) fun v => triple_of_silent (silent_setAttr _ _ _)) fun _ =>
          triple_pure _ trivial
      exact triple_seq (triple_of_silent (silent_alloc _)) fun o =>
        triple_seq (triple_of_silent (silent_setAttr _ _ _)) fun _ =>
        triple_seq (berr o) fun _ => triple_raiseObj _ _ _ hstr
    · exact triple_seq hist fun l => triple_seq (loop sub l) fun _ =>
        triple_seq (triple_seq (triple_seq (triple_seq subs fun _ => triple_pure _ trivial) fun _ =>
          triple_pure _ trivial) fun v => triple_of_silent (silent_setAttr _ _ _)) fun _ =>
          triple_pure _ trivial
  · refine triple_seq (triple_of_silent (silent_markExited _)) fun _ => ?_
    refine triple_bind (triple_ext _ _ (lit _ _ (by decide))) fun r _ => ?_
    split
    · exact triple_throw _
    · exact triple_pure _ trivial
  · refine triple_bind (triple_of_silent (silent_exitedQ _)) fun b _ => ?_
    split
    · exact triple_seq (triple_ext _ _ (lit _ _ (by decide))) fun _ => triple_pure _ trivial
    · exact triple_pure _ trivial

end AutoSE.DR.DR_033
