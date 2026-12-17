/-
DR-033 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.DR.DR021Py
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import AutoSEModel.Py.TraceLogic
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
    exact triple_seq (triple_seq (triple_seq (triple_seq (triple_seq
      (DR_021.triple_setting _ _ _) fun v => quiet_int v _ _) fun _ => triple_pure _ trivial)
      fun _ => triple_ext _ _ (lit _ _ (by decide))) fun v =>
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
      triple_weaken (triple_of_eq_pure (Py.len_list l)) (fun _ _ => trivial) (fun _ h => h)) fun _ =>
      triple_seq (triple_seq (DR_021.triple_setting _ _ _) fun v => quiet_int v _ _) fun _ =>
        triple_pure _ trivial) fun d _ => ?_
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

section
open Py.Trace

/-- The frame a call puts on a subscriber's queue, if it is a put. -/
def putArg (ev : Ev) : Option Value :=
  if ev.1.name = "queue.Queue.put_nowait" then ev.1.args[1]? else none
/-- The frames put, in order. -/
def puts (evs : List Ev) : List Value := evs.filterMap putArg

/-- The lock's `__exit__`, called with an exception, said to swallow it (CPython's never does). -/
def Swallowed (evs : List Ev) : Prop :=
  ∃ ev ∈ evs, ev.1.name = "_thread.LockType.__exit__" ∧ (∃ c s, ev.1.args = [c, .str s]) ∧
    ∃ v, ev.2 = some (.ret v) ∧ v.truthy = true

/-- An oracle answer that casts to the list of frames `hs`. -/
def Decodes (v : Value) (hs : List Entry) : Prop :=
  ∃ w w', Py.run (fromValue v : M (List Entry)) w = some (.ok hs, w')

/-- The history the oracle gave, and the puts were exactly its frames newer than `since`, in order. -/
def Replayed (since : Int) (evs : List Ev) : Prop :=
  ∃ ev ∈ evs, ∃ v hs, ev.1.name = "collections.deque.__iter__" ∧ ev.2 = some (.ret v) ∧
    Decodes v hs ∧ puts evs = (hs.filter fun e => decide (e.1 > since)).map toValue

/-- A computation whose exceptions are never `queue.Full`. -/
def NoFull {α} (m : M α) : Prop :=
  ∀ w e w', Py.run m w = some (.error e, w') → e.isa "Full" = false

theorem noFull_getAttr (r : Value) (a : String) : NoFull (Py.getAttr r a) := by
  intro w e w' h
  unfold Py.getAttr at h
  cases r
  all_goals first
    | (simp only [Py.noAttribute, Py.builtinRaise, Py.raise, run_throw] at h; cases h; rfl)
    | skip
  rename_i cls a'
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · split at h
    · rw [run_pure] at h; cases h
    · simp only [Py.noAttribute, Py.builtinRaise, Py.raise, run_throw] at h; cases h; rfl
  · simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h; rfl

theorem tt_still_nf {α} {G : List (String × Value) → Prop} {m : M α} {R : Except Exc α → List Ev → Prop}
    (hs : Still m) (hn : NoFull m) (hok : ∀ a, R (.ok a) [])
    (herr : ∀ e, e.isa "Full" = false → R (.error e) []) : TT G m R := by
  intro w hw r w' hrun
  obtain ⟨h1, h2, h3⟩ := hs w r w' hrun
  refine ⟨by rw [h1]; exact hw, [], ⟨by simp [h2], by simp [h3]⟩, ?_⟩
  cases r with
  | ok a => exact hok a
  | error e => exact herr e (hn w e w' hrun)

theorem puts_append (a b : List Ev) : puts (a ++ b) = puts a ++ puts b := by
  simp [puts, List.filterMap_append]

theorem puts_put (q : Value) (e : Entry) (ans : Option Answer) :
    puts [(⟨"queue.Queue.put_nowait", [q, toValue e]⟩, ans)] = [toValue e] := by
  simp [puts, putArg]

/-- The put of one frame happened (its answer may be an exception, which must not be `Full`
unless the put was made). -/
def PutOne {α} (e : Entry) (r : Except Exc α) (evs : List Ev) : Prop :=
  (∀ a, r = .ok a → puts evs = [toValue e]) ∧
  (∀ ex, r = .error ex → ex.isa "Full" = true → puts evs = [toValue e])

theorem put_block (sub : Value) (e : Entry) :
    TT (fun _ => True) (do
      let _ ← (do
        let v9 ← (do let v8 ← Py.getAttr sub "frames"; Py.ext "queue.Queue.put_nowait" [v8, toValue e])
        (fromValue v9 : M Unit))
      pure ()) (PutOne e) := by
  have hY : TT (fun _ => True)
      (do let v8 ← Py.getAttr sub "frames"; Py.ext "queue.Queue.put_nowait" [v8, toValue e])
      (PutOne e) := by
    refine tt_bind (R1 := fun (r : Except Exc Value) e2 => e2 = [] ∧
        ∀ ex, r = .error ex → ex.isa "Full" = false) ?_ ?_ ?_
    · exact tt_still_nf (still_getAttr _ _) (noFull_getAttr _ _) (fun _ => ⟨rfl, fun _ h => (by cases h)⟩)
        (fun ex hex => ⟨rfl, fun _ h => by cases h; exact hex⟩)
    · intro ex evs h
      refine ⟨fun _ h' => (by cases h'), fun ex' h' hf => ?_⟩
      cases h'; rw [h.2 ex rfl] at hf; cases hf
    · intro v8 e1 h1
      obtain ⟨rfl, -⟩ := h1
      have hp : ∀ ans, puts ([] ++ [((⟨"queue.Queue.put_nowait", [v8, toValue e]⟩ : Call), ans)]) =
          [toValue e] := fun ans => by rw [List.nil_append, puts_put]
      exact tt_ext _ _ (fun v => ⟨fun _ _ => hp _, fun _ h => (by cases h)⟩)
        (fun ex => ⟨fun _ h => (by cases h), fun _ _ _ => hp _⟩)
        ⟨fun _ h => (by cases h), fun _ _ _ => hp _⟩
  have hX : TT (fun _ => True) (do
      let v9 ← (do let v8 ← Py.getAttr sub "frames"; Py.ext "queue.Queue.put_nowait" [v8, toValue e])
      (fromValue v9 : M Unit)) (PutOne e) := by
    refine tt_bind hY (fun ex evs h => ⟨fun _ h' => (by cases h'), fun ex' h' hf => ?_⟩) fun v9 e1 h1 => ?_
    · cases h'; exact h.2 ex rfl hf
    · refine tt_still (quietS_unit v9) fun r => ⟨fun _ _ => ?_, fun _ _ _ => ?_⟩
      all_goals rw [List.append_nil]; exact h1.1 v9 rfl
  refine tt_bind hX (fun ex evs h => ⟨fun _ h' => (by cases h'), fun ex' h' hf => ?_⟩) fun _ e1 h1 => ?_
  · cases h'; exact h.2 ex rfl hf
  · exact tt_pure _ ⟨fun _ _ => by rw [List.append_nil]; exact h1.1 _ rfl, fun _ h => (by cases h)⟩

/-- The frames of `hs` newer than `since`, in order, as values. -/
def newer (since : Int) (hs : List Entry) : List Value :=
  (hs.filter fun e => decide (e.1 > since)).map toValue

/-- The replay loop puts exactly the frames newer than `since`, in order. -/
theorem replay_loop (sub : Value) (since : Int) (hs : List Entry) :
    TT (fun _ => True) (forIn hs PUnit.unit fun (e : Entry) _ =>
        if decide (e.fst > since) = true then do
          tryCatch (do
              let _ ← (do
                let v9 ← (do let v8 ← Py.getAttr sub "frames"; Py.ext "queue.Queue.put_nowait" [v8, toValue e])
                (fromValue v9 : M Unit))
              pure ())
            (fun e7 => if e7.isa "Full" = true then Py.setAttr sub "lagged" (toValue true) else throw e7)
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit))
      (fun r evs => ∀ a, r = .ok a → puts evs = newer since hs) := by
  refine tt_forIn_prefix _ hs (fun done _ evs => puts evs = newer since done) _ ?_
    (fun _ _ h _ _ => h) _ rfl
  intro done e rest _ evs _ hinv
  split
  · rename_i hgt
    refine tt_bind (R1 := PutOne e) ?_ (fun _ _ _ _ h => (by cases h)) fun _ e1 h1 => tt_pure _ ?_
    · refine tt_tryCatch (put_block sub e) (fun a evs h => h) fun ex e1 h1 => ?_
      split
      · rename_i hf
        exact tt_still (still_setAttr _ _ _) fun r =>
          ⟨fun _ _ => by rw [List.append_nil]; exact h1.2 ex rfl hf,
           fun _ _ _ => by rw [List.append_nil]; exact h1.2 ex rfl hf⟩
      · rename_i hf
        exact tt_throw _ ⟨fun _ h => (by cases h), fun ex' h' hf' => by cases h'; simp_all⟩
    · show puts (evs ++ (e1 ++ [])) = newer since (done ++ [e])
      rw [List.append_nil, puts_append, h1.1 _ rfl, hinv]
      simp [newer, List.filter_append, hgt]
  · rename_i hle
    refine tt_pure _ ?_
    show puts (evs ++ []) = newer since (done ++ [e])
    simp only [List.append_nil, hinv, newer, List.filter_append]
    simp [hle]
/-- What a subscribe that returned did: replayed exactly the newer frames, unless the lock's
`__exit__` swallowed an exception. -/
def Final (since : Int) (evs : List Ev) : Prop := Swallowed evs ∨ Replayed since evs

theorem final_prefix {since : Int} {e1 e2 : List Ev} (h : puts e1 = []) (hf : Final since e2) :
    Final since (e1 ++ e2) := by
  rcases hf with ⟨ev, hm, rest⟩ | ⟨ev, hm, v, hs, h1, h2, h3, h4⟩
  · exact Or.inl ⟨ev, List.mem_append_right _ hm, rest⟩
  · exact Or.inr ⟨ev, List.mem_append_right _ hm, v, hs, h1, h2, h3, by rw [puts_append, h, h4]; rfl⟩

theorem final_suffix {since : Int} {e1 e2 : List Ev} (h : puts e2 = []) (hf : Final since e1) :
    Final since (e1 ++ e2) := by
  rcases hf with ⟨ev, hm, rest⟩ | ⟨ev, hm, v, hs, h1, h2, h3, h4⟩
  · exact Or.inl ⟨ev, List.mem_append_left _ hm, rest⟩
  · exact Or.inr ⟨ev, List.mem_append_left _ hm, v, hs, h1, h2, h3, by rw [puts_append, h, h4]; simp⟩

theorem puts_single (c : Call) (a : Option Answer) (h : c.name ≠ "queue.Queue.put_nowait") :
    puts [(c, a)] = [] := by simp [puts, putArg, h]

/-- One outside call that is not a put. -/
theorem tt_ext_np {G : List (String × Value) → Prop} (name : String) (args : List Value)
    (h : name ≠ "queue.Queue.put_nowait") :
    TT G (Py.ext name args) (fun _ evs => puts evs = []) :=
  tt_ext _ _ (fun _ => puts_single _ _ h) (fun _ => puts_single _ _ h) (puts_single _ _ h)

abbrev NP {α} (_ : Except Exc α) (evs : List Ev) : Prop := puts evs = []

theorem tt_seq_np {α β} {G : List (String × Value) → Prop} {m : M α} {f : α → M β}
    (hm : TT G m NP) (hf : ∀ a, TT G (f a) NP) : TT G (m >>= f) NP :=
  tt_bind hm (fun _ _ h => h) fun a e1 h1 =>
    tt_weaken (hf a) fun _ e2 h2 => by show puts (e1 ++ e2) = []; rw [puts_append, h1, h2]; rfl

theorem tt_np_still {α} {G : List (String × Value) → Prop} {m : M α} (h : Still m) : TT G m NP :=
  tt_still h fun _ => rfl

abbrev FinR {α} (since : Int) (r : Except Exc α) (evs : List Ev) : Prop :=
  ∀ a, r = .ok a → Final since evs

theorem tt_prefix {α β} {G : List (String × Value) → Prop} {since : Int} {m : M α} {f : α → M β}
    (hm : TT G m NP) (hf : ∀ a, TT G (f a) (FinR since)) : TT G (m >>= f) (FinR since) :=
  tt_bind hm (fun _ _ _ _ h => (by cases h)) fun a e1 h1 =>
    tt_weaken (hf a) fun _ e2 h2 x hx => final_prefix h1 (h2 x hx)

theorem replayed_prefix {since : Int} {e1 e2 : List Ev} (h : puts e1 = []) (hf : Replayed since e2) :
    Replayed since (e1 ++ e2) := by
  obtain ⟨ev, hm, v, hs, h1, h2, h3, h4⟩ := hf
  exact ⟨ev, List.mem_append_right _ hm, v, hs, h1, h2, h3, by rw [puts_append, h, h4]; rfl⟩

/-- DR-033.c5 and DR-029.c2 on the extracted `_Bus.subscribe`, over the whole dialogue with the
outside world (`Py.Trace.TT`): when it returns a subscriber, the frames it put on its queue are
exactly the retained frames newer than `since` (the last one the browser drew), each once, in the
history's order, so a browser that reloads mid-turn replays what it missed and draws nothing twice;
the only exception is a lock whose `__exit__` swallowed an exception, which CPython's never does. -/
@[dr_claim "DR-033.c5" "DR-029.c2"]
theorem subscribe_all_newer (self : Value) (since : Int) :
    TT (fun _ => True) (Py.«gui».«bridge».«_Bus».«subscribe» self since) (FinR since) := by
  unfold Py.«gui».«bridge».«_Bus».«subscribe»
  have np_ne : ∀ n, n ≠ "queue.Queue.put_nowait" → ∀ args,
      TT (fun _ => True) (Py.ext n args) NP := fun n h args => tt_ext_np n args h
  refine tt_prefix (tt_seq_np (tt_np_still (still_alloc _)) fun o => tt_seq_np ?_ fun _ =>
    tt_np_still (still_pure _)) fun sub => ?_
  · unfold Py.«gui».«bridge».«_Subscriber».«__init__»
    exact tt_seq_np (tt_seq_np (tt_seq_np (tt_np_still (still_bind (still_bind
      (DR_021.still_setting _ _ _) fun v => quietS_int v) fun _ => still_pure _)) fun _ =>
      np_ne _ (by decide) _) fun _ => tt_np_still (still_setAttr _ _ _))
      fun _ => tt_seq_np (tt_np_still (still_setAttr _ _ _)) fun _ => tt_np_still (still_pure _)
  refine tt_prefix (tt_np_still (still_getAttr _ _)) fun cm => ?_
  refine tt_prefix (np_ne _ (by decide) _) fun _ => ?_
  refine tt_prefix (tt_np_still still_token) fun tok => ?_
  refine tt_bind (R1 := FinR since) ?_ (fun _ _ _ _ h => (by cases h)) fun _ e1 h1 =>
    tt_pure _ fun _ _ => by rw [List.append_nil]; exact h1 _ rfl
  refine tt_tryFinally (R1 := FinR since) (tt_tryCatch (R1 := fun r e => ∀ a, r = .ok a → Replayed since e)
    ?_ (fun a evs h x hx => Or.inr (h a rfl)) fun ex e1 _ => ?_) fun r1 e1 h1 => ?_
  · refine tt_bind (R1 := NP) ?_ (fun _ _ _ _ h => (by cases h)) fun d e1 h1 => ?_
    · exact tt_seq_np (tt_seq_np (tt_seq_np (tt_np_still (still_getAttr _ _)) fun v =>
        tt_np_still (quietS_list quietS_value v)) fun l => tt_np_still (by
          simp only [Py.len_list]; exact still_pure _)) fun _ =>
        tt_seq_np (tt_seq_np (tt_np_still (DR_021.still_setting _ _ _)) fun v =>
          tt_np_still (quietS_int v)) fun _ => tt_np_still (still_pure _)
    dsimp only
    split
    · refine tt_bind (R1 := fun r _ => ∀ a, r ≠ .ok a) ?_ (fun _ _ _ _ h => (by cases h))
        fun a _ h => absurd rfl (h a)
      refine tt_bind (R1 := fun _ _ => True) (tt_still (still_alloc _) fun _ => trivial)
        (fun _ _ _ a h => (by cases h)) fun o _ _ => ?_
      refine tt_bind (R1 := fun _ _ => True) (tt_still (still_setAttr _ _ _) fun _ => trivial)
        (fun _ _ _ a h => (by cases h)) fun _ _ _ => ?_
      refine tt_bind (R1 := fun _ _ => True) ?_ (fun _ _ _ a h => (by cases h)) fun _ _ _ =>
        tt_raiseObj _ _ _
      unfold Py.«gui».«bridge».«BridgeError».«__init__»
      exact tt_bind (R1 := fun _ _ => True) (tt_still (still_setAttr _ _ _) fun _ => trivial)
        (fun _ _ _ => trivial) fun _ _ _ => tt_bind (R1 := fun _ _ => True)
          (tt_still (still_setAttr _ _ _) fun _ => trivial) (fun _ _ _ => trivial)
          fun _ _ _ => tt_pure _ trivial
    · refine tt_bind (R1 := fun r e => ∀ hs, r = .ok hs → ∃ c v, c.name = "collections.deque.__iter__" ∧
          e = [(c, some (.ret v))] ∧ Decodes v hs) ?_ (fun _ _ _ _ h => (by cases h))
        fun hs eA hA => ?_
      · refine tt_bind (R1 := fun r e => ∀ v, r = .ok v →
            ∃ c, c.name = "collections.deque.__iter__" ∧ e = [(c, some (.ret v))]) ?_
          (fun _ _ _ _ h => (by cases h)) fun v6 e2 h2 => ?_
        · refine tt_bind (R1 := fun _ e => e = []) (tt_still (still_getAttr _ _) fun _ => rfl)
            (fun _ _ _ _ h => (by cases h)) fun v5 e1 h1 => ?_
          subst h1
          exact tt_ext _ _ (fun v _ h => by cases h; exact ⟨_, rfl, rfl⟩) (fun _ _ h => (by cases h))
            (fun _ h => (by cases h))
        · obtain ⟨c, hc, he⟩ := h2 v6 rfl
          refine tt_weaken (tt_still_run (quietS_list (quietS_prod quietS_int
            (quietS_dict quietS_string quietS_value)) v6)) fun r e3 ⟨h3, h4⟩ hs hr => ?_
          subst h3; subst hr
          exact ⟨c, v6, hc, by rw [he, List.append_nil], h4 hs rfl⟩
      obtain ⟨c, v, hc, he, hd⟩ := hA hs rfl
      refine tt_bind (replay_loop sub since hs) (fun _ _ _ _ h => (by cases h)) fun _ eB hB => ?_
      refine tt_weaken (tt_seq_np (tt_seq_np (tt_seq_np (tt_seq_np (tt_seq_np
        (tt_np_still (still_getAttr _ _)) fun v => tt_np_still (quietS_list quietS_value v))
          fun _ => tt_np_still (still_pure _)) fun _ => tt_np_still (still_pure _))
          fun v => tt_np_still (still_setAttr _ _ _)) fun _ => tt_np_still (still_pure _))
        fun r eC hC a ha => ?_
      subst ha
      refine replayed_prefix h1 ⟨(c, some (.ret v)), ?_, v, hs, hc, rfl, hd, ?_⟩
      · rw [he]; simp
      · have hcp : c.name ≠ "queue.Queue.put_nowait" := by rw [hc]; decide
        rw [he, puts_append, puts_append, puts_single _ _ hcp, hB _ rfl, hC]; simp [newer]
  · -- the handler: the lock's `__exit__` decides
    refine tt_bind (R1 := NP) (tt_np_still (still_markExited _)) (fun _ _ _ _ h => (by cases h))
      fun _ e2 h2 => ?_
    refine tt_bind (R1 := fun r e3 => ∀ v, r = .ok v →
        e3 = [((⟨"_thread.LockType.__exit__", [cm, .str ex.cls]⟩ : Call), some (.ret v))])
      (tt_ext _ _ (fun v _ h => by cases h; rfl) (fun _ _ h => (by cases h)) (fun _ h => (by cases h)))
      (fun _ _ _ _ h => (by cases h)) fun v e3 h3 => ?_
    split
    · exact tt_throw _ fun _ h => (by cases h)
    · rename_i hv
      refine tt_pure _ fun _ _ => Or.inl ⟨((⟨"_thread.LockType.__exit__", [cm, .str ex.cls]⟩ : Call),
        some (.ret v)), ?_, rfl, ⟨cm, ex.cls, rfl⟩, v, rfl, ?_⟩
      · rw [h3 v rfl]; simp
      · simpa [Py.truthy] using hv
  · -- the finally: one more `__exit__`, no put
    refine tt_bind (R1 := NP) (tt_np_still (still_exitedQ _)) (fun _ _ _ _ h => (by cases h))
      fun b e2 h2 => ?_
    split
    · refine tt_weaken (tt_seq_np (np_ne _ (by decide) _) fun _ => tt_np_still (still_pure _))
        fun r e3 h3 => ?_
      cases r with
      | ok _ => exact fun x hx => final_suffix (by rw [puts_append, h2, h3]; rfl) (h1 x hx)
      | error e => exact fun _ h => (by cases h)
    · exact tt_pure _ fun x hx => final_suffix (by rw [puts_append, h2]; rfl) (h1 x hx)

end

end AutoSE.DR.DR_033
