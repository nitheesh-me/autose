/-
A program logic over the whole dialogue a run has with the outside world (`spec/PyExtracted`):
`TT G m R` says that, run from any world whose constants satisfy `G`, whatever the oracle answers,
`m` keeps `G`, and `R r evs` holds of its outcome `r` (a value or an exception) and of the events
it appended, in order: each outside call (`Py.ext`) with the answer it got (`none` when the oracle
was exhausted). The calls are what the run appended to `World.trace`, and the answers are what it
took from `World.oracle`. Unlike `Py.Effects.Triple`, whose condition is per call, `R` can say how
the calls are ordered and how they depend on earlier answers (a loop over an oracle-given list, a
generator interleaved with its consumer).
-/
import AutoSEModel.Py.Effects

namespace Py.Trace

open Py Py.Effects

/-- One outside call and the oracle's answer to it. -/
abbrev Ev := Call × Option Answer

/-- What `run` did to the world: appended `evs`'s calls to the trace, and took their answers off
the oracle. -/
def Did (w w' : World) (evs : List Ev) : Prop :=
  w'.trace.toList = w.trace.toList ++ evs.map (·.1) ∧ w.oracle = evs.filterMap (·.2) ++ w'.oracle

def TT {α} (G : List (String × Value) → Prop) (m : M α) (R : Except Exc α → List Ev → Prop) :
    Prop :=
  ∀ w, G w.globals → ∀ r w', Py.run m w = some (r, w') → G w'.globals ∧ ∃ evs, Did w w' evs ∧ R r evs

theorem did_nil (w : World) : Did w w [] := ⟨by simp, by simp⟩

theorem did_trans {w1 w2 w3 : World} {e1 e2 : List Ev} (h1 : Did w1 w2 e1) (h2 : Did w2 w3 e2) :
    Did w1 w3 (e1 ++ e2) :=
  ⟨by rw [h2.1, h1.1]; simp, by rw [h1.2, h2.2]; simp⟩

theorem tt_weaken {α} {G : List (String × Value) → Prop} {m : M α} {R R' : Except Exc α → List Ev → Prop}
    (h : TT G m R) (hr : ∀ r evs, R r evs → R' r evs) : TT G m R' := by
  intro w hw r w' hrun
  obtain ⟨hg, evs, hd, hR⟩ := h w hw r w' hrun
  exact ⟨hg, evs, hd, hr r evs hR⟩

theorem tt_pure {α} {G : List (String × Value) → Prop} {R : Except Exc α → List Ev → Prop} (a : α)
    (h : R (.ok a) []) : TT G (pure a) R := by
  intro w hw r w' hrun
  rw [run_pure] at hrun; cases hrun
  exact ⟨hw, [], did_nil w, h⟩

theorem tt_throw {α} {G : List (String × Value) → Prop} {R : Except Exc α → List Ev → Prop} (e : Exc)
    (h : R (.error e) []) : TT G (throw e : M α) R := by
  intro w hw r w' hrun
  rw [run_throw] at hrun; cases hrun
  exact ⟨hw, [], did_nil w, h⟩

/-- Sequencing: the continuation's condition is stated after the events of the first part. -/
theorem tt_bind {α β} {G : List (String × Value) → Prop} {m : M α} {f : α → M β}
    {R1 : Except Exc α → List Ev → Prop} {R : Except Exc β → List Ev → Prop}
    (hm : TT G m R1) (he : ∀ e evs, R1 (.error e) evs → R (.error e) evs)
    (hf : ∀ a e1, R1 (.ok a) e1 → TT G (f a) (fun r e2 => R r (e1 ++ e2))) :
    TT G (m >>= f) R := by
  intro w hw r w' hrun
  rw [run_bind] at hrun
  cases e : Py.run m w with
  | none => rw [e] at hrun; cases hrun
  | some p =>
    obtain ⟨r1, w1⟩ := p
    obtain ⟨hg1, e1, hd1, hR1⟩ := hm w hw r1 w1 e
    rw [e] at hrun
    cases r1 with
    | error ex => cases hrun; exact ⟨hg1, e1, hd1, he ex e1 hR1⟩
    | ok a =>
      obtain ⟨hg2, e2, hd2, hR2⟩ := hf a e1 hR1 w1 hg1 r w' hrun
      exact ⟨hg2, e1 ++ e2, did_trans hd1 hd2, hR2⟩

/-- `Py.ext`: one event, the call and the oracle's answer (`none`: exhausted). -/
theorem tt_ext {G : List (String × Value) → Prop} {R : Except Exc Value → List Ev → Prop}
    (name : String) (args : List Value)
    (hret : ∀ v, R (.ok v) [(⟨name, args⟩, some (.ret v))])
    (hraise : ∀ e, R (.error e) [(⟨name, args⟩, some (.raise e))])
    (hnone : R (.error { cls := "OracleExhausted", mro := ["OracleExhausted"], msg := name })
      [(⟨name, args⟩, none)]) :
    TT G (Py.ext name args) R := by
  intro w hw r w' hrun
  rw [run_ext] at hrun
  cases ho : w.oracle with
  | nil =>
    simp only [ho] at hrun; cases hrun
    exact ⟨hw, _, ⟨by simp, by simp [ho]⟩, hnone⟩
  | cons a rest =>
    cases a with
    | ret v =>
      simp only [ho] at hrun; cases hrun
      exact ⟨hw, _, ⟨by simp, by simp [ho]⟩, hret v⟩
    | raise e =>
      simp only [ho] at hrun; cases hrun
      exact ⟨hw, _, ⟨by simp, by simp [ho]⟩, hraise e⟩

theorem tt_get {G : List (String × Value) → Prop} {R : Except Exc World → List Ev → Prop}
    (h : ∀ w, R (.ok w) []) : TT G (get : M World) R := by
  intro w hw r w' hrun
  rw [run_get] at hrun; cases hrun
  exact ⟨hw, [], did_nil w, h w⟩

/-- A `modify` that leaves the constants, the trace and the oracle as they were. -/
theorem tt_modify {G : List (String × Value) → Prop} {R : Except Exc PUnit → List Ev → Prop}
    (f : World → World) (hf : ∀ w, (f w).globals = w.globals ∧ (f w).trace = w.trace ∧
      (f w).oracle = w.oracle) (h : R (.ok ⟨⟩) []) : TT G (modify f : M PUnit) R := by
  intro w hw r w' hrun
  rw [run_modify] at hrun; cases hrun
  obtain ⟨h1, h2, h3⟩ := hf w
  exact ⟨by rw [h1]; exact hw, [], ⟨by simp [h2], by simp [h3]⟩, h⟩

theorem tt_tryCatch {α} {G : List (String × Value) → Prop} {m : M α} {h : Exc → M α}
    {R1 : Except Exc α → List Ev → Prop} {R : Except Exc α → List Ev → Prop}
    (hm : TT G m R1) (hok : ∀ a evs, R1 (.ok a) evs → R (.ok a) evs)
    (hh : ∀ e e1, R1 (.error e) e1 → TT G (h e) (fun r e2 => R r (e1 ++ e2))) :
    TT G (tryCatch m h) R := by
  intro w hw r w' hrun
  rw [run_tryCatch] at hrun
  cases e : Py.run m w with
  | none => rw [e] at hrun; cases hrun
  | some p =>
    obtain ⟨r1, w1⟩ := p
    obtain ⟨hg1, e1, hd1, hR1⟩ := hm w hw r1 w1 e
    rw [e] at hrun
    cases r1 with
    | error ex =>
      obtain ⟨hg2, e2, hd2, hR2⟩ := hh ex e1 hR1 w1 hg1 r w' hrun
      exact ⟨hg2, e1 ++ e2, did_trans hd1 hd2, hR2⟩
    | ok a => cases hrun; exact ⟨hg1, e1, hd1, hok a e1 hR1⟩

theorem tt_tryFinally {α β} {G : List (String × Value) → Prop} {m : M α} {f : M β}
    {R1 : Except Exc α → List Ev → Prop} {R : Except Exc α → List Ev → Prop}
    (hm : TT G m R1)
    (hf : ∀ r1 e1, R1 r1 e1 → TT G f (fun r2 e2 => match r2 with
      | .ok _ => R r1 (e1 ++ e2) | .error e => R (.error e) (e1 ++ e2))) :
    TT G (tryFinally m f) R := by
  intro w hw r w' hrun
  rw [run_tryFinally] at hrun
  cases e : Py.run m w with
  | none => rw [e] at hrun; cases hrun
  | some p =>
    obtain ⟨r1, w1⟩ := p
    obtain ⟨hg1, e1, hd1, hR1⟩ := hm w hw r1 w1 e
    rw [e] at hrun
    simp only at hrun
    cases ef : Py.run f w1 with
    | none => rw [ef] at hrun; cases hrun
    | some q =>
      obtain ⟨r2, w2⟩ := q
      obtain ⟨hg2, e2, hd2, hR2⟩ := hf r1 e1 hR1 w1 hg1 r2 w2 ef
      rw [ef] at hrun
      cases r2 with
      | ok _ => cases hrun; exact ⟨hg2, e1 ++ e2, did_trans hd1 hd2, hR2⟩
      | error ex => cases hrun; exact ⟨hg2, e1 ++ e2, did_trans hd1 hd2, hR2⟩

/-- `for x in l` with an invariant over the elements done and the events so far. -/
theorem tt_forIn_prefix {α β} {G : List (String × Value) → Prop} (f : α → β → M (ForInStep β))
    (l : List α) (Inv : List α → β → List Ev → Prop) (R : Except Exc β → List Ev → Prop)
    (hf : ∀ done a rest b evs, done ++ a :: rest = l → Inv done b evs → TT G (f a b)
      (fun r e2 => match r with
        | .ok (.yield b') => Inv (done ++ [a]) b' (evs ++ e2)
        | .ok (.done b') => R (.ok b') (evs ++ e2)
        | .error e => R (.error e) (evs ++ e2)))
    (hend : ∀ b evs, Inv l b evs → R (.ok b) evs) :
    ∀ b, Inv [] b [] → TT G (forIn l b f) R := by
  suffices h : ∀ rest done b evs, done ++ rest = l → Inv done b evs →
      TT G (forIn rest b f) (fun r e2 => R r (evs ++ e2)) by
    intro b hb; simpa using h l [] b [] rfl hb
  intro rest
  induction rest with
  | nil =>
    intro done b evs h hb
    simp at h; subst h
    simpa using tt_pure (G := G) (R := fun r e2 => R r (evs ++ e2)) b (by simpa using hend b evs hb)
  | cons a rest ih =>
    intro done b evs h hb
    simp only [List.forIn_cons]
    refine tt_bind (hf done a rest b evs h hb) (fun e e1 hR => by simpa using hR) fun step e1 hs => ?_
    cases step with
    | done b' => exact tt_pure b' (by simpa using hs)
    | yield b' =>
      refine tt_weaken (ih (done ++ [a]) b' (evs ++ e1) (by simp [← h]) hs) fun r e2 hR => ?_
      simpa using hR

/-- A computation that touches neither the constants, the trace nor the oracle. -/
def Still {α} (m : M α) : Prop :=
  ∀ w r w', Py.run m w = some (r, w') →
    w'.globals = w.globals ∧ w'.trace = w.trace ∧ w'.oracle = w.oracle

theorem tt_still {α} {G : List (String × Value) → Prop} {m : M α} {R : Except Exc α → List Ev → Prop}
    (hs : Still m) (h : ∀ r, R r []) : TT G m R := by
  intro w hw r w' hrun
  obtain ⟨h1, h2, h3⟩ := hs w r w' hrun
  exact ⟨by rw [h1]; exact hw, [], ⟨by simp [h2], by simp [h3]⟩, h r⟩

theorem still_getAttr (r : Value) (attr : String) : Still (Py.getAttr r attr) := by
  intro w res w' h
  unfold Py.getAttr at h
  cases r
  all_goals first
    | (simp only [Py.noAttribute, Py.builtinRaise, Py.raise, run_throw] at h; cases h
       exact ⟨rfl, rfl, rfl⟩)
    | skip
  rename_i cls a
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · split at h
    · rw [run_pure] at h; cases h; exact ⟨rfl, rfl, rfl⟩
    · simp only [Py.noAttribute, Py.builtinRaise, Py.raise, run_throw] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_setAttr (r : Value) (attr : String) (v : Value) : Still (Py.setAttr r attr v) := by
  intro w res w' h
  unfold Py.setAttr at h
  cases r
  all_goals first
    | (simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h
       exact ⟨rfl, rfl, rfl⟩)
    | skip
  rename_i cls a
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · rw [run_set] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_alloc (cls : String) : Still (Py.alloc cls) := by
  intro w r w' h
  unfold Py.alloc at h
  simp only [run_bind, run_get, run_set, run_pure] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_token : Still Py.token := by
  intro w r w' h
  unfold Py.token at h
  simp only [run_bind, run_get, run_set, run_pure] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_markExited (t : Nat) : Still (Py.markExited t) := by
  intro w r w' h
  unfold Py.markExited at h
  rw [run_modify] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_exitedQ (t : Nat) : Still (Py.exitedQ t) := by
  intro w r w' h
  unfold Py.exitedQ at h
  simp only [run_bind, run_get, run_pure] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_pure {α} (a : α) : Still (pure a : M α) := by
  intro w r w' h; rw [run_pure] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_throw {α} (e : Exc) : Still (throw e : M α) := by
  intro w r w' h; rw [run_throw] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem still_bind {α β} {m : M α} {f : α → M β} (hm : Still m) (hf : ∀ a, Still (f a)) :
    Still (m >>= f) := by
  intro w r w' h
  rw [run_bind] at h
  cases e : Py.run m w with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨r1, w1⟩ := p
    obtain ⟨a1, a2, a3⟩ := hm w r1 w1 e
    rw [e] at h
    cases r1 with
    | error ex => cases h; exact ⟨a1, a2, a3⟩
    | ok a =>
      obtain ⟨b1, b2, b3⟩ := hf a w1 r w' h
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

theorem still_castError {α} (what : String) (v : Value) : Still (v.castError what : M α) := by
  unfold Py.Value.castError
  refine still_bind (fun w r w' h => ?_) fun _ => ?_
  · rw [run_modify] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · unfold Py.Value.typeError Py.builtinRaise Py.raise; exact still_throw _

theorem still_mapM {α β} (f : α → M β) (hf : ∀ a, Still (f a)) : ∀ l : List α, Still (l.mapM f)
  | [] => still_pure _
  | a :: rest => by
    simp only [List.mapM_cons]
    exact still_bind (hf a) fun _ => still_bind (still_mapM f hf rest) fun _ => still_pure _

/-- A cast that touches neither the constants, the trace nor the oracle. -/
def QuietS (α : Type) [FromValue α] : Prop := ∀ v : Value, Still (fromValue v : M α)

theorem quietS_value : QuietS Value := fun _ => still_pure _
theorem quietS_string : QuietS String := fun v => by
  cases v with
  | record c fs =>
    show Still (match (Value.record c fs).tagged? with
      | some s => pure s | Option.none => (Value.record c fs).castError "expected str, got")
    cases (Value.record c fs).tagged? with
    | some s => exact still_pure _
    | none => exact still_castError _ _
  | _ => first | exact still_pure _ | exact still_castError _ _
theorem quietS_int : QuietS Int := fun v => by
  cases v <;> first | exact still_pure _ | exact still_castError _ _
theorem quietS_unit : QuietS Unit := fun v => by
  cases v <;> first | exact still_pure _ | exact still_castError _ _
theorem quietS_list {α} [FromValue α] (h : QuietS α) : QuietS (List α) := fun v => by
  cases v <;> first | exact still_mapM _ (fun a => h a) _ | exact still_castError _ _
theorem quietS_dict {κ ν} [FromValue κ] [FromValue ν] (hk : QuietS κ) (hv : QuietS ν) :
    QuietS (Dict κ ν) := fun v => by
  cases v
  case dict es =>
    refine still_bind (still_mapM _ (fun kv => ?_) es) fun _ => still_pure _
    obtain ⟨a, b⟩ := kv
    exact still_bind (hk a) fun _ => still_bind (hv b) fun _ => still_pure _
  all_goals exact still_castError _ _
theorem quietS_prod {α β} [FromValue α] [FromValue β] (ha : QuietS α) (hb : QuietS β) :
    QuietS (α × β) := by
  intro v
  have two : ∀ a b : Value, Still (do pure ((← (fromValue a : M α)), (← (fromValue b : M β)))) :=
    fun a b => still_bind (ha a) fun _ => still_bind (hb b) fun _ => still_pure _
  rcases v with _ | _ | _ | _ | _ | _ | xs | xs | _ | _ | _ | _ | _
  all_goals first
    | exact still_castError _ _
    | (rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
       · exact still_castError _ _
       · exact two a (.tuple [])
       · exact two a b
       · exact two a (.tuple (b :: c :: rest)))

/-- A still computation, with what it returned as a run. -/
theorem tt_still_run {α} {G : List (String × Value) → Prop} {m : M α} (hs : Still m) :
    TT G m (fun r evs => evs = [] ∧ ∀ a, r = .ok a → ∃ w w', Py.run m w = some (.ok a, w')) := by
  intro w hw r w' hrun
  obtain ⟨h1, h2, h3⟩ := hs w r w' hrun
  exact ⟨by rw [h1]; exact hw, [], ⟨by simp [h2], by simp [h3]⟩, rfl, fun a ha => ⟨w, w', ha ▸ hrun⟩⟩

/-- `raise o` of a heap exception never returns. -/
theorem tt_raiseObj {α} {G : List (String × Value) → Prop} (cls : String) (mro : List String) (o : Value) :
    TT G (Py.raiseObj cls mro o : M α) (fun r _ => ∀ a, r ≠ .ok a) := by
  unfold Py.raiseObj Py.excMessage
  refine tt_bind (R1 := fun _ _ => True) ?_ (fun _ _ _ _ h => (by cases h)) fun msg _ _ => ?_
  · refine tt_bind (R1 := fun _ _ => True) ?_ (fun _ _ _ => trivial) fun v _ _ => ?_
    · unfold Py.getAttrOr
      refine tt_tryCatch (R1 := fun _ _ => True) (tt_still (still_getAttr _ _) fun _ => trivial)
        (fun _ _ _ => trivial) fun e _ _ => ?_
      split
      · exact tt_pure _ trivial
      · exact tt_throw _ trivial
    · split
      · exact tt_pure _ trivial
      · unfold Py.Value.strM
        split
        · refine tt_bind (R1 := fun _ _ => True) (tt_ext _ _ (fun _ => trivial) (fun _ => trivial) trivial)
            (fun _ _ _ => trivial) fun r _ _ => ?_
          split
          · exact tt_pure _ trivial
          · unfold Py.Value.typeError Py.builtinRaise Py.raise; exact tt_throw _ trivial
        · exact tt_pure _ trivial
      · exact tt_pure _ trivial
  · split <;> exact tt_throw _ fun _ h => (by cases h)

/-- `TT` is admissible, so the `fixpoint_induct` of a `partial_fixpoint` function proves `TT`s. -/
theorem tt_admissible {α} (G : List (String × Value) → Prop) (R : Except Exc α → List Ev → Prop) :
    Lean.Order.admissible (fun m : M α => TT G m R) := by
  unfold TT
  apply Lean.Order.admissible_pi; intro w
  apply Lean.Order.admissible_pi; intro hw
  apply Lean.Order.admissible_pi; intro r
  apply Lean.Order.admissible_pi; intro w'
  exact Lean.Order.admissible_apply (fun w (o : Option (Except Exc α × World)) =>
      o = some (r, w') → G w'.globals ∧ ∃ evs, Did w w' evs ∧ R r evs) w
    (Lean.Order.Option.admissible_eq_some _ _)

/-- `while` (`Py.foreverLoop`) with an invariant over the loop state and the events so far. -/
theorem tt_foreverLoop {β} {G : List (String × Value) → Prop} (body : Unit → β → M (ForInStep β))
    (Inv : β → List Ev → Prop) (R : Except Exc β → List Ev → Prop)
    (hstep : ∀ b evs, Inv b evs → TT G (body () b) (fun r e2 => match r with
      | .ok (.yield b') => Inv b' (evs ++ e2)
      | .ok (.done b') => R (.ok b') (evs ++ e2)
      | .error e => R (.error e) (evs ++ e2))) :
    ∀ b, Inv b [] → TT G (Py.foreverLoop body b) R := by
  suffices h : ∀ b evs, Inv b evs → TT G (Py.foreverLoop body b) (fun r e2 => R r (evs ++ e2)) by
    intro b hb; simpa using h b [] hb
  refine Py.foreverLoop.fixpoint_induct body
    (fun f => ∀ b evs, Inv b evs → TT G (f b) (fun r e2 => R r (evs ++ e2))) ?_ ?_
  · apply Lean.Order.admissible_pi; intro b
    apply Lean.Order.admissible_pi; intro evs
    apply Lean.Order.admissible_pi; intro _
    exact Lean.Order.admissible_apply (fun b (m : M β) => TT G m (fun r e2 => R r (evs ++ e2))) b
      (tt_admissible G _)
  · intro f ih b evs hb
    refine tt_bind (hstep b evs hb) (fun e e1 h => h) fun s e1 hs => ?_
    cases s with
    | done b' => exact tt_pure b' (by simpa using hs)
    | yield b' => exact tt_weaken (ih b' (evs ++ e1) hs) fun r e2 h => by simpa using h

/-- `mapM` with a condition on each element's result and events, collected in order. -/
theorem tt_mapM {α β} {G : List (String × Value) → Prop} (f : α → M β)
    (S : α → Except Exc β → List Ev → Prop) :
    ∀ l : List α, (∀ a ∈ l, TT G (f a) (S a)) →
      TT G (l.mapM f) (fun r evs => ∀ bs, r = .ok bs →
        ∃ parts : List (List Ev), evs = parts.flatten ∧ parts.length = l.length ∧
          ∀ i (h1 : i < l.length) (h2 : i < bs.length) (h3 : i < parts.length),
            S l[i] (.ok bs[i]) parts[i])
  | [], _ => tt_pure [] fun bs h => by cases h; exact ⟨[], rfl, rfl, fun i h1 => absurd h1 (by simp)⟩
  | a :: rest, hf => by
    simp only [List.mapM_cons]
    refine tt_bind (hf a List.mem_cons_self) (fun _ _ _ _ h => (by cases h)) fun b e1 hb => ?_
    refine tt_bind (tt_mapM f S rest fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun _ _ _ _ h => (by cases h)) fun bs e2 hbs => tt_pure _ fun bs' h => ?_
    cases h
    obtain ⟨parts, hp, hl, hi⟩ := hbs bs rfl
    refine ⟨e1 :: parts, by simp [hp], by simp [hl], fun i h1 h2 h3 => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hi i (by simpa using h1) (by simpa using h2) (by simpa using h3)

end Py.Trace
