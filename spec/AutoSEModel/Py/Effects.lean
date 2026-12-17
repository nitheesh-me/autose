/-
A small program logic for the extracted Python's outside calls (`Py.M`, `Py.ext` in
`spec/PyExtracted/Prelude.lean`): `Triple I m Q P` says that, run from any world satisfying the
invariant `I`, whatever the oracle answers, `m` keeps `I`, its result (when it returns one)
satisfies `Q`, and every outside call it appends to `World.trace` satisfies `P`.

The rules: `pure`, `bind` (and `triple_seq`, `triple_map`), `throw`, `get`, `modify`, `ext` (it
appends exactly its one call, whatever the oracle answers), `readGlobal`, `getAttr`/`setAttr`
(`Silent`: they change neither the constants nor the trace), the `FromValue` casts (`Quiet`:
`Value`, `String`, lists and pairs; a failed cast is a `TypeError` and no call), `mapM`,
`forIn` over a list (with an invariant: `triple_forIn_inv`), `tryCatch` and `tryFinally`.
Core-shaped (`spec/CORE.md`): the loops of `PyExtracted/Builtins.lean`, `while` as
`Py.foreverLoop` (`triple_foreverLoop`) and `for` over the iterator protocol as `Py.iterLoop`
(`triple_iterLoop`), each with an invariant, partial correctness; `triple_admissible`, so the
`fixpoint_induct` of any `partial_fixpoint` function proves triples about it. `Py.nextOpt` is a
`partial def`, so `triple_iterLoop` takes what it does as a hypothesis.
-/
import PyExtracted.Prelude
import PyExtracted.Builtins

namespace Py.Effects

open Py

/-- The calls a run appended to the trace, and that it appended only. -/
def Appended (w w' : World) (P : Call → Prop) : Prop :=
  ∃ new : List Call, w'.trace.toList = w.trace.toList ++ new ∧ ∀ c ∈ new, P c

/-- The invariant is about the module constants only (`World.globals`), which nothing a run does
changes. -/
def Triple {α} (G : List (String × Value) → Prop) (m : M α) (Q : α → Prop) (P : Call → Prop) :
    Prop :=
  let I : World → Prop := fun w => G w.globals
  ∀ w, I w → ∀ r w', Py.run m w = some (r, w') →
    I w' ∧ (∀ a, r = .ok a → Q a) ∧ Appended w w' P

/-- "Every outside call `m` makes satisfies `P`, whatever the oracle answers." -/
def Calls {α} (m : M α) (P : Call → Prop) : Prop := Triple (fun _ => True) m (fun _ => True) P

theorem appended_refl (w : World) (P : Call → Prop) : Appended w w P := ⟨[], by simp, by simp⟩

theorem appended_trans {w1 w2 w3 : World} {P : Call → Prop} :
    Appended w1 w2 P → Appended w2 w3 P → Appended w1 w3 P := by
  rintro ⟨n1, h1, p1⟩ ⟨n2, h2, p2⟩
  refine ⟨n1 ++ n2, by rw [h2, h1, List.append_assoc], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with h | h
  · exact p1 c h
  · exact p2 c h

theorem run_pure {α} (a : α) (w : World) : Py.run (pure a : M α) w = some (.ok a, w) := rfl

theorem run_bind {α β} (m : M α) (f : α → M β) (w : World) :
    Py.run (m >>= f) w = match Py.run m w with
      | none => none
      | some (.error e, w1) => some (.error e, w1)
      | some (.ok a, w1) => Py.run (f a) w1 := by
  simp only [Py.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.bind, StateT.run]
  cases h : m w with
  | none => simp [Option.bind]
  | some p =>
    obtain ⟨r, w1⟩ := p
    cases r <;> simp [ExceptT.bindCont, Option.bind] <;> rfl

theorem triple_pure {α} {I : List (String × Value) → Prop} {Q : α → Prop} {P : Call → Prop} (a : α) (h : Q a) :
    Triple I (pure a) Q P := by
  intro w hw r w' hr
  rw [run_pure] at hr
  cases hr
  exact ⟨hw, fun b hb => by cases hb; exact h, appended_refl w P⟩

theorem triple_bind {α β} {I : List (String × Value) → Prop} {Q : α → Prop} {R : β → Prop} {P : Call → Prop}
    {m : M α} {f : α → M β} (hm : Triple I m Q P) (hf : ∀ a, Q a → Triple I (f a) R P) :
    Triple I (m >>= f) R P := by
  intro w hw r w' hr
  rw [run_bind] at hr
  cases e : Py.run m w with
  | none => rw [e] at hr; cases hr
  | some p =>
    obtain ⟨r1, w1⟩ := p
    obtain ⟨hI1, hQ1, hA1⟩ := hm w hw r1 w1 e
    rw [e] at hr
    cases r1 with
    | error ex =>
      cases hr
      exact ⟨hI1, fun _ ha => by simp at ha, hA1⟩
    | ok a =>
      obtain ⟨hI2, hQ2, hA2⟩ := hf a (hQ1 a rfl) w1 hI1 r w' hr
      exact ⟨hI2, hQ2, appended_trans hA1 hA2⟩

theorem triple_weaken {α} {G : List (String × Value) → Prop} {m : M α} {Q Q' : α → Prop}
    {P P' : Call → Prop} (h : Triple G m Q P) (hq : ∀ a, Q a → Q' a) (hp : ∀ c, P c → P' c) :
    Triple G m Q' P' := by
  intro w hw r w' hr
  obtain ⟨h1, h2, new, h3, h4⟩ := h w hw r w' hr
  exact ⟨h1, fun a ha => hq a (h2 a ha), new, h3, fun c hc => hp c (h4 c hc)⟩

theorem triple_throw {α} {G : List (String × Value) → Prop} {Q : α → Prop} {P : Call → Prop}
    (e : Exc) : Triple G (throw e : M α) Q P := by
  intro w hw r w' hr
  simp only [Py.run, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run] at hr
  cases hr
  exact ⟨hw, fun a ha => by simp at ha, appended_refl w P⟩

theorem run_get (w : World) : Py.run (get : M World) w = some (.ok w, w) := rfl
theorem run_set (w v : World) : Py.run (set v : M PUnit) w = some (.ok ⟨⟩, v) := rfl
theorem run_modify (f : World → World) (w : World) :
    Py.run (modify f : M PUnit) w = some (.ok ⟨⟩, f w) := rfl

theorem triple_get {G : List (String × Value) → Prop} {P : Call → Prop} :
    Triple G (get : M World) (fun w => G w.globals) P := by
  intro w hw r w' hr
  rw [run_get] at hr; cases hr
  exact ⟨hw, fun a ha => by cases ha; exact hw, appended_refl w P⟩

theorem triple_modify {G : List (String × Value) → Prop} {P : Call → Prop} (f : World → World)
    (hf : ∀ w, (f w).globals = w.globals ∧ (f w).trace = w.trace) :
    Triple G (modify f : M PUnit) (fun _ => True) P := by
  intro w hw r w' hr
  rw [run_modify] at hr; cases hr
  refine ⟨show G (f w).globals by rw [(hf w).1]; exact hw, fun _ _ => trivial, [],
    by simp [(hf w).2], by simp⟩

/-- What `Py.ext` does to a world: it appends the call, then answers from the oracle. -/
theorem run_ext (name : String) (args : List Value) (w : World) :
    Py.run (Py.ext name args) w =
      let w1 := { w with trace := w.trace.push ⟨name, args⟩ }
      match w.oracle with
      | [] => some (.error { cls := "OracleExhausted", mro := ["OracleExhausted"], msg := name }, w1)
      | .ret v :: rest => some (.ok v, { w1 with oracle := rest })
      | .raise e :: rest => some (.error e, { w1 with oracle := rest }) := by
  obtain ⟨o, tr, hp, tk, ex, gl, cf⟩ := w
  cases o with
  | nil => rfl
  | cons a rest => cases a <;> rfl

/-- `Py.ext`: it appends exactly one call, `name` with `args`, whatever the oracle answers. -/
theorem triple_ext {G : List (String × Value) → Prop} {P : Call → Prop} (name : String)
    (args : List Value) (h : P ⟨name, args⟩) : Triple G (Py.ext name args) (fun _ => True) P := by
  intro w hw r w' hr
  rw [run_ext] at hr
  have app : ∀ rest, Appended w { w with trace := w.trace.push ⟨name, args⟩, oracle := rest } P :=
    fun _ => ⟨[⟨name, args⟩], by simp, by simp [h]⟩
  have app0 : Appended w { w with trace := w.trace.push ⟨name, args⟩ } P :=
    ⟨[⟨name, args⟩], by simp, by simp [h]⟩
  cases ho : w.oracle with
  | nil => simp only [ho] at hr; cases hr; exact ⟨hw, fun _ _ => trivial, app0⟩
  | cons a rest =>
    cases a <;> simp only [ho] at hr <;> cases hr <;> exact ⟨hw, fun _ _ => trivial, app rest⟩

theorem run_tryCatch {α} (m : M α) (h : Exc → M α) (w : World) :
    Py.run (tryCatch m h) w = match Py.run m w with
      | some (.error e, w1) => Py.run (h e) w1
      | x => x := by
  simp only [Py.run, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    ExceptT.tryCatch, ExceptT.mk, ExceptT.run, bind, StateT.bind, StateT.run]
  cases hm : m w with
  | none => simp [Option.bind]
  | some p =>
    obtain ⟨r, w1⟩ := p
    cases r <;> simp [Option.bind] <;> rfl

theorem triple_tryCatch {α} {G : List (String × Value) → Prop} {Q : α → Prop} {P : Call → Prop}
    {m : M α} {h : Exc → M α} (hm : Triple G m Q P) (hh : ∀ e, Triple G (h e) Q P) :
    Triple G (tryCatch m h) Q P := by
  intro w hw r w' hr
  rw [run_tryCatch] at hr
  cases e : Py.run m w with
  | none => rw [e] at hr; cases hr
  | some p =>
    obtain ⟨r1, w1⟩ := p
    obtain ⟨hI1, hQ1, hA1⟩ := hm w hw r1 w1 e
    rw [e] at hr
    cases r1 with
    | error ex =>
      obtain ⟨hI2, hQ2, hA2⟩ := hh ex w1 hI1 r w' hr
      exact ⟨hI2, hQ2, appended_trans hA1 hA2⟩
    | ok a => cases hr; exact ⟨hI1, hQ1, hA1⟩

theorem triple_mapM {α β} {G : List (String × Value) → Prop} {P : Call → Prop} (f : α → M β)
    (hf : ∀ a, Triple G (f a) (fun _ => True) P) :
    ∀ l : List α, Triple G (l.mapM f) (fun _ => True) P
  | [] => triple_pure [] trivial
  | a :: rest => by
    simp only [List.mapM_cons]
    exact triple_bind (hf a) fun b _ =>
      triple_bind (triple_mapM f hf rest) fun bs _ => triple_pure _ trivial

/-- A failed cast: noted in the world, then a `TypeError`; no outside call. -/
theorem triple_castError {α} {G : List (String × Value) → Prop} {Q : α → Prop} {P : Call → Prop}
    (what : String) (v : Value) : Triple G (v.castError what : M α) Q P := by
  unfold Py.Value.castError
  exact triple_bind (triple_modify _ fun _ => ⟨rfl, rfl⟩) fun _ _ => by
    unfold Py.Value.typeError Py.builtinRaise Py.raise
    exact triple_throw _

/-- `readGlobal name`, when the constants hold `name ↦ v`, gives `v` and calls nothing. -/
theorem triple_readGlobal {G : List (String × Value) → Prop} {P : Call → Prop} (name : String)
    (v : Value) (hG : ∀ g, G g → g.find? (·.1 == name) = some (name, v)) :
    Triple G (Py.readGlobal name) (· = v) P := by
  unfold Py.readGlobal
  refine triple_bind triple_get fun w hw => ?_
  rw [hG _ hw]
  exact triple_pure v rfl

/-- A `FromValue` instance that makes no outside call: casting is pure, or a `TypeError`. -/
def Quiet (α : Type) [FromValue α] : Prop :=
  ∀ (v : Value) (G : List (String × Value) → Prop) (P : Call → Prop),
    Triple G (fromValue v : M α) (fun _ => True) P

theorem quiet_value : Quiet Value := fun v _ _ => triple_pure v trivial

/-- The text a value is as a `str`: a string, or a tagged string's (a `str` subclass's object). -/
def _root_.Py.Value.asStr? : Value → Option String
  | .str s => some s
  | v => v.tagged?

theorem triple_fromValue_string {G : List (String × Value) → Prop} {P : Call → Prop} (v : Value) :
    Triple G (fromValue v : M String) (fun s => v.asStr? = some s) P := by
  cases v with
  | str s => exact triple_pure _ rfl
  | record c fs =>
    show Triple G (match (Value.record c fs).tagged? with
      | some s => pure s | Option.none => (Value.record c fs).castError "expected str, got") _ P
    cases h : (Value.record c fs).tagged? with
    | some s => exact triple_pure _ (by simp [Py.Value.asStr?, h])
    | none => exact triple_castError _ _
  | _ => exact triple_castError _ _

/-- Casting a `str` itself: its text. -/
theorem triple_fromValue_str {G : List (String × Value) → Prop} {P : Call → Prop} (x : String) :
    Triple G (fromValue (Value.str x) : M String) (fun s => s = x) P := triple_pure _ rfl

theorem quiet_string : Quiet String := fun v _ _ =>
  triple_weaken (triple_fromValue_string v) (fun _ _ => trivial) (fun _ h => h)

/-- Casting to `int` makes no outside call. -/
theorem quiet_int : Quiet Int := fun v _ _ => by
  cases v <;> first | exact triple_pure _ trivial | exact triple_castError _ _

theorem quiet_list {α} [FromValue α] (h : Quiet α) : Quiet (List α) := by
  intro v G P
  cases v <;> first
    | exact triple_mapM _ (fun a => h a G P) _
    | exact triple_castError _ _

theorem quiet_prod {α β} [FromValue α] [FromValue β] (ha : Quiet α) (hb : Quiet β) :
    Quiet (α × β) := by
  intro v G P
  have two : ∀ a b : Value, Triple G (do pure ((← (fromValue a : M α)), (← (fromValue b : M β))))
      (fun _ => True) P := fun a b =>
    triple_bind (ha a G P) fun _ _ => triple_bind (hb b G P) fun _ _ => triple_pure _ trivial
  rcases v with _ | _ | _ | _ | _ | _ | xs | xs | _ | _ | _ | _ | _
  all_goals first
    | exact triple_castError _ _
    | (rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
       · exact triple_castError _ _
       · exact two a (.tuple [])
       · exact two a b
       · exact two a (.tuple (b :: c :: rest)))

theorem quiet_dict {κ ν} [FromValue κ] [FromValue ν] (hk : Quiet κ) (hv : Quiet ν) :
    Quiet (Dict κ ν) := by
  intro v G P
  cases v
  case dict es =>
    refine triple_bind (triple_mapM _ (fun kv => ?_) es) fun _ _ => triple_pure _ trivial
    obtain ⟨a, b⟩ := kv
    exact triple_bind (hk a G P) fun _ _ => triple_bind (hv b G P) fun _ _ => triple_pure _ trivial
  all_goals exact triple_castError _ _

/-- `d[k]` on a dict: the value, or a `KeyError`; no outside call. -/
theorem triple_dict_getItem {κ ν} [BEq κ] {G : List (String × Value) → Prop} {P : Call → Prop}
    (d : Dict κ ν) (k : κ) (r : String) : Triple G (d.getItem k r) (fun _ => True) P := by
  unfold Dict.getItem
  split
  · exact triple_pure _ trivial
  · exact triple_throw _

/-- A computation that changes neither the constants nor the trace (it may read or write the
heap, or fail). -/
def Silent {α} (m : M α) : Prop :=
  ∀ w r w', Py.run m w = some (r, w') → w'.globals = w.globals ∧ w'.trace = w.trace

theorem triple_of_silent {α} {G : List (String × Value) → Prop} {P : Call → Prop} {m : M α}
    (h : Silent m) : Triple G m (fun _ => True) P := by
  intro w hw r w' hr
  obtain ⟨hg, ht⟩ := h w r w' hr
  exact ⟨show G w'.globals by rw [hg]; exact hw, fun _ _ => trivial, [], by simp [ht], by simp⟩

theorem run_throw {α} (e : Exc) (w : World) : Py.run (throw e : M α) w = some (.error e, w) := rfl

theorem silent_getAttr (r : Value) (attr : String) : Silent (Py.getAttr r attr) := by
  intro w res w' h
  unfold Py.getAttr at h
  cases r
  all_goals first
    | (simp only [Py.noAttribute, Py.builtinRaise, Py.raise, run_throw] at h; cases h
       exact ⟨rfl, rfl⟩)
    | skip
  rename_i cls a
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · split at h
    · rw [run_pure] at h; cases h; exact ⟨rfl, rfl⟩
    · simp only [Py.noAttribute, Py.builtinRaise, Py.raise, run_throw] at h; cases h; exact ⟨rfl, rfl⟩
  · simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h; exact ⟨rfl, rfl⟩

theorem silent_pure {α} (a : α) : Silent (pure a : M α) := by
  intro w r w' h; rw [run_pure] at h; cases h; exact ⟨rfl, rfl⟩

theorem silent_throw {α} (e : Exc) : Silent (throw e : M α) := by
  intro w r w' h; rw [run_throw] at h; cases h; exact ⟨rfl, rfl⟩

theorem silent_bind {α β} {m : M α} {f : α → M β} (hm : Silent m) (hf : ∀ a, Silent (f a)) :
    Silent (m >>= f) := by
  intro w r w' h
  rw [run_bind] at h
  split at h
  · cases h
  · cases h; exact hm _ _ _ (by assumption)
  · rename_i a w1 h1
    obtain ⟨g1, t1⟩ := hm _ _ _ h1
    obtain ⟨g2, t2⟩ := hf a _ _ _ h
    exact ⟨g2.trans g1, t2.trans t1⟩

theorem silent_mapM {α β} {f : α → M β} (hf : ∀ a, Silent (f a)) :
    ∀ xs : List α, Silent (xs.mapM f)
  | [] => by simpa using silent_pure ([] : List β)
  | x :: xs => by
    rw [List.mapM_cons]
    exact silent_bind (hf x) fun b => silent_bind (silent_mapM hf xs) fun bs => silent_pure _

theorem silent_castError {α} (what : String) (v : Value) : Silent (Value.castError what v : M α) := by
  intro w r w' h
  unfold Value.castError Value.typeError Py.builtinRaise Py.raise at h
  rw [run_bind] at h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Py.run, ExceptT.lift,
    ExceptT.mk, liftM, monadLift, MonadLift.monadLift, bind, ExceptT.bind, StateT.bind, pure,
    ExceptT.pure, StateT.pure, Option.bind, throw, throwThe, MonadExceptOf.throw, ExceptT.run] at h
  cases h; exact ⟨rfl, rfl⟩

/-- A deep snapshot reads the heap only: no outside call, no constant changed. -/
theorem silent_derefN : ∀ (n : Nat) (v : Value), Silent (Py.derefN n v)
  | 0, v => by unfold Py.derefN; exact silent_castError _ _
  | n + 1, v => by
    cases v with
    | ref cls a =>
      unfold Py.derefN
      split
      · exact silent_bind (silent_getAttr _ _) fun c => silent_derefN n c
      · exact silent_pure _
    | list xs =>
      unfold Py.derefN
      exact silent_bind (silent_mapM (silent_derefN n) xs) fun _ => silent_pure _
    | tuple xs =>
      unfold Py.derefN
      exact silent_bind (silent_mapM (silent_derefN n) xs) fun _ => silent_pure _
    | dict es =>
      unfold Py.derefN
      exact silent_bind (silent_mapM (fun kv => silent_bind (silent_derefN n kv.2)
        fun _ => silent_pure _) es) fun _ => silent_pure _
    | _ => unfold Py.derefN; exact silent_pure _

theorem silent_deref (v : Value) : Silent (Py.deref v) := silent_derefN 64 v

theorem silent_setAttr (r : Value) (attr : String) (v : Value) : Silent (Py.setAttr r attr v) := by
  intro w res w' h
  unfold Py.setAttr at h
  cases r
  all_goals first
    | (simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h
       exact ⟨rfl, rfl⟩)
    | skip
  rename_i cls a
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · rw [run_set] at h; cases h; exact ⟨rfl, rfl⟩
  · simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h; exact ⟨rfl, rfl⟩

theorem triple_forIn {α β} {G : List (String × Value) → Prop} {P : Call → Prop}
    (f : α → β → M (ForInStep β)) (hf : ∀ a b, Triple G (f a b) (fun _ => True) P) :
    ∀ (l : List α) (b : β), Triple G (forIn l b f) (fun _ => True) P
  | [], b => by simpa using triple_pure (I := G) (Q := fun _ : β => True) (P := P) b trivial
  | a :: rest, b => by
    simp only [List.forIn_cons]
    refine triple_bind (hf a b) fun step _ => ?_
    cases step with
    | done b' => exact triple_pure b' trivial
    | yield b' => exact triple_forIn f hf rest b'

/-- `pure a` returns `a`. -/
theorem triple_pure_eq {α} {G : List (String × Value) → Prop} {P : Call → Prop} (a : α) :
    Triple G (pure a : M α) (· = a) P := triple_pure a rfl

/-- Sequencing without carrying anything about the first result. -/
theorem triple_seq {α β} {G : List (String × Value) → Prop} {R : β → Prop} {P : Call → Prop}
    {m : M α} {f : α → M β} (hm : Triple G m (fun _ => True) P) (hf : ∀ a, Triple G (f a) R P) :
    Triple G (m >>= f) R P := triple_bind hm fun a _ => hf a

/-- `f <$> m` makes the calls `m` makes. -/
theorem triple_map {α β} {G : List (String × Value) → Prop} {P : Call → Prop} (f : α → β)
    {m : M α} (h : Triple G m (fun _ => True) P) : Triple G (f <$> m) (fun _ => True) P := by
  rw [map_eq_pure_bind]
  exact triple_bind h fun _ _ => triple_pure _ trivial

/-- A computation equal to `pure a` (a builtin dunder through `Py.PyObject`, by its `@[simp]`
lemma: `Py.eq_string`, `Py.len_list`, `Py.bool_value`, …) returns `a` and calls nothing. -/
theorem triple_of_eq_pure {α} {G : List (String × Value) → Prop} {P : Call → Prop} {m : M α}
    {a : α} (h : m = pure a) : Triple G m (· = a) P := h ▸ triple_pure_eq a

/-- `mapM` of a step that is pure on every element is `pure` of the `map`. -/
theorem mapM_pure_fun {α β} (g : α → M β) (f : α → β) (h : ∀ x, g x = pure (f x)) :
    ∀ l : List α, l.mapM g = pure (l.map f)
  | [] => rfl
  | x :: rest => by simp [List.mapM_cons, h x, mapM_pure_fun g f h rest]

/-- `filterMapM` of a step that is pure on every element is `pure` of the `filterMap`. -/
theorem filterMapM_pure_fun {α β} (g : α → M (Option β)) (f : α → Option β)
    (h : ∀ x, g x = pure (f x)) : ∀ l : List α, l.filterMapM g = pure (l.filterMap f)
  | [] => rfl
  | x :: rest => by
    simp only [List.filterMapM_cons, h x, pure_bind, List.filterMap_cons]
    cases f x <;> simp [filterMapM_pure_fun g f h rest]

/-- `pure` is injective in `Py.M`. -/
theorem pure_inj {α} {a b : α} (h : (pure a : Py.M α) = pure b) : a = b := by
  have := congrArg (fun m => Py.run m default) h
  simp only [run_pure] at this
  cases this; rfl

/-! ## Core-shaped rules (`spec/CORE.md`): one loop, one `try` -/

/-- `Triple` is admissible: a rule proved for every approximation of a `partial_fixpoint` holds for
the fixpoint, so `f.fixpoint_induct` proves triples about the translator's `partial_fixpoint`
functions. -/
theorem triple_admissible {α} (G : List (String × Value) → Prop) (Q : α → Prop) (P : Call → Prop) :
    Lean.Order.admissible (fun m : M α => Triple G m Q P) := by
  unfold Triple
  apply Lean.Order.admissible_pi; intro w
  apply Lean.Order.admissible_pi; intro hw
  apply Lean.Order.admissible_pi; intro r
  apply Lean.Order.admissible_pi; intro w'
  exact Lean.Order.admissible_apply (fun w (o : Option (Except Exc α × World)) =>
      o = some (r, w') → G w'.globals ∧ (∀ a, r = .ok a → Q a) ∧ Appended w w' P) w
    (Lean.Order.Option.admissible_eq_some _ _)

/-- The loop rule for `while` (`for _ in Py.forever`, `Py.foreverLoop`, a `partial_fixpoint`): an
invariant `Inv` on the loop's state that every pass keeps (a `yield` state satisfies it) and whose
`done` state (a `break`, or an early `return` carried in the state) satisfies `Q`, with each pass's
calls satisfying `P`. Partial correctness: a loop that does not end has no result to speak of. -/
theorem triple_foreverLoop {β} {G : List (String × Value) → Prop} {P : Call → Prop}
    (body : Unit → β → M (ForInStep β)) (Inv Q : β → Prop)
    (hstep : ∀ b, Inv b → Triple G (body () b)
      (fun s => match s with | .done b' => Q b' | .yield b' => Inv b') P) :
    ∀ b, Inv b → Triple G (Py.foreverLoop body b) Q P := by
  refine Py.foreverLoop.fixpoint_induct body (fun f => ∀ b, Inv b → Triple G (f b) Q P) ?_ ?_
  · apply Lean.Order.admissible_pi; intro b
    apply Lean.Order.admissible_pi; intro _
    exact Lean.Order.admissible_apply (fun b (m : M β) => Triple G m Q P) b (triple_admissible G Q P)
  · intro f ih b hb
    refine triple_bind (hstep b hb) fun s hs => ?_
    cases s with
    | done b' => exact triple_pure b' hs
    | yield b' => exact ih b' hs

/-- `for _ in Py.forever` is `Py.foreverLoop`, so `triple_foreverLoop` applies to every `while`. -/
theorem forIn_forever {β} (b : β) (f : Unit → β → M (ForInStep β)) :
    forIn Py.forever b f = Py.foreverLoop f b := rfl

/-- The loop rule for `for x in it` over Python's iterator protocol (`Py.iterLoop`, a
`partial_fixpoint`). `Py.nextOpt` is a `partial def`, so what it does is a hypothesis: here, that it
keeps the invariant and its calls satisfy `P`, whatever it returns. -/
theorem triple_iterLoop {β} {G : List (String × Value) → Prop} {P : Call → Prop} (it : Value)
    (f : Value → β → M (ForInStep β)) (Inv Q : β → Prop) (hQ : ∀ b, Inv b → Q b)
    (hnext : Triple G (Py.nextOpt it) (fun _ => True) P)
    (hstep : ∀ x b, Inv b → Triple G (f x b)
      (fun s => match s with | .done b' => Q b' | .yield b' => Inv b') P) :
    ∀ b, Inv b → Triple G (Py.iterLoop it f b) Q P := by
  refine Py.iterLoop.fixpoint_induct it f (fun g => ∀ b, Inv b → Triple G (g b) Q P) ?_ ?_
  · apply Lean.Order.admissible_pi; intro b
    apply Lean.Order.admissible_pi; intro _
    exact Lean.Order.admissible_apply (fun b (m : M β) => Triple G m Q P) b (triple_admissible G Q P)
  · intro g ih b hb
    refine triple_bind hnext fun o _ => ?_
    cases o with
    | none => exact triple_pure b (hQ b hb)
    | some x =>
      refine triple_bind (hstep x b hb) fun s hs => ?_
      cases s with
      | done b' => exact triple_pure b' hs
      | yield b' => exact ih b' hs

/-- `for x in Py.PyIter.mk it` is `Py.iterLoop`. -/
theorem forIn_pyIter {β} (it : Value) (b : β) (f : Value → β → M (ForInStep β)) :
    forIn (Py.PyIter.mk it) b f = Py.iterLoop it f b := rfl

set_option linter.unusedSimpArgs false in
/-- `try: m finally: f` (`tryFinally`): `f` runs after `m` whatever `m` gave; an exception from
`f` replaces `m`'s result, as in Python. -/
theorem run_tryFinally {α β} (m : M α) (f : M β) (w : World) :
    Py.run (tryFinally m f) w = match Py.run m w with
      | none => none
      | some (r, w1) => match Py.run f w1 with
        | none => none
        | some (.ok _, w2) => some (r, w2)
        | some (.error e, w2) => some (.error e, w2) := by
  have hr : ∀ x : Option (Except Exc α), (match x with | some (Except.ok _) => f | _ => f) = f := by
    intro x; split <;> rfl
  cases hm : m w with
  | none =>
    simp [Py.run, tryFinally, MonadFinally.tryFinally', ExceptT.run, ExceptT.mk, StateT.run, bind,
      ExceptT.bind, ExceptT.bindCont, StateT.bind, ExceptT.map, Functor.map, StateT.map, Option.bind,
      pure, StateT.pure, ExceptT.pure, hm, hr]
  | some p =>
    obtain ⟨r, w1⟩ := p
    cases hf : f w1 with
    | none =>
      cases r <;> simp [Py.run, tryFinally, MonadFinally.tryFinally', ExceptT.run, ExceptT.mk, StateT.run, bind,
        ExceptT.bind, ExceptT.bindCont, StateT.bind, ExceptT.map, Functor.map, StateT.map, Option.bind,
        pure, StateT.pure, ExceptT.pure, hm, hr, hf]
    | some q =>
      obtain ⟨r2, w2⟩ := q
      cases r <;> cases r2 <;>
      simp [Py.run, tryFinally, MonadFinally.tryFinally', ExceptT.run, ExceptT.mk, StateT.run, bind,
        ExceptT.bind, ExceptT.bindCont, StateT.bind, ExceptT.map, Functor.map, StateT.map, Option.bind,
        pure, StateT.pure, ExceptT.pure, hm, hr, hf]

/-- The core `try … finally` rule: `m`'s result condition holds when the whole returns, and the
calls of both satisfy `P`. -/
theorem triple_tryFinally {α β} {G : List (String × Value) → Prop} {Q : α → Prop}
    {P : Call → Prop} {m : M α} {f : M β} (hm : Triple G m Q P)
    (hf : Triple G f (fun _ => True) P) : Triple G (tryFinally m f) Q P := by
  intro w hw r w' hr
  rw [run_tryFinally] at hr
  cases e : Py.run m w with
  | none => rw [e] at hr; cases hr
  | some p =>
    obtain ⟨r1, w1⟩ := p
    obtain ⟨hI1, hQ1, hA1⟩ := hm w hw r1 w1 e
    rw [e] at hr
    simp only at hr
    cases ef : Py.run f w1 with
    | none => rw [ef] at hr; cases hr
    | some q =>
      obtain ⟨r2, w2⟩ := q
      obtain ⟨hI2, -, hA2⟩ := hf w1 hI1 r2 w2 ef
      rw [ef] at hr
      cases r2 with
      | ok _ => cases hr; exact ⟨hI2, hQ1, appended_trans hA1 hA2⟩
      | error ex => cases hr; exact ⟨hI2, fun _ h => by simp at h, appended_trans hA1 hA2⟩

/-- `for x in l` with an invariant on the loop state: each step, on an element of `l` and a state
satisfying `Inv`, gives a state satisfying `Inv` (whether it breaks or goes on). -/
theorem triple_forIn_inv {α β} {G : List (String × Value) → Prop} {P : Call → Prop}
    (f : α → β → M (ForInStep β)) (Inv : β → Prop) :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, Inv b → Triple G (f a b)
        (fun s => match s with | .done b' => Inv b' | .yield b' => Inv b') P) →
      ∀ b, Inv b → Triple G (forIn l b f) Inv P
  | [], _, b, hb => by simpa using triple_pure (I := G) (P := P) b hb
  | a :: rest, hf, b, hb => by
    simp only [List.forIn_cons]
    refine triple_bind (hf a List.mem_cons_self b hb) fun step hs => ?_
    cases step with
    | done b' => exact triple_pure b' hs
    | yield b' => exact triple_forIn_inv f Inv rest (fun x hx => hf x (List.mem_cons_of_mem a hx)) b' hs

/-- `for x in l` with an invariant over the elements already done: each step, on the next element
after `done`, keeps it with that element added; a `break` must leave it holding of all of `l`. -/
theorem triple_forIn_prefix {α β} {G : List (String × Value) → Prop} {P : Call → Prop}
    (f : α → β → M (ForInStep β)) (l : List α) (Inv : List α → β → Prop)
    (hf : ∀ done a rest b, done ++ a :: rest = l → Inv done b → Triple G (f a b)
      (fun s => match s with | .done b' => Inv l b' | .yield b' => Inv (done ++ [a]) b') P) :
    ∀ b, Inv [] b → Triple G (forIn l b f) (Inv l) P := by
  suffices h : ∀ rest done b, done ++ rest = l → Inv done b → Triple G (forIn rest b f) (Inv l) P from
    fun b hb => h l [] b rfl hb
  intro rest
  induction rest with
  | nil => intro done b h hb; simp at h; subst h; simpa using triple_pure (I := G) (P := P) b hb
  | cons a rest ih =>
    intro done b h hb
    simp only [List.forIn_cons]
    refine triple_bind (hf done a rest b h hb) fun step hs => ?_
    cases step with
    | done b' => exact triple_pure b' hs
    | yield b' => exact ih (done ++ [a]) b' (by simp [← h]) hs

theorem quiet_bool : Quiet Bool := fun v _ _ => by
  cases v <;> first | exact triple_pure _ trivial | exact triple_castError _ _
theorem quiet_float : Quiet Float := fun v _ _ => by
  cases v <;> first | exact triple_pure _ trivial | exact triple_castError _ _
theorem quiet_option {α} [FromValue α] (h : Quiet α) : Quiet (Option α) := fun v G P => by
  cases v
  case none => exact triple_pure _ trivial
  all_goals exact triple_map _ (h _ G P)

/-- `mapM` with a result condition on each element. -/
theorem triple_mapM_all {α β} {G : List (String × Value) → Prop} {P : Call → Prop} (f : α → M β)
    (R : β → Prop) : ∀ l : List α, (∀ a ∈ l, Triple G (f a) R P) →
      Triple G (l.mapM f) (fun bs => bs.length = l.length ∧ ∀ b ∈ bs, R b) P
  | [], _ => triple_pure [] ⟨rfl, by simp⟩
  | a :: rest, hf => by
    simp only [List.mapM_cons]
    exact triple_bind (hf a List.mem_cons_self) fun b hb =>
      triple_bind (triple_mapM_all f R rest fun x hx => hf x (List.mem_cons_of_mem a hx))
        fun bs ⟨hl, hbs⟩ => triple_pure _ ⟨by simp [hl], by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact hbs x hx⟩

/-- `str(v)`: an outside object's `__str__` is one call; anything else none. -/
theorem triple_strM {G : List (String × Value) → Prop} (v : Value) :
    Triple G (Py.Value.strM v) (fun _ => True) (fun _ => True) := by
  unfold Py.Value.strM
  split
  · refine triple_bind (triple_ext _ _ trivial) fun r _ => ?_
    split
    · exact triple_pure _ trivial
    · unfold Py.Value.typeError Py.builtinRaise Py.raise; exact triple_throw _
  · exact triple_pure _ trivial

/-- `iter(v)` on a value: its items, or a `TypeError`; no outside call. -/
theorem triple_iter {G : List (String × Value) → Prop} {P : Call → Prop} (v : Value) :
    Triple G (Py.Value.iter v) (fun _ => True) P := by
  unfold Py.Value.iter
  split <;> first | exact triple_pure _ trivial |
    (unfold Py.Value.typeError Py.builtinRaise Py.raise; exact triple_throw _)

/-- `Py.alloc`, `Py.token`, `Py.markExited`, `Py.exitedQ` touch neither the constants nor the
trace. -/
theorem silent_alloc (cls : String) : Silent (Py.alloc cls) := by
  intro w r w' h
  unfold Py.alloc at h
  simp only [run_bind, run_get, run_set, run_pure] at h
  cases h; exact ⟨rfl, rfl⟩
theorem silent_token : Silent Py.token := by
  intro w r w' h
  unfold Py.token at h
  simp only [run_bind, run_get, run_set, run_pure] at h
  cases h; exact ⟨rfl, rfl⟩
theorem silent_markExited (t : Nat) : Silent (Py.markExited t) := by
  intro w r w' h
  unfold Py.markExited at h
  rw [run_modify] at h
  cases h; exact ⟨rfl, rfl⟩
theorem silent_exitedQ (t : Nat) : Silent (Py.exitedQ t) := by
  intro w r w' h
  unfold Py.exitedQ at h
  simp only [run_bind, run_get, run_pure] at h
  cases h; exact ⟨rfl, rfl⟩
theorem quiet_unit : Quiet Unit := fun v _ _ => by
  cases v <;> first | exact triple_pure _ trivial | exact triple_castError _ _

/-- `str(v)`, for any condition on calls that a `__str__` call meets. -/
theorem triple_strM_of {G : List (String × Value) → Prop} {P : Call → Prop} (v : Value)
    (hP : ∀ cls args, P ⟨cls ++ ".__str__", args⟩) :
    Triple G (Py.Value.strM v) (fun _ => True) P := by
  unfold Py.Value.strM
  split
  · refine triple_bind (triple_ext _ _ (hP _ _)) fun r _ => ?_
    split
    · exact triple_pure _ trivial
    · unfold Py.Value.typeError Py.builtinRaise Py.raise; exact triple_throw _
  · exact triple_pure _ trivial

/-- `getattr(o, a, d)`: no outside call. -/
theorem triple_getAttrOr {G : List (String × Value) → Prop} {P : Call → Prop} (r : Value)
    (a : String) (d : Value) : Triple G (Py.getAttrOr r a d) (fun _ => True) P := by
  unfold Py.getAttrOr
  refine triple_tryCatch (triple_of_silent (silent_getAttr r a)) fun e => ?_
  split
  · exact triple_pure _ trivial
  · exact triple_throw _

/-- `raise o` for a heap exception: its message may ask an outside object's `__str__`. -/
theorem triple_raiseObj {α} {G : List (String × Value) → Prop} {P : Call → Prop} {Q : α → Prop}
    (cls : String) (mro : List String) (o : Value)
    (hP : ∀ c args, P ⟨c ++ ".__str__", args⟩) : Triple G (Py.raiseObj cls mro o : M α) Q P := by
  unfold Py.raiseObj Py.excMessage
  refine triple_bind (Q := fun _ => True) (triple_bind (triple_getAttrOr o "args" _) fun v _ => ?_)
    fun _ _ => ?_
  · split
    · exact triple_pure _ trivial
    · exact triple_strM_of _ hP
    · exact triple_pure _ trivial
  · split <;> exact triple_throw _

/-- `mapM` over a `map` is `mapM` of the composite. -/
theorem mapM_map' {α β γ} (f : α → β) (g : β → M γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM (g ∘ f)
  | [] => rfl
  | x :: rest => by simp [List.mapM_cons, mapM_map' f g rest]

/-- A bind that returned: both parts returned. -/
theorem run_bind_ok {α β} {m : M α} {f : α → M β} {w w' : World} {b : β}
    (h : Py.run (m >>= f) w = some (.ok b, w')) :
    ∃ a w1, Py.run m w = some (.ok a, w1) ∧ Py.run (f a) w1 = some (.ok b, w') := by
  rw [run_bind] at h
  cases e : Py.run m w with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨r, w1⟩ := p
    rw [e] at h
    cases r with
    | error ex => cases h
    | ok a => exact ⟨a, w1, rfl, h⟩

end Py.Effects