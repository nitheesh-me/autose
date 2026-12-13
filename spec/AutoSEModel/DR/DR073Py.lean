/-
DR-073 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`), over every
oracle: `Py.Effects.Triple` (`AutoSEModel/Py/Effects.lean`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import AutoSEModel.Py.ValueLemmas
import PyExtracted.Src.Gui.Cli

namespace AutoSE.DR.DR_073

open Py Py.Effects

/-- `child_environment` makes no `subprocess.run` call: its only outside calls read the
environment. -/
theorem child_env_calls (G : List (String × Value) → Prop) (u : Bool) :
    Triple G (Py.«logic».«common».«environment».«child_environment» u) (fun _ => True)
      (fun c => c.name ≠ "subprocess.run") := by
  unfold Py.«logic».«common».«environment».«child_environment»
  simp only []
  refine triple_seq ?_ fun env => ?_
  · refine triple_seq ?_ fun items => ?_
    · refine triple_seq ?_ fun v2 => (quiet_list (quiet_prod quiet_string quiet_string)) v2 G _
      exact triple_seq (triple_ext _ _ (by decide)) fun v1 => triple_ext _ _ (by simp)
    · refine triple_seq (triple_map _ (triple_mapM _ (fun x => ?_) _)) fun _ => triple_pure _ trivial
      split
      · exact triple_pure _ trivial
      · exact triple_pure _ trivial
  · split
    · exact triple_pure _ trivial
    · exact triple_pure _ trivial

/-- No key of `child_environment`'s result names AutoSE's own settings: none starts, upper-cased,
with `AUTOSE_`, whatever environment the oracle hands it. -/
theorem child_env_strips (G : List (String × Value) → Prop) (u : Bool) :
    Triple G (Py.«logic».«common».«environment».«child_environment» u)
      (fun d => ∀ e ∈ d.entries,
        Py.Str.startswith (Py.Str.upper e.1) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false)
      (fun c => c.name ≠ "subprocess.run") := by
  unfold Py.«logic».«common».«environment».«child_environment»
  simp only []
  refine triple_bind (Q := fun d : Py.Dict String String => ∀ e ∈ d.entries,
    Py.Str.startswith (Py.Str.upper e.1) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false)
    ?_ fun env h => ?_
  · refine triple_seq ?_ fun items => ?_
    · refine triple_seq ?_ fun v2 => (quiet_list (quiet_prod quiet_string quiet_string)) v2 G _
      exact triple_seq (triple_ext _ _ (by decide)) fun v1 => triple_ext _ _ (by simp)
    · rw [mapM_pure_fun _ (fun x : String × String =>
          if (!Py.Str.startswith (Py.Str.upper x.1)
            Py.«logic».«common».«environment».«AUTOSE_PREFIX») = true then [(x.1, x.2)] else [])
          (fun x => by split <;> rfl)]
      simp only [map_pure, pure_bind]
      refine triple_pure _ (Py.Dict.ofList_keys _ (fun k => Py.Str.startswith (Py.Str.upper k) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false) ?_)
      intro e he
      simp only [List.mem_flatten, List.mem_map] at he
      obtain ⟨l, ⟨x, _, rfl⟩, hl⟩ := he
      split at hl
      · rename_i hc
        simp at hl; subst hl; simpa using hc
      · simp at hl
  · split
    · exact triple_pure _ (Py.Dict.set_keys env _ _ (fun k => Py.Str.startswith (Py.Str.upper k) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false) h (by decide +kernel))
    · exact triple_pure _ h

/-- Nothing else is dropped: when the oracle hands `os.environ.items()` back as a list of string
pairs, every pair whose key does not start, upper-cased, with `AUTOSE_` is in the result. -/
theorem child_env_keeps (w : World) (u : Bool) (v1 : Value) (env : List (String × String))
    (rest : List Answer) (h0 : w.oracle = .ret v1 :: .ret (encodePairs env) :: rest) :
    ∃ d w', Py.run (Py.«logic».«common».«environment».«child_environment» u) w = some (.ok d, w') ∧
      ∀ k v, (k, v) ∈ env →
        Py.Str.startswith (Py.Str.upper k) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false →
        d.contains k = true := by
  unfold Py.«logic».«common».«environment».«child_environment»
  simp only [map_eq_pure_bind, run_bind, run_ext, h0, fromValue_encodePairs, run_pure]
  rw [mapM_pure_fun _ (fun x : String × String =>
      if (!Py.Str.startswith (Py.Str.upper x.1)
        Py.«logic».«common».«environment».«AUTOSE_PREFIX») = true then [(x.1, x.2)] else [])
      (fun x => by split <;> rfl)]
  simp only [run_pure]
  have hmem : ∀ k v, (k, v) ∈ env →
      Py.Str.startswith (Py.Str.upper k) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false →
      (Py.Dict.ofList (env.map (fun x : String × String =>
        if (!Py.Str.startswith (Py.Str.upper x.1)
          Py.«logic».«common».«environment».«AUTOSE_PREFIX») = true then [(x.1, x.2)] else [])).flatten).contains k = true := by
    intro k v hk hs
    apply Py.Dict.ofList_contains _ k v
    simp only [List.mem_flatten, List.mem_map]
    exact ⟨_, ⟨(k, v), hk, rfl⟩, by simp [hs]⟩
  split
  · exact ⟨_, _, rfl, fun k v hk hs => Py.Dict.set_contains_other _ _ _ _ (hmem k v hk hs)⟩
  · exact ⟨_, _, rfl, hmem⟩

/-- DR-073.c1 on the extracted `child_environment`: the child's environment is this process's
with the `AUTOSE_` prefix removed. No key of the result starts, upper-cased, with `AUTOSE_`
(over every oracle), and every other key of the environment is kept. -/
@[dr_claim "DR-073.c1"]
theorem child_env_is_stripped_environment (u : Bool) :
    Triple (fun _ => True) (Py.«logic».«common».«environment».«child_environment» u)
      (fun d => ∀ e ∈ d.entries,
        Py.Str.startswith (Py.Str.upper e.1) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false)
      (fun c => c.name ≠ "subprocess.run") ∧
    ∀ (w : World) (v1 : Value) (env : List (String × String)) (rest : List Answer),
      w.oracle = .ret v1 :: .ret (encodePairs env) :: rest →
      ∃ d w', Py.run (Py.«logic».«common».«environment».«child_environment» u) w = some (.ok d, w') ∧
        ∀ k v, (k, v) ∈ env →
          Py.Str.startswith (Py.Str.upper k) Py.«logic».«common».«environment».«AUTOSE_PREFIX» = false →
          d.contains k = true :=
  ⟨child_env_strips _ u, fun w v1 env rest h0 => child_env_keeps w u v1 env rest h0⟩

/-- What `_open_browser` asks the operating system to run, whatever the oracle answers (the
environment, the outcome): every `subprocess.run` call it makes runs `sys.executable` with `-I`,
then `-c` and the one-line program that opens `url` with Python's own `webbrowser`. -/
theorem open_browser_argv (exe url : String) :
    Triple (fun g => g.find? (·.1 == "sys.executable") = some ("sys.executable", .str exe))
      (Py.«gui».«cli».«_open_browser» url) (fun _ => True)
      (fun c => c.name = "subprocess.run" → c.args.head? = some (Py.toValue [Py.toValue exe,
        Py.toValue "-I", Py.toValue "-c", Py.toValue Py.«gui».«cli».«_OPEN_URL», Py.toValue url])) := by
  unfold Py.«gui».«cli».«_open_browser»
  refine triple_bind (Q := fun _ => True) (triple_tryCatch ?_ ?_) (fun _ _ => triple_pure _ trivial)
  · refine triple_bind (Q := fun _ => True) ?_ (fun _ _ => triple_pure _ trivial)
    refine triple_bind (Q := (· = Py.toValue [Py.toValue exe, Py.toValue "-I", Py.toValue "-c",
      Py.toValue Py.«gui».«cli».«_OPEN_URL», Py.toValue url])) ?_ (fun v7 h7 => ?_)
    · refine triple_bind (Q := (· = [Py.toValue exe, Py.toValue "-I", Py.toValue "-c",
        Py.toValue Py.«gui».«cli».«_OPEN_URL», Py.toValue url])) ?_ (fun v5 h5 => ?_)
      · refine triple_bind (Q := (· = Py.toValue exe)) ?_ (fun v4 h4 => ?_)
        · refine triple_bind (Q := (· = exe)) ?_ (fun v3 h3 => ?_)
          · refine triple_bind (triple_readGlobal "sys.executable" (.str exe) (fun g hg => hg))
              (fun v2 h2 => ?_)
            subst h2
            exact triple_weaken (triple_fromValue_string _) (fun s hs => by cases hs; rfl) (fun _ h => h)
          · subst h3; exact triple_pure_eq _
        · subst h4; exact triple_pure_eq _
      · subst h5; exact triple_pure_eq _
    · subst h7
      refine triple_bind (Q := fun _ => True) ?_ (fun v8 _ => ?_)
      · exact triple_bind (triple_weaken (child_env_calls _ false) (fun _ h => h)
          (fun c hc h => absurd h hc)) fun _ _ => triple_pure _ trivial
      · exact triple_ext _ _ (fun _ => rfl)
  · intro e
    split
    · exact triple_pure _ trivial
    · exact triple_throw _

/-- **DR-073.c8** on the extracted `_open_browser`: "`-I` keeps that child from importing a
`webbrowser.py` from the directory AutoSE was started in." Every `subprocess.run` call it makes
runs `sys.executable -I -c "import sys, webbrowser; webbrowser.open(sys.argv[1])" url`, whatever
the oracle answers. -/
@[dr_claim "DR-073.c8" "DR-073.c901"]
theorem open_browser_isolated (exe url : String) :
    Py.«gui».«cli».«_OPEN_URL» = "import sys, webbrowser; webbrowser.open(sys.argv[1])" ∧
    Triple (fun g => g.find? (·.1 == "sys.executable") = some ("sys.executable", .str exe))
      (Py.«gui».«cli».«_open_browser» url) (fun _ => True)
      (fun c => c.name = "subprocess.run" →
        c.args.head? = some (.list [.str exe, .str "-I", .str "-c",
          .str "import sys, webbrowser; webbrowser.open(sys.argv[1])", .str url])) :=
  ⟨rfl, open_browser_argv exe url⟩

end AutoSE.DR.DR_073
