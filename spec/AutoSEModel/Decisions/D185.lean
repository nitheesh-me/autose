/-
Decision #185 (https://github.com/nitheesh-me/autose/discussions/185, from #183): when the key a
provider's card should show is `AUTOSE_API_KEY`'s, what happens to Remove for the key saved in
the credentials file?

The options are stated over a card function `V` from what the store and the session know about
one provider (`Keys`) to what its Settings card shows (`Card`). "The key in use" is the configured
provider's current key: `AUTOSE_API_KEY`'s at start-up when it is set (DR-036.c5), and a key saved
afterwards from then on (DR-058). The input is the #183 one: a key saved for the provider
(`…wxyz`) and `AUTOSE_API_KEY` (`…abcd`) in use.

Decided: option 2 (#185, implemented for #183). `today` is the card since then; `before` is the
card #183 reported.

Writing them down showed that the old card could not be kept as it was and also show the key in use:
Remove is offered only for a `stored` label, and the saved key is removable today, so with a saved
key under an overriding variable the label has to be `stored`, which is not the key in use.

None of these theorems is tagged; they record the decision, not a claim.
-/
namespace AutoSE.Decisions.D185

/-- What the card can say a shown key came from (`KeyView.source`). -/
inductive Source
  | stored | environment | config | none
  deriving DecidableEq, Repr

/-- What is known about one provider's keys. `inUse` is the configured provider's current key
(`""`: none), `fromEnv` whether it is `AUTOSE_API_KEY`'s. Keys are their tails here. -/
structure Keys where
  stored : Option String
  inUse : String
  fromEnv : Bool
  deriving DecidableEq, Repr

/-- What the card shows: the key whose tail it shows, its label, whether Remove is offered,
an overridden saved key shown beside it (option 2), and whether Remove asks first (option 3). -/
structure Card where
  shown : Option String
  source : Source
  removable : Bool
  overridden : Option String
  confirm : Bool
  deriving DecidableEq, Repr

abbrev CardFn := Keys → Card

/-- The #183 input: `…wxyz` saved, `AUTOSE_API_KEY`'s `…abcd` in use. -/
def scenario : Keys := { stored := some "wxyz", inUse := "abcd", fromEnv := true }

/-- Before #183: `CredentialStore.view` looked at the file first, and the card offered Remove only
for a `stored` label (`settings.js`). -/
def before : CardFn := fun k =>
  match k.stored with
  | some s => { shown := some s, source := .stored, removable := true, overridden := none,
                confirm := false }
  | none =>
    if k.inUse = "" then { shown := none, source := .none, removable := false, overridden := none,
                           confirm := false }
    else { shown := some k.inUse, source := if k.fromEnv then .environment else .config,
           removable := false, overridden := none, confirm := false }

/-- The card shows the key in use, labelled `environment` when it is `AUTOSE_API_KEY`'s. -/
def labelShowsKeyInUse (V : CardFn) : Prop :=
  ∀ k, k.inUse ≠ "" → (V k).shown = some k.inUse ∧ (k.fromEnv = true → (V k).source = .environment)

/-- Remove is offered only next to a `stored` label (today's `settings.js`). -/
def removeOnlyForStored (V : CardFn) : Prop := ∀ k, (V k).removable = true → (V k).source = .stored

/-- A saved key can be removed from the card (today's behaviour). -/
def savedKeyRemovable (V : CardFn) : Prop := ∀ k, k.stored.isSome → (V k).removable = true

/-- 1. Show the key in use; Remove only for a `stored` label, so none while the variable wins. -/
def option1 (V : CardFn) : Prop := labelShowsKeyInUse V ∧ removeOnlyForStored V

/-- 2. Show the key in use, and the overridden saved key beside it, with Remove. -/
def option2 (V : CardFn) : Prop :=
  labelShowsKeyInUse V ∧ savedKeyRemovable V ∧
  ∀ k s, k.inUse ≠ "" → k.stored = some s → s ≠ k.inUse → (V k).overridden = some s

/-- 3. Show the key in use, keep Remove for the saved key, and ask before removing one that is
not the key in use. -/
def option3 (V : CardFn) : Prop :=
  labelShowsKeyInUse V ∧ savedKeyRemovable V ∧
  ∀ k s, k.inUse ≠ "" → k.stored = some s → s ≠ k.inUse → (V k).confirm = true

theorem before_shows_the_saved_key : before scenario =
    { shown := some "wxyz", source := .stored, removable := true, overridden := none,
      confirm := false } := rfl

/-- The old card kept Remove for every saved key, offered only for `stored`, and did not show
the key in use: it met none of the three options. -/
theorem before_meets_none :
    removeOnlyForStored before ∧ savedKeyRemovable before ∧ ¬ labelShowsKeyInUse before ∧
    ¬ option1 before ∧ ¬ option2 before ∧ ¬ option3 before := by
  have hl : ¬ labelShowsKeyInUse before := fun h => by
    have := (h scenario (by decide)).1
    simp [before, scenario] at this
  refine ⟨fun k hk => ?_, fun k hk => ?_, hl, fun h => hl h.1, fun h => hl h.1, fun h => hl h.1⟩
  · unfold before at hk ⊢
    split at hk
    · rfl
    · split at hk <;> simp at hk
  · unfold before
    cases hs : k.stored with
    | none => simp [hs] at hk
    | some s => rfl

/-- The conflict: no card shows the key in use, offers Remove only for `stored`, and keeps every
saved key removable. The #183 input is where they meet. -/
theorem label_remove_conflict (V : CardFn) :
    labelShowsKeyInUse V → removeOnlyForStored V → savedKeyRemovable V → False := by
  intro hl hr hs
  have hsrc := (hl scenario (by decide)).2 rfl
  have hrem := hr scenario (hs scenario rfl)
  rw [hsrc] at hrem
  cases hrem

/-- So option 1 gives up removing a saved key from the card while the variable is in use. -/
theorem option1_drops_remove (V : CardFn) (h : option1 V) : (V scenario).removable = false := by
  cases hv : (V scenario).removable
  · rfl
  · have := h.2 scenario hv
    rw [(h.1 scenario (by decide)).2 rfl] at this
    cases this

/-- Each option can be met. -/
def card1 : CardFn := fun k =>
  if k.inUse = "" then before k
  else { shown := some k.inUse, source := if k.fromEnv then .environment
           else if k.stored = some k.inUse then .stored else .config,
         removable := !k.fromEnv && k.stored = some k.inUse, overridden := none, confirm := false }

def card2 : CardFn := fun k =>
  if k.inUse = "" then before k
  else { shown := some k.inUse, source := if k.fromEnv then .environment
           else if k.stored = some k.inUse then .stored else .config,
         removable := k.stored.isSome,
         overridden := match k.stored with
           | some s => if s = k.inUse then none else some s
           | none => none,
         confirm := false }

def card3 : CardFn := fun k =>
  if k.inUse = "" then before k
  else { shown := some k.inUse, source := if k.fromEnv then .environment
           else if k.stored = some k.inUse then .stored else .config,
         removable := k.stored.isSome, overridden := none,
         confirm := match k.stored with
           | some s => s != k.inUse
           | none => false }

theorem card1_meets_option1 : option1 card1 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp (config := { contextual := true }) [card1, hk]
  · unfold card1 at hk ⊢
    by_cases h0 : k.inUse = ""
    · simp only [h0, ite_true] at hk ⊢
      unfold before at hk ⊢
      split at hk
      · rfl
      · split at hk <;> simp at hk
    · simp only [h0, ite_false] at hk ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
      simp [hk.1, hk.2]

theorem card2_meets_option2 : option2 card2 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k s h0 hs hne => ?_⟩
  · simp (config := { contextual := true }) [card2, hk]
  · unfold card2
    by_cases h0 : k.inUse = ""
    · simp only [h0, ite_true]
      unfold before
      cases hs : k.stored with
      | none => simp [hs] at hk
      | some s => rfl
    · simp [h0, hk]
  · simp [card2, h0, hs, hne]

theorem card3_meets_option3 : option3 card3 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k s h0 hs hne => ?_⟩
  · simp (config := { contextual := true }) [card3, hk]
  · unfold card3
    by_cases h0 : k.inUse = ""
    · simp only [h0, ite_true]
      unfold before
      cases hs : k.stored with
      | none => simp [hs] at hk
      | some s => rfl
    · simp [h0, hk]
  · simp [card3, h0, hs, hne]

/-- The card since #183 (`CredentialStore.view` with the configured key, and `settings.js`): the
configured provider's current key is shown when it is `AUTOSE_API_KEY`'s or differs from the saved
one, labelled `environment` or `config`, with the saved key's tail beside it (`KeyView.saved`) and
Remove next to that line; otherwise the card is as before. -/
def today : CardFn := fun k =>
  if k.inUse ≠ "" ∧ (k.fromEnv = true ∨ (k.stored.isSome = true ∧ k.stored ≠ some k.inUse)) then
    { shown := some k.inUse, source := if k.fromEnv then .environment else .config,
      removable := k.stored.isSome, overridden := k.stored, confirm := false }
  else before k

theorem today_shows_the_key_in_use : today scenario =
    { shown := some "abcd", source := .environment, removable := true, overridden := some "wxyz",
      confirm := false } := by decide

/-- The decision, met: today's card is option 2. -/
theorem today_meets_option2 : option2 today := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k s h0 hs hne => ?_⟩
  · unfold today
    split
    · exact ⟨rfl, fun he => by simp [he]⟩
    · rename_i hc
      have hf : k.fromEnv = false := by
        cases h : k.fromEnv
        · rfl
        · exact absurd ⟨hk, Or.inl h⟩ hc
      unfold before
      cases hs : k.stored with
      | none => simp [hk, hf]
      | some s =>
        by_cases he : s = k.inUse
        · simp [hf, he]
        · exact absurd ⟨hk, Or.inr ⟨by simp [hs], by simp [hs]; exact he⟩⟩ hc
  · unfold today
    split
    · exact hk
    · unfold before
      cases hs : k.stored with
      | none => simp [hs] at hk
      | some s => rfl
  · unfold today
    split
    · simpa using hs
    · rename_i hc
      exact absurd ⟨h0, Or.inr ⟨by simp [hs], by simp [hs]; exact hne⟩⟩ hc

/-- And so it gives up `removeOnlyForStored`, as `label_remove_conflict` says it must. -/
theorem today_offers_remove_beside_environment : ¬ removeOnlyForStored today := fun h => by
  have := h scenario (by decide)
  simp [today, scenario] at this

end AutoSE.Decisions.D185
