/-
What a page that opens mid-turn can rebuild (`src/gui/bridge.py`, DR-029, DR-033): the frame bus's
replay window (`_Bus.publish` / `subscribe`), one session's turn record (`_Live.record`,
`_Live.reset_turn`), and the timeline-then-stream hand-over (`_on_event` / `snapshot`).

The bus is modelled by the frames published so far: frame ids are 1, 2, … in publication order,
and the history (`deque(maxlen=600)`) is the last 600 of them, so `subscribe(since)` replays the
kept frames after `since` — `drop (max since first)`. The differential test checks that against
the real `_Bus`.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Live

/-! ### The frame bus -/

/-- `_FRAME_HISTORY`. -/
def frameHistory : Nat := 600

/-- `_Bus.subscribe(since)` after `frames` were published: what it replays. -/
@[py_mirror "gui.bridge._Bus.subscribe" "gui.bridge._Bus.publish" "gui.bridge._Bus.sequence"]
def replay {F : Type} (frames : List F) (since : Nat) : List F :=
  let first := frames.length - min frames.length frameHistory
  frames.drop (max since first)

/-- DR-029: frames are numbered and retained, so a browser that reloads mid-turn and reconnects
from the last frame it saw replays exactly what it missed — every frame up to the window. -/
@[dr_claim "DR-029.c2"]
theorem reload_replays_missed {F : Type} (seen missed : List F) (h : missed.length ≤ frameHistory) :
    replay (seen ++ missed) seen.length = missed := by
  simp only [replay, List.length_append]
  have : max seen.length (seen.length + missed.length - min (seen.length + missed.length) frameHistory)
      = seen.length := by
    simp only [Nat.max_def]; split <;> omega
  rw [this, List.drop_left]

/-! ### One session's turn record -/

inductive Kind where
  | workflowStarted
  | stageStarted
  | stageOutputDelta
  | reasoningDelta
  | reasoning
  /-- Any other event type (`classification_started`, `tool_called`, …), by a tag. -/
  | other (tag : Nat)
  deriving DecidableEq, Repr

/-- `_STREAMED_EVENTS`. -/
def streamed : Kind → Bool
  | .stageOutputDelta | .reasoningDelta => true
  | _ => false

/-- `_TIMELINE_LIMIT`, `_STREAM_TAIL`. -/
def timelineLimit : Nat := 400
def streamTail : Nat := 6000

def tail (n : Nat) (xs : List Char) : List Char := xs.drop (xs.length - n)

structure LiveSt where
  timeline : List Kind := []
  narration : List Char := []
  thinking : List Char := []
  deriving DecidableEq, Repr

/-- The timeline's tail with its oldest entry that is not `workflow_started` dropped, or its
oldest entry when every one is: `next((i for i in range(1, …) if … != "workflow_started"), 1)`. -/
def dropOther : List Kind → List Kind
  | [] => []
  | k :: ks =>
    if k == .workflowStarted && ks.any (· != .workflowStarted) then k :: dropOther ks else ks

/-- Before #181: a full timeline lost one entry, never the head and never `workflow_started`. -/
def trimBefore : List Kind → List Kind
  | [] => []
  | h :: t => h :: dropOther t

/-- `_PINNED_EVENTS`: what a page that opens late needs to draw the stages and mark them. -/
def pinned : Kind → Bool
  | .workflowStarted | .stageStarted => true
  | _ => false

/-- The list with its first entry satisfying `p` removed; `none` when there is none
(`next((i for i in … if …), …)`). -/
def dropFirst (p : Kind → Bool) : List Kind → Option (List Kind)
  | [] => none
  | k :: ks => if p k then some ks else (dropFirst p ks).map (k :: ·)

/-- A full timeline loses one entry, never the head: the oldest that is not pinned; if every
later entry is pinned, the oldest that is not `workflow_started`; if every one is, the oldest
(#32, #181). -/
def trim : List Kind → List Kind
  | [] => []
  | h :: t => h :: ((dropFirst (fun k => !pinned k) t).getD
      ((dropFirst (fun k => k != .workflowStarted) t).getD (t.drop 1)))

/-- `_Live.record(payload)` (the strip bookkeeping left out). -/
@[py_mirror "gui.bridge._Live.record"]
def record (st : LiveSt) (k : Kind) (msg : List Char) : LiveSt :=
  let st := match k with
    | .stageOutputDelta => { st with narration := tail streamTail (st.narration ++ msg) }
    | .reasoningDelta => { st with thinking := tail streamTail (st.thinking ++ msg) }
    | .reasoning => { st with thinking := tail streamTail (st.thinking ++ msg ++ ['\n']) }
    | _ => st
  if streamed k then st
  else
    let st := if k == .stageStarted then { st with narration := [] } else st
    let tl := if st.timeline.length ≥ timelineLimit then trim st.timeline else st.timeline
    { st with timeline := tl ++ [k] }

@[py_mirror "gui.bridge._Live.reset_turn"]
def resetTurn (_ : LiveSt) : LiveSt := {}

def recordAll (st : LiveSt) (ks : List Kind) : LiveSt := ks.foldl (fun s k => record s k []) st

/-- The events a dashboard turn with automatic classification records first. -/
def classifiedTurn (steps : Nat) : List Kind :=
  [.other 0, .other 1, .workflowStarted] ++ List.replicate steps (.other 2)

/-- Before #32, `_Live.record` deleted `self.timeline[1]` when the timeline was full. -/
def recordBefore (st : LiveSt) (k : Kind) (msg : List Char) : LiveSt :=
  let st := match k with
    | .stageOutputDelta => { st with narration := tail streamTail (st.narration ++ msg) }
    | .reasoningDelta => { st with thinking := tail streamTail (st.thinking ++ msg) }
    | .reasoning => { st with thinking := tail streamTail (st.thinking ++ msg ++ ['\n']) }
    | _ => st
  if streamed k then st
  else
    let st := if k == .stageStarted then { st with narration := [] } else st
    let tl := if st.timeline.length ≥ timelineLimit then st.timeline.eraseIdx 1 else st.timeline
    { st with timeline := tl ++ [k] }

/-- The #32 witness, before the fix, untagged: `workflow_started` survived only if it was first.
With the tier classified automatically (the dashboard's default), `classification_started` and
`classification_finished` are recorded before it, so the second entry dropped was
`workflow_started` itself. -/
theorem workflow_started_dropped_before :
    let all := fun (ks : List Kind) => ks.foldl (fun s k => recordBefore s k []) ({} : LiveSt)
    Kind.workflowStarted ∈ (all (classifiedTurn 398)).timeline ∧
    Kind.workflowStarted ∉ (all (classifiedTurn 399)).timeline := by decide +kernel

theorem dropFirst_length (p : Kind → Bool) :
    ∀ (l l' : List Kind), dropFirst p l = some l' → l'.length + 1 = l.length
  | [], _, h => by simp [dropFirst] at h
  | k :: ks, l', h => by
    unfold dropFirst at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · cases hd : dropFirst p ks with
      | none => simp [hd] at h
      | some r =>
        simp only [hd, Option.map_some, Option.some.injEq] at h; subst h
        have := dropFirst_length p ks r hd; simp; omega

theorem mem_of_dropFirst (p : Kind → Bool) :
    ∀ (l l' : List Kind) (x : Kind), dropFirst p l = some l' → x ∈ l' → x ∈ l
  | [], _, _, h, _ => by simp [dropFirst] at h
  | k :: ks, l', x, h, hx => by
    unfold dropFirst at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_of_mem _ hx
    · cases hd : dropFirst p ks with
      | none => simp [hd] at h
      | some r =>
        simp only [hd, Option.map_some, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_dropFirst p ks r x hd hx)

/-- Only an entry satisfying `p` is removed: the others are all still there, in order. -/
theorem dropFirst_filter (p : Kind → Bool) :
    ∀ (l l' : List Kind), dropFirst p l = some l' →
      l'.filter (fun x => !p x) = l.filter (fun x => !p x)
  | [], _, h => by simp [dropFirst] at h
  | k :: ks, l', h => by
    unfold dropFirst at h
    split at h
    · rename_i hk; simp only [Option.some.injEq] at h; subst h; simp [hk]
    · rename_i hk
      cases hd : dropFirst p ks with
      | none => simp [hd] at h
      | some r =>
        simp only [hd, Option.map_some, Option.some.injEq] at h; subst h
        simp [hk, dropFirst_filter p ks r hd]

theorem dropFirst_none (p : Kind → Bool) :
    ∀ (l : List Kind), dropFirst p l = none → ∀ x ∈ l, p x = false
  | [], _, x, hx => by simp at hx
  | k :: ks, h, x, hx => by
    unfold dropFirst at h
    split at h
    · simp at h
    · rename_i hk
      cases hd : dropFirst p ks with
      | some r => simp [hd] at h
      | none =>
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; simpa using hk
        · exact dropFirst_none p ks hd x hx

theorem dropFirst_skips (p : Kind → Bool) (pre post : List Kind) (x : Kind)
    (hpre : ∀ y ∈ pre, p y = false) (hx : p x = true) :
    dropFirst p (pre ++ x :: post) = some (pre ++ post) := by
  induction pre with
  | nil => simp [dropFirst, hx]
  | cons y pre ih =>
    have hy := hpre y List.mem_cons_self
    simp only [List.cons_append, dropFirst, hy, Bool.false_eq_true, ↓reduceIte,
      ih (fun z hz => hpre z (List.mem_cons_of_mem _ hz)), Option.map_some]

/-- The entry `trim` keeps after the head, by the three cases. -/
theorem trim_cons (h : Kind) (t : List Kind) :
    trim (h :: t) = h :: ((dropFirst (fun k => !pinned k) t).getD
      ((dropFirst (fun k => k != .workflowStarted) t).getD (t.drop 1))) := rfl

theorem trim_length (l : List Kind) (h2 : 2 ≤ l.length) : (trim l).length = l.length - 1 := by
  match l, h2 with
  | h :: t, h2 =>
    rw [trim_cons]
    cases h1 : dropFirst (fun k => !pinned k) t with
    | some r => have := dropFirst_length _ t r h1; simp; omega
    | none =>
      cases h3 : dropFirst (fun k => k != .workflowStarted) t with
      | some r => have := dropFirst_length _ t r h3; simp; omega
      | none => simp at h2 ⊢; omega

theorem mem_trim (l : List Kind) (h : Kind.workflowStarted ∈ l) (h3 : 3 ≤ l.length) :
    Kind.workflowStarted ∈ trim l := by
  match l, h, h3 with
  | x :: t, h, h3 =>
    rcases List.mem_cons.mp h with hx | ht
    · rw [← hx]; exact List.mem_cons_self
    · rw [trim_cons]; apply List.mem_cons_of_mem
      cases h1 : dropFirst (fun k => !pinned k) t with
      | some r => exact (dropFirst_filter _ t r h1 ▸ (by simp [ht, pinned] : Kind.workflowStarted ∈
            t.filter (fun x => !!pinned x)) |> fun hm => (List.mem_filter.mp hm).1)
      | none =>
        cases h2 : dropFirst (fun k => k != .workflowStarted) t with
        | some r =>
          have hm : Kind.workflowStarted ∈ r.filter (fun x => !(x != Kind.workflowStarted)) := by
            rw [dropFirst_filter _ t r h2]; simp [ht]
          exact (List.mem_filter.mp hm).1
        | none =>
          have hall := dropFirst_none _ t h2
          simp only [Option.getD_none]
          match t, h3 with
          | _ :: y :: _, _ =>
            have hy := hall y (by simp)
            simp only [bne_eq_false_iff_eq] at hy
            simp [hy]

theorem mem_of_mem_trim (l : List Kind) (x : Kind) (h : x ∈ trim l) : x ∈ l := by
  cases l with
  | nil => exact h
  | cons y t =>
    rw [trim_cons] at h
    rcases List.mem_cons.mp h with hx | hx
    · rw [hx]; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      cases h1 : dropFirst (fun k => !pinned k) t with
      | some r => rw [h1] at hx; exact mem_of_dropFirst _ t r x h1 hx
      | none =>
        rw [h1] at hx
        cases h2 : dropFirst (fun k => k != .workflowStarted) t with
        | some r => rw [h2] at hx; exact mem_of_dropFirst _ t r x h2 hx
        | none => rw [h2] at hx; exact List.mem_of_mem_drop hx

theorem record_timeline (st : LiveSt) (k : Kind) (msg : List Char) :
    (record st k msg).timeline = if streamed k then st.timeline else
      (if st.timeline.length ≥ timelineLimit then trim st.timeline else st.timeline) ++ [k] := by
  cases k <;> simp [record, streamed] <;> (try split) <;> simp

/-- What `record` keeps true of a timeline: at most 400 entries, no delta, and
`workflow_started` once recorded. -/
theorem recordAll_invariant (ks : List Kind) : ∀ st : LiveSt,
    st.timeline.length ≤ timelineLimit → (∀ x ∈ st.timeline, streamed x = false) →
    (recordAll st ks).timeline.length ≤ timelineLimit ∧
      (∀ x ∈ (recordAll st ks).timeline, streamed x = false) ∧
      (Kind.workflowStarted ∈ st.timeline ∨ Kind.workflowStarted ∈ ks →
        Kind.workflowStarted ∈ (recordAll st ks).timeline) := by
  induction ks with
  | nil => intro st hl hs; simp only [recordAll, List.foldl_nil, List.not_mem_nil, or_false]; exact ⟨hl, hs, id⟩
  | cons k ks ih =>
    intro st hl hs
    have step : recordAll st (k :: ks) = recordAll (record st k []) ks := rfl
    rw [step]
    have ht := record_timeline st k []
    have hl' : (record st k []).timeline.length ≤ timelineLimit := by
      rw [ht]; split
      · exact hl
      · rw [List.length_append]; split
        · rename_i hfull
          rw [trim_length _ (by unfold timelineLimit at hfull; omega)]
          simp only [List.length_singleton]; unfold timelineLimit at *; omega
        · rename_i hn; simp only [List.length_singleton]; unfold timelineLimit at *; omega
    have hs' : ∀ x ∈ (record st k []).timeline, streamed x = false := by
      rw [ht]; intro x hx; split at hx
      · exact hs x hx
      · rename_i hk
        rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · exact hs x (mem_of_mem_trim _ x hx)
          · exact hs x hx
        · simp at hx; rw [hx]; simpa using hk
    obtain ⟨h1, h2, h3⟩ := ih (record st k []) hl' hs'
    refine ⟨h1, h2, fun hw => h3 ?_⟩
    rcases hw with hw | hw
    · left; rw [ht]; split
      · exact hw
      · apply List.mem_append_left; split
        · exact mem_trim _ hw (by unfold timelineLimit at *; omega)
        · exact hw
    · rcases List.mem_cons.mp hw with hk | hk
      · left; rw [ht, ← hk]; simp [streamed]
      · right; exact hk

/-- From an empty timeline: at most 400 entries, no delta, and `workflow_started` once recorded. -/
theorem timeline_bounded_keeps_workflow_started (ks : List Kind) :
    (recordAll {} ks).timeline.length ≤ timelineLimit ∧
      (∀ x ∈ (recordAll {} ks).timeline, streamed x = false) ∧
      (Kind.workflowStarted ∈ ks → Kind.workflowStarted ∈ (recordAll {} ks).timeline) := by
  obtain ⟨h1, h2, h3⟩ := recordAll_invariant ks {} (by simp [timelineLimit]) (by simp)
  exact ⟨h1, h2, fun h => h3 (Or.inr h)⟩

/-- DR-033, amended for #181: a full timeline drops its oldest entry that is neither the first,
nor `workflow_started`, nor a `stage_started` — the first entry and every pinned entry before that
one stay, in order, and the new event goes on the end. -/
@[dr_claim "DR-033.c10"]
theorem full_timeline_drops_oldest_unpinned (st : LiveSt) (k : Kind) (h x : Kind)
    (pre post : List Kind) (hfull : timelineLimit ≤ st.timeline.length)
    (htl : st.timeline = h :: pre ++ x :: post) (hpre : ∀ y ∈ pre, pinned y = true)
    (hx : pinned x = false) (hk : streamed k = false) :
    (record st k []).timeline = h :: pre ++ post ++ [k] := by
  simp only [record_timeline, hk, Bool.false_eq_true, ↓reduceIte, ge_iff_le, hfull]
  rw [htl, List.cons_append, trim_cons,
    dropFirst_skips (fun k => !pinned k) pre post x (by simpa using hpre) (by simpa using hx)]
  simp

theorem dropFirst_none_of_all (p : Kind → Bool) :
    ∀ (l : List Kind), (∀ x ∈ l, p x = false) → dropFirst p l = none
  | [], _ => rfl
  | k :: ks, h => by
    have hk := h k List.mem_cons_self
    simp only [dropFirst, hk, Bool.false_eq_true, ↓reduceIte,
      dropFirst_none_of_all p ks (fun x hx => h x (List.mem_cons_of_mem _ hx)), Option.map_none]

/-- DR-033, amended for #181: "Only if every later entry is one of those does it drop the oldest
`stage_started`, so the timeline stays bounded." When every entry after the head is pinned, the
one dropped is the oldest `stage_started` (any `workflow_started` before it stays), and from an
empty timeline the timeline never holds more than 400 entries. -/
@[dr_claim "DR-033.c11"]
theorem all_pinned_drops_oldest_stage_started (st : LiveSt) (k h : Kind) (pre post : List Kind)
    (hfull : timelineLimit ≤ st.timeline.length)
    (htl : st.timeline = h :: pre ++ .stageStarted :: post)
    (hpre : ∀ y ∈ pre, y = .workflowStarted) (hpost : ∀ y ∈ post, pinned y = true)
    (hk : streamed k = false) :
    (record st k []).timeline = h :: pre ++ post ++ [k] ∧
      ∀ ks, (recordAll {} ks).timeline.length ≤ timelineLimit := by
  refine ⟨?_, fun ks => (timeline_bounded_keeps_workflow_started ks).1⟩
  have hall : ∀ x ∈ pre ++ Kind.stageStarted :: post, (!pinned x) = false := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hpre x hx]; rfl
    · rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; rfl
      · simp [hpost x hx]
  simp only [record_timeline, hk, Bool.false_eq_true, ↓reduceIte, ge_iff_le, hfull]
  rw [htl, List.cons_append, trim_cons, dropFirst_none_of_all _ _ hall,
    dropFirst_skips (fun k => k != .workflowStarted) pre post .stageStarted
      (by intro y hy; rw [hpre y hy]; rfl) rfl]
  simp

/-- The #32 witness's input, after the fix: `workflow_started` is still there at event 402. -/
theorem workflow_started_kept_after :
    Kind.workflowStarted ∈ (recordAll {} (classifiedTurn 399)).timeline :=
  (timeline_bounded_keeps_workflow_started _).2.2 (by unfold classifiedTurn; exact List.mem_append_left _ (by decide))

theorem tail_length (n : Nat) (xs : List Char) : (tail n xs).length ≤ n := by
  simp [tail]; omega

/-- DR-033: the deltas are kept only as a 6,000-character tail of the stage's output and of the
reasoning, and all of it resets when the next turn starts. -/
@[dr_claim "DR-033.c2"]
theorem stream_tails_bounded (st : LiveSt) (k : Kind) (msg : List Char)
    (hn : st.narration.length ≤ streamTail) (ht : st.thinking.length ≤ streamTail) :
    (record st k msg).narration.length ≤ streamTail ∧
    (record st k msg).thinking.length ≤ streamTail ∧
    (k = .stageOutputDelta → (record st k msg).narration = tail streamTail (st.narration ++ msg)) ∧
    resetTurn st = {} := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> cases k <;>
    simp [record, streamed, tail_length, hn, ht] <;> (try split) <;> simp [tail_length, hn, ht]

/-! ### Timeline, then stream: `_on_event` and `snapshot` -/

/-- The timeline after the first `k` events of a turn: `_on_event` records and publishes each one
under the bridge's lock, so a snapshot taken between events sees a whole prefix. -/
def afterEvents (es : List Kind) (k : Nat) : LiveSt := recordAll {} (es.take k)

/-- What a page draws: the snapshot's timeline (taken with `sequence`), then the event frames the
stream sends after that sequence, minus the deltas (which the card keeps as text). -/
def drawn (es : List Kind) (k : Nat) : List Kind :=
  (afterEvents es k).timeline ++ (es.drop k).filter (fun e => !streamed e)

theorem record_timeline_small (st : LiveSt) (k : Kind)
    (h : streamed k = false → st.timeline.length < timelineLimit) :
    (record st k []).timeline = st.timeline ++ (if streamed k then [] else [k]) := by
  cases k <;> simp [streamed] at h <;> simp [record, streamed] <;> (try split) <;>
    (try simp_all) <;> (try omega)

theorem recordAll_small (ks : List Kind) :
    ∀ st : LiveSt, st.timeline.length + (ks.filter (fun e => !streamed e)).length ≤ timelineLimit →
      (recordAll st ks).timeline = st.timeline ++ ks.filter (fun e => !streamed e) := by
  induction ks with
  | nil => intro st _; simp [recordAll]
  | cons k ks ih =>
    intro st hs
    simp only [recordAll, List.foldl_cons] at *
    rw [List.filter_cons] at hs ⊢
    have hk : (record st k []).timeline = st.timeline ++ (if streamed k then [] else [k]) := by
      apply record_timeline_small
      intro hsk; simp [hsk] at hs; omega
    rw [ih (record st k [])]
    · rw [hk]; cases hsk : streamed k <;> simp [hsk]
    · rw [hk]; cases hsk : streamed k <;> simp [hsk] at hs ⊢ <;> omega

/-- DR-033: the event is recorded and published under one lock, and the snapshot reads the
timeline and the sequence under it, so a snapshot's timeline is exactly the turn's events up to
the sequence it reports. -/
@[dr_claim "DR-033.c4"]
theorem snapshot_consistent (es : List Kind) (k : Nat)
    (h : (es.filter (fun e => !streamed e)).length ≤ timelineLimit) :
    (afterEvents es k).timeline = (es.take k).filter (fun e => !streamed e) := by
  have h' : ((es.take k).filter (fun e => !streamed e)).length ≤ timelineLimit := by
    have := List.Sublist.length_le ((List.take_sublist k es).filter (fun e => !streamed e))
    omega
  simpa [afterEvents] using recordAll_small (es.take k) {} (by simpa using h')

/-- DR-033: replaying the timeline and then streaming draws each event exactly once, wherever
in the turn the page opened. -/
@[dr_claim "DR-033.c5"]
theorem each_event_once (es : List Kind) (k : Nat)
    (h : (es.filter (fun e => !streamed e)).length ≤ timelineLimit) :
    drawn es k = es.filter (fun e => !streamed e) := by
  simp only [drawn, snapshot_consistent es k h, ← List.filter_append, List.take_append_drop]

/-- DR-033: the timeline keeps "every event except the two streaming deltas …, up to 400
entries. When full, the oldest entry after the first is dropped, so `workflow_started` survives."
Every other event is recorded, as the newest entry; until the timeline is full it holds exactly
the turn's events minus the deltas; it never holds more than 400 entries or a delta; and
`workflow_started`, once recorded, is never the entry dropped, wherever it came in the turn —
with automatic classification it is not the first (#32). -/
@[dr_claim "DR-033.c1"]
theorem workflow_started_survives (ks : List Kind) :
    (∀ (st : LiveSt) (k : Kind), streamed k = false → (record st k []).timeline.getLast? = some k) ∧
      ((ks.filter (fun e => !streamed e)).length ≤ timelineLimit →
        (recordAll {} ks).timeline = ks.filter (fun e => !streamed e)) ∧
      (recordAll {} ks).timeline.length ≤ timelineLimit ∧
      (∀ x ∈ (recordAll {} ks).timeline, streamed x = false) ∧
      (Kind.workflowStarted ∈ ks → Kind.workflowStarted ∈ (recordAll {} ks).timeline) := by
  refine ⟨fun st k hk => ?_, fun h => ?_, timeline_bounded_keeps_workflow_started ks⟩
  · rw [record_timeline, hk]; simp
  · simpa using recordAll_small ks {} (by simpa using h)

/-- A turn with the tier chosen: `workflow_started` first, Plan's start and finish, then Execute's
start and `n` more events in Execute (tool calls, usage). -/
def longStage (n : Nat) : List Kind :=
  [.workflowStarted, .stageStarted, .other 5, .stageStarted] ++ List.replicate n (.other 2)

/-- `_Live.record` before #181: a full timeline kept only the head and `workflow_started`. -/
def recordBefore181 (st : LiveSt) (k : Kind) (msg : List Char) : LiveSt :=
  let st := match k with
    | .stageOutputDelta => { st with narration := tail streamTail (st.narration ++ msg) }
    | .reasoningDelta => { st with thinking := tail streamTail (st.thinking ++ msg) }
    | .reasoning => { st with thinking := tail streamTail (st.thinking ++ msg ++ ['\n']) }
    | _ => st
  if streamed k then st
  else
    let st := if k == .stageStarted then { st with narration := [] } else st
    let tl := if st.timeline.length ≥ timelineLimit then trimBefore st.timeline else st.timeline
    { st with timeline := tl ++ [k] }

/-- The #181 witness, before the fix, untagged: the page marks a stage from its `stage_started`
entry, but a full timeline kept only the first entry and `workflow_started`, so once Execute had
recorded 399 more events neither stage's `stage_started` was left. -/
theorem running_stage_dropped_before :
    let all := fun (ks : List Kind) => ks.foldl (fun s k => recordBefore181 s k []) ({} : LiveSt)
    Kind.stageStarted ∈ (all (longStage 398)).timeline ∧
    Kind.stageStarted ∉ (all (longStage 399)).timeline := by decide +kernel

theorem streamed_not_pinned (k : Kind) (h : streamed k = true) : pinned k = false := by
  cases k <;> simp_all [streamed, pinned]

/-- A full timeline with an unpinned entry after the head keeps every pinned entry. -/
theorem trim_keeps_pinned (h : Kind) (t : List Kind) (hx : ∃ x ∈ t, pinned x = false) :
    (trim (h :: t)).filter pinned = (h :: t).filter pinned := by
  rw [trim_cons]
  cases h1 : dropFirst (fun k => !pinned k) t with
  | none =>
    obtain ⟨x, hxt, hxp⟩ := hx
    have := dropFirst_none _ t h1 x hxt
    simp [hxp] at this
  | some r =>
    have := dropFirst_filter _ t r h1
    simp only [Bool.not_not] at this
    simp [List.filter_cons, this]

theorem recordAll_keeps_pinned (ks : List Kind) : ∀ st : LiveSt,
    (st.timeline.filter pinned).length + (ks.filter pinned).length + 1 < timelineLimit →
    (recordAll st ks).timeline.filter pinned = st.timeline.filter pinned ++ ks.filter pinned := by
  induction ks with
  | nil => intro st _; simp [recordAll]
  | cons k ks ih =>
    intro st hc
    have step : recordAll st (k :: ks) = recordAll (record st k []) ks := rfl
    have hk : (record st k []).timeline.filter pinned = st.timeline.filter pinned ++ [k].filter pinned := by
      rw [record_timeline]
      split
      · rename_i hs; simp [streamed_not_pinned k hs]
      · rw [List.filter_append]; congr 1
        split
        · rename_i hfull
          match htl : st.timeline with
          | [] => simp [htl, timelineLimit] at hfull
          | h :: t =>
            apply trim_keeps_pinned
            apply Classical.byContradiction
            intro hno
            have hall : ∀ x ∈ t, pinned x = true := by
              intro x hx; cases hp : pinned x
              · exact absurd ⟨x, hx, hp⟩ hno
              · rfl
            have hft : t.filter pinned = t := List.filter_eq_self.mpr hall
            have hlen : t.length ≤ ((h :: t).filter pinned).length := by
              rw [List.filter_cons]; split <;> simp [hft]
            rw [htl] at hfull hc
            simp only [List.length_cons] at hfull
            unfold timelineLimit at *
            omega
        · rfl
    have hsplit : ((k :: ks).filter pinned).length =
        ([k].filter pinned).length + (ks.filter pinned).length := by
      simp only [List.filter_cons, List.filter_nil]; split <;> simp <;> omega
    rw [step, ih (record st k []) (by rw [hk, List.length_append]; omega)]
    rw [hk]; simp only [List.filter_cons, List.filter_nil]; split <;> simp

/-- DR-033: "A reload, a second tab, or switching to a session mid-run shows the stages". The page
draws the stages from `workflow_started` and marks each from its `stage_started` entry; a full
timeline now keeps both kinds (#181), so as long as a turn has at most 398 of them (a stage pass
each), every one is still in the timeline, in order, however long the turn has run. -/
@[dr_claim "DR-033.c9"]
theorem stages_survive (ks : List Kind) (h : (ks.filter pinned).length + 1 < timelineLimit) :
    (recordAll {} ks).timeline.filter pinned = ks.filter pinned := by
  simpa using recordAll_keeps_pinned ks {} (by simpa using h)

/-- The #181 witness's input, after the fix: both `stage_started` entries are still there. -/
theorem running_stage_kept_after :
    ((recordAll {} (longStage 399)).timeline.filter pinned) =
      [.workflowStarted, .stageStarted, .stageStarted] :=
  (stages_survive _ (by decide +kernel)).trans (by decide +kernel)

end AutoSE.Dashboard.Live
