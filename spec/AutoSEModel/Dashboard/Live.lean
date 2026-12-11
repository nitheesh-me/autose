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

/-- A full timeline loses one entry: never the head, and never `workflow_started` (#32). -/
def trim : List Kind → List Kind
  | [] => []
  | h :: t => h :: dropOther t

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

theorem dropOther_length : ∀ l : List Kind, (dropOther l).length = l.length - 1
  | [] => rfl
  | k :: ks => by
    unfold dropOther
    split
    · rw [List.length_cons, dropOther_length ks, List.length_cons]
      rename_i h
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨_, x, hx, _⟩ := h
      have := List.length_pos_of_mem hx
      omega
    · simp

theorem mem_dropOther (l : List Kind) (h : Kind.workflowStarted ∈ l) (h2 : 2 ≤ l.length) :
    Kind.workflowStarted ∈ dropOther l := by
  match l, h, h2 with
  | k :: ks, h, h2 =>
    unfold dropOther
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; exact List.mem_cons_self
    · rename_i hc
      rcases List.mem_cons.mp h with hk | hks
      · subst hk
        simp only [beq_self_eq_true, Bool.true_and, List.any_eq_true, bne_iff_ne, ne_eq,
          not_exists, not_and, Decidable.not_not] at hc
        match ks, h2 with
        | x :: _, _ => rw [← hc x List.mem_cons_self]; exact List.mem_cons_self
      · exact hks

theorem trim_length (l : List Kind) (h2 : 2 ≤ l.length) : (trim l).length = l.length - 1 := by
  match l, h2 with
  | h :: t, h2 => simp only [trim, List.length_cons, dropOther_length]; simp at h2; omega

theorem mem_trim (l : List Kind) (h : Kind.workflowStarted ∈ l) (h3 : 3 ≤ l.length) :
    Kind.workflowStarted ∈ trim l := by
  match l, h, h3 with
  | x :: t, h, h3 =>
    rcases List.mem_cons.mp h with hx | ht
    · rw [← hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_dropOther t ht (by simp at h3; omega))

theorem mem_of_mem_dropOther : ∀ (l : List Kind) (x : Kind), x ∈ dropOther l → x ∈ l
  | [], _, h => h
  | k :: ks, x, h => by
    unfold dropOther at h
    split at h
    · rcases List.mem_cons.mp h with hx | hx
      · rw [hx]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_dropOther ks x hx)
    · exact List.mem_cons_of_mem _ h

theorem mem_of_mem_trim (l : List Kind) (x : Kind) (h : x ∈ trim l) : x ∈ l := by
  cases l with
  | nil => exact h
  | cons y t =>
    rcases List.mem_cons.mp h with hx | hx
    · rw [hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_dropOther t x hx)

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

theorem dropOther_skips (pre post : List Kind) (x : Kind) (hpre : ∀ y ∈ pre, y = .workflowStarted)
    (hx : x ≠ .workflowStarted) : dropOther (pre ++ x :: post) = pre ++ post := by
  induction pre with
  | nil =>
    simp only [List.nil_append, dropOther]
    have : (x == Kind.workflowStarted) = false := by simpa using hx
    simp [this]
  | cons y pre ih =>
    have hy := hpre y List.mem_cons_self
    subst hy
    have hany : (pre ++ x :: post).any (· != Kind.workflowStarted) = true := by
      simp only [List.any_eq_true, bne_iff_ne, ne_eq]
      exact ⟨x, by simp, hx⟩
    simp only [List.cons_append, dropOther, beq_self_eq_true, hany, Bool.and_self, ite_true]
    rw [ih (fun z hz => hpre z (List.mem_cons_of_mem _ hz))]

/-- DR-033, amended for #32: a full timeline drops its oldest entry that is neither the first
nor `workflow_started` — the first entry and any `workflow_started` before that entry stay, in
order, and the new event goes on the end. -/
@[dr_claim "DR-033.c8"]
theorem full_timeline_drops_oldest_other (st : LiveSt) (k : Kind) (h x : Kind)
    (pre post : List Kind) (hfull : timelineLimit ≤ st.timeline.length)
    (htl : st.timeline = h :: pre ++ x :: post) (hpre : ∀ y ∈ pre, y = .workflowStarted)
    (hx : x ≠ .workflowStarted) (hk : streamed k = false) :
    (record st k []).timeline = h :: pre ++ post ++ [k] := by
  simp only [record_timeline, hk, Bool.false_eq_true, ↓reduceIte, ge_iff_le, hfull]
  rw [htl]
  simp only [List.cons_append, trim, dropOther_skips pre post x hpre hx]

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

/-- DR-033: "A reload, a second tab, or switching to a session mid-run shows the stages". The page
marks a stage from its `stage_started` entry, but a full timeline keeps only the first entry and
`workflow_started`: once Execute has recorded 399 more events, neither stage's `stage_started` is
left, and a page that opens then draws every station as "next". -/
@[dr_refutes "DR-033.c9" 181]
theorem running_stage_dropped :
    Kind.stageStarted ∈ (recordAll {} (longStage 398)).timeline ∧
    Kind.stageStarted ∉ (recordAll {} (longStage 399)).timeline := by decide +kernel

end AutoSE.Dashboard.Live
