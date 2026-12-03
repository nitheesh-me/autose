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
    let tl := if st.timeline.length ≥ timelineLimit then st.timeline.eraseIdx 1 else st.timeline
    { st with timeline := tl ++ [k] }

@[py_mirror "gui.bridge._Live.reset_turn"]
def resetTurn (_ : LiveSt) : LiveSt := {}

def recordAll (st : LiveSt) (ks : List Kind) : LiveSt := ks.foldl (fun s k => record s k []) st

/-- The events a dashboard turn with automatic classification records first. -/
def classifiedTurn (steps : Nat) : List Kind :=
  [.other 0, .other 1, .workflowStarted] ++ List.replicate steps (.other 2)

/-- DR-033: "When full, the oldest entry after the first is dropped, so `workflow_started`
survives." It survives only if it was first. With the tier classified automatically (the
dashboard's default), `classification_started` and `classification_finished` are recorded before
it, so the second entry dropped is `workflow_started` itself. -/
@[dr_refutes "DR-033.c1" 32]
theorem workflow_started_dropped :
    Kind.workflowStarted ∈ (recordAll {} (classifiedTurn 398)).timeline ∧
    Kind.workflowStarted ∉ (recordAll {} (classifiedTurn 399)).timeline := by decide +kernel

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

end AutoSE.Dashboard.Live
