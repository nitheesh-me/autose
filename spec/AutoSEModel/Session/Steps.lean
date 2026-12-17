/-
A run's steps, kept with it (DR-055):

* `TraceRecorder.start` / `finish` / `emit` / `_approval_resolved`, `_Kept`, `_text`,
  `_preview`, `_compact` (`src/logic/common/trace.py`);
* the trace's place in `TurnRecord.to_dict` / `from_dict` and `Session.restore`;
* `GET /api/steps` (`SessionBridge.steps`, `server._turn_of`).

Abstractions. Text is a `List Char` and whitespace is Python's (`Py.Str.isSpaceChar`, what the
`str.strip` family strips). `str(value)` of a container cut at the depth
limit is an oracle. Floats are not distinguished from integers.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude

namespace AutoSE.Session.Steps

/-! ### Cutting text (DR-055.c4) -/

def rstrip (s : List Char) : List Char := (s.reverse.dropWhile Py.Str.isSpaceChar).reverse
def lstrip (s : List Char) : List Char := s.dropWhile Py.Str.isSpaceChar

/-- `_text(value, limit)`. -/
@[py_mirror "logic.common.trace._text"]
def textCut (s : List Char) (limit : Nat) : List Char :=
  if s.length ≤ limit then s else rstrip (s.take limit) ++ ['…']

/-- `_preview`: the start and the end of a result, and whether anything was cut. -/
@[py_mirror "logic.common.trace._preview"]
def preview (s : List Char) : List Char × Bool :=
  if s.length ≤ 600 then (s, false)
  else (rstrip (s.take 400) ++ ['\n', '…', '\n'] ++ lstrip (s.drop (s.length - 200)), true)

theorem length_dropWhile_le' (p : Char → Bool) : ∀ (l : List Char),
    (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | a :: l => by
    simp only [List.dropWhile]
    split
    · have := length_dropWhile_le' p l; simp; omega
    · simp

theorem length_rstrip_le (s : List Char) : (rstrip s).length ≤ s.length := by
  unfold rstrip; simpa using length_dropWhile_le' Py.Str.isSpaceChar s.reverse

theorem length_lstrip_le (s : List Char) : (lstrip s).length ≤ s.length := by
  unfold lstrip; exact length_dropWhile_le' _ _

theorem textCut_le (s : List Char) (limit : Nat) : (textCut s limit).length ≤ limit + 1 := by
  unfold textCut; split
  · omega
  · have := length_rstrip_le (s.take limit); simp at this ⊢; omega

/-- A JSON-ish argument value. -/
inductive J where
  | scalar
  | str (s : List Char)
  | arr (xs : List J)
  | obj (kvs : List (List Char × J))
  deriving Repr, Inhabited

/-- `_compact(value, depth)` with `levels = 3 - depth` levels left to descend; past them a
container becomes `str(value)` (the oracle `repr`), cut like any string. -/
@[py_mirror "logic.common.trace._compact"]
def compact (repr : J → List Char) : Nat → J → J
  | _, .scalar => .scalar
  | _, .str s => .str (textCut s 200)
  | 0, v => .str (textCut (repr v) 200)
  | k + 1, .arr xs => .arr ((xs.take 20).map (compact repr k))
  | k + 1, .obj kvs => .obj ((kvs.take 20).map (fun kv => (textCut kv.1 80, compact repr k kv.2)))

/-- Within the bounds: strings of at most 201 characters, keys of 81, at most 20 items per
container, and no container below `k` levels. -/
def Bounded : Nat → J → Prop
  | _, .scalar => True
  | _, .str s => s.length ≤ 201
  | 0, .arr _ | 0, .obj _ => False
  | k + 1, .arr xs => xs.length ≤ 20 ∧ ∀ x ∈ xs, Bounded k x
  | k + 1, .obj kvs => kvs.length ≤ 20 ∧ ∀ kv ∈ kvs, kv.1.length ≤ 81 ∧ Bounded k kv.2

theorem compact_bounded (repr : J → List Char) : ∀ k v, Bounded k (compact repr k v)
  | _, .scalar => by simp [compact, Bounded]
  | _, .str s => by simp only [compact, Bounded]; exact textCut_le s 200
  | 0, .arr xs => by simp only [compact, Bounded]; exact textCut_le _ 200
  | 0, .obj kvs => by simp only [compact, Bounded]; exact textCut_le _ 200
  | k + 1, .arr xs => by
    simp only [compact, Bounded, List.length_map, List.length_take, List.mem_map]
    refine ⟨Nat.min_le_left _ _, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact compact_bounded repr k x
  | k + 1, .obj kvs => by
    simp only [compact, Bounded, List.length_map, List.length_take, List.mem_map]
    refine ⟨Nat.min_le_left _ _, ?_⟩
    rintro _ ⟨kv, _, rfl⟩
    exact ⟨textCut_le _ 80, compact_bounded repr k kv.2⟩

/-- DR-055.c4: an argument value is cut at 200 characters (plus the ellipsis), nested values
at three levels and twenty items; a preview keeps the first 400 and the last 200 characters
(each trimmed of the whitespace at the cut). -/
@[dr_claim "DR-055.c4"]
theorem arguments_and_previews_bounded (repr : J → List Char) (v : J) (s : List Char)
    (h : s.length > 600) :
    Bounded 3 (compact repr 3 v) ∧
    preview s = (rstrip (s.take 400) ++ ['\n', '…', '\n'] ++ lstrip (s.drop (s.length - 200)),
      true) ∧ (preview s).1.length ≤ 603 := by
  refine ⟨compact_bounded repr 3 v, by simp [preview]; omega, ?_⟩
  have : ¬ s.length ≤ 600 := by omega
  simp only [preview, this, ↓reduceIte, List.length_append]
  have h1 := length_rstrip_le (s.take 400)
  have h2 := length_lstrip_le (s.drop (s.length - 200))
  simp at h1 h2 ⊢; omega

/-! ### Head and tail (DR-055.c5) -/

structure Kept (α : Type) where
  headCap : Nat
  tailCap : Nat
  head : List α := []
  tail : List α := []
  dropped : Nat := 0

/-- `_Kept(cap)`. -/
def Kept.new {α : Type} (cap : Nat) : Kept α := ⟨cap / 2, cap - cap / 2, [], [], 0⟩

/-- `_Kept.append`: fill the head, then a `deque(maxlen=tailCap)` counting what falls out. -/
@[py_mirror "logic.common.trace._Kept.append"]
def Kept.append {α : Type} (k : Kept α) (x : α) : Kept α :=
  if k.head.length < k.headCap then { k with head := k.head ++ [x] }
  else
    let full := k.tail.length = k.tailCap
    { k with
      dropped := if full then k.dropped + 1 else k.dropped
      tail := if k.tailCap = 0 then k.tail else if full then k.tail.tail ++ [x] else k.tail ++ [x] }

/-- `_Kept.items`. -/
@[py_mirror "logic.common.trace._Kept.items"]
def Kept.items {α : Type} (k : Kept α) : List α := k.head ++ k.tail

/-- What a `_Kept` holds after the items `ys`. -/
def KeptInv {α : Type} (ys : List α) (k : Kept α) : Prop :=
  (ys.length ≤ k.headCap ∧ k.head = ys ∧ k.tail = [] ∧ k.dropped = 0) ∨
  (ys.length > k.headCap ∧ k.head = ys.take k.headCap ∧ (∃ u, u ++ k.tail = ys) ∧
    k.tail.length = min k.tailCap (ys.length - k.headCap) ∧
    k.dropped = ys.length - k.headCap - k.tail.length)

theorem keptInv_step {α : Type} (ys : List α) (k : Kept α) (x : α) (h : KeptInv ys k) :
    KeptInv (ys ++ [x]) (k.append x) := by
  unfold Kept.append
  rcases h with ⟨hl, hh, ht, hd⟩ | ⟨hl, hh, ⟨u, hu⟩, htl, hd⟩
  · by_cases hc : k.head.length < k.headCap
    · simp only [hc, ↓reduceIte]
      left; simp [hh, ht, hd]; rw [hh] at hc; omega
    · rw [hh] at hc
      have hlen : ys.length = k.headCap := by omega
      simp only [hh, hlen, Nat.lt_irrefl, ↓reduceIte, ht, List.length_nil]
      right
      refine ⟨by simp; omega, by simp [← hlen], ?_, ?_, ?_⟩
      · by_cases h0 : k.tailCap = 0
        · simp [h0]
        · by_cases hf : 0 = k.tailCap
          · omega
          · simp [h0, hf]
      · by_cases h0 : k.tailCap = 0
        · simp [h0]
        · by_cases hf : 0 = k.tailCap
          · omega
          · simp [h0, hf]; omega
      · by_cases h0 : k.tailCap = 0
        · simp [h0, hd]; omega
        · by_cases hf : 0 = k.tailCap
          · omega
          · simp [h0, hf, hd]; omega
  · have hc : ¬ k.head.length < k.headCap := by
      rw [hh]; simp; omega
    simp only [hc, ↓reduceIte]
    right
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · simp [hh, List.take_append_of_le_length (by omega : k.headCap ≤ ys.length)]
    · by_cases h0 : k.tailCap = 0
      · simp only [h0, ↓reduceIte]
        have : k.tail = [] := by simp [h0] at htl; exact htl
        exact ⟨ys ++ [x], by simp [this]⟩
      · simp only [h0, ↓reduceIte]
        split
        · cases htail : k.tail with
          | nil => exact ⟨ys, by simp⟩
          | cons a rest => exact ⟨u ++ [a], by rw [htail] at hu; simp [← hu]⟩
        · exact ⟨u, by simp [← hu]⟩
    · by_cases h0 : k.tailCap = 0
      · simp only [h0, ↓reduceIte]; simp [h0] at htl ⊢; simp [htl]
      · simp only [h0, ↓reduceIte]
        split
        · rename_i hf; simp; omega
        · rename_i hf; simp; omega
    · by_cases h0 : k.tailCap = 0
      · simp only [h0, ↓reduceIte]
        have : k.tail.length = 0 := by simp [h0] at htl; simp [htl]
        split <;> simp_all <;> omega
      · simp only [h0, ↓reduceIte]
        split
        · rename_i hf; simp; omega
        · rename_i hf; simp; omega

theorem keptInv_fold {α : Type} : ∀ (xs ys : List α) (k : Kept α), KeptInv ys k →
    KeptInv (ys ++ xs) (xs.foldl Kept.append k)
  | [], ys, k, h => by simpa using h
  | x :: xs, ys, k, h => by
    have := keptInv_fold xs (ys ++ [x]) (k.append x) (keptInv_step ys k x h)
    simpa using this

/-- DR-055.c5: at most `cap` items are kept (200 steps, 400 rounds): the first half as they
came, then a run of the most recent, and the count of the ones dropped between. -/
@[dr_claim "DR-055.c5"]
theorem head_and_tail_kept {α : Type} (cap : Nat) (xs : List α) :
    let k := xs.foldl Kept.append (Kept.new cap)
    k.items.length ≤ cap ∧ k.head = xs.take (cap / 2) ∧
    (∃ u, u ++ k.tail = xs ∧ k.head.length ≤ u.length) ∧
    k.items.length + k.dropped = xs.length := by
  have h := keptInv_fold xs [] (Kept.new cap) (Or.inl ⟨by simp, rfl, rfl, rfl⟩)
  simp only [List.nil_append] at h
  simp only [Kept.items, List.length_append]
  have hc : (xs.foldl Kept.append (Kept.new (α := α) cap)).headCap = cap / 2 ∧
      (xs.foldl Kept.append (Kept.new (α := α) cap)).tailCap = cap - cap / 2 := by
    have : ∀ (ys : List α) (k : Kept α), (ys.foldl Kept.append k).headCap = k.headCap ∧
        (ys.foldl Kept.append k).tailCap = k.tailCap := by
      intro ys
      induction ys with
      | nil => intro k; exact ⟨rfl, rfl⟩
      | cons y ys ih =>
        intro k
        simp only [List.foldl_cons]
        rw [(ih _).1, (ih _).2]
        unfold Kept.append; split <;> exact ⟨rfl, rfl⟩
    exact this xs _
  rcases h with ⟨hl, hh, ht, hd⟩ | ⟨hl, hh, ⟨u, hu⟩, htl, hd⟩
  · rw [hc.1] at hl
    refine ⟨by simp [hh, ht]; omega, by rw [hh, List.take_of_length_le hl], ⟨xs, by simp [ht], by simp [hh]⟩,
      by simp [hh, ht, hd]⟩
  · rw [hc.1] at hl hh hd htl; rw [hc.2] at htl
    have hul : u.length + (xs.foldl Kept.append (Kept.new cap)).tail.length = xs.length := by
      have := congrArg List.length hu; simpa using this
    refine ⟨by rw [hh, htl]; simp; omega, hh, ⟨u, hu, by rw [hh]; simp; omega⟩,
      by rw [hh, hd]; simp; omega⟩

/-! ### The recorder's lifetime and what it keeps (DR-055.c1, c2, c3) -/

/-- A stored step, reduced to what DR-055.c2 is about. -/
structure Step where
  kind : String
  tool : String
  status : String
  reason : String
  deriving DecidableEq, Repr

structure Recorder where
  active : Bool := false
  steps : List Step := []
  deriving DecidableEq, Repr

/-- `TraceRecorder.start`: a fresh trace, armed. -/
@[py_mirror "logic.common.trace.TraceRecorder.start"]
def Recorder.start (_ : Recorder) : Recorder := { active := true }

/-- `TraceRecorder.finish`: the trace (`some steps`) if one was started, and disarm. -/
@[py_mirror "logic.common.trace.TraceRecorder.finish"]
def Recorder.finish (r : Recorder) : Option (List Step) × Recorder :=
  if r.active then (some r.steps, { r with active := false }) else (none, r)

/-- `_approval_resolved` (via `emit`, which drops everything outside a turn): a refusal is a
`refused` tool step carrying the reason (cut at 400), then a note either way. -/
@[py_mirror "logic.common.trace.TraceRecorder._approval_resolved"]
def Recorder.approvalResolved (r : Recorder) (tool : String) (approved : Bool)
    (reason : String) : Recorder :=
  if !r.active then r
  else
    let refused : List Step :=
      if approved then [] else [⟨"tool", tool, "refused", String.ofList (textCut reason.toList 400)⟩]
    { r with steps := r.steps ++ refused ++ [⟨"note", tool, "", ""⟩] }

/-- How the workflow left `_run`'s `try`. -/
inductive Exit where
  | returned
  | raised
  /-- A stop: the workflow returns a `cancelled` outcome. -/
  | stopped
  deriving DecidableEq, Repr

/-- `Session.stream` arms the recorder; `_run`'s `finally` takes the trace on every exit. -/
@[py_mirror "logic.session.Session._run"]
def runTraced (r : Recorder) (during : Recorder → Recorder) (_ : Exit) :
    Option (List Step) × Recorder :=
  (during r.start).finish

/-- DR-055.c1: armed when the turn starts, and a trace is given up however the workflow
leaves (returned, raised or stopped), provided what ran in between kept it armed (nothing in
a turn disarms it but `finish`). -/
@[dr_claim "DR-055.c1"]
theorem trace_given_up_on_every_exit (r : Recorder) (during : Recorder → Recorder)
    (h : ∀ x, x.active = true → (during x).active = true) (e : Exit) :
    ((runTraced r during e).1).isSome ∧ (runTraced r during e).2.active = false := by
  have : (during r.start).active = true := h _ rfl
  simp [runTraced, Recorder.finish, this]

/-- DR-055.c2: a refused call is kept as a step, with the refusal's reason. -/
@[dr_claim "DR-055.c2"]
theorem refused_call_kept (r : Recorder) (tool reason : String) (h : r.active = true)
    (hr : reason.length ≤ 400) :
    ⟨"tool", tool, "refused", reason⟩ ∈ (r.approvalResolved tool false reason).steps := by
  have : textCut reason.toList 400 = reason.toList := by
    simp [textCut, hr, String.length_toList]
  simp [Recorder.approvalResolved, h, this]

/-- The event types the recorder acts on: its handlers, and the notes of `_NOTE_FIELDS`.
`process_started` marks the `run_command` step that sent a command to the background (#172). -/
@[py_mirror "logic.common.trace.TraceRecorder.emit" "logic.common.trace._NOTE_FIELDS"]
def handledEvents : List String :=
  ["workflow_started", "stage_started", "stage_finished", "tool_called", "tool_completed",
   "approval_requested", "approval_resolved", "round_usage", "validation_verdict", "loopback",
   "agent_cancelled", "process_started",
   "classification_finished", "stage_retry", "agent_nudged", "tool_call_repeated",
   "tool_call_malformed", "agent_stalled", "agent_context_thrashing",
   "agent_round_cap_reached", "stop_requested", "stream_resent", "context_truncated_by_runtime"]

/-- What a note keeps from each event's data (`_NOTE_FIELDS`, plus the `title`, `unmet` or
`agent` its handler adds), and what a ledger entry keeps from `stage_finished`. -/
def keptFields : List (String × List String) :=
  [("stage_finished", ["title", "requirements.id", "requirements.status"]),
   ("validation_verdict", ["passed", "overridden", "target", "unmet"]),
   ("loopback", ["target", "iteration", "unmet"]),
   ("stage_retry", ["attempt"])]

/-- The events that carry text DR-055 leaves out: streamed stage output and reasoning. -/
def streamedOrReasoning : List String :=
  ["stage_output_delta", "agent_reasoning", "agent_reasoning_delta"]

/-- DR-055.c3: streamed output and reasoning are never recorded, and from the events that
carry a stage's artifact (`content`) or the validator's feedback (`feedback`) only the fields
above are kept. -/
@[dr_claim "DR-055.c3"]
theorem artifacts_feedback_reasoning_left_out :
    (∀ e ∈ streamedOrReasoning, e ∉ handledEvents) ∧
    (∀ row ∈ keptFields, "content" ∉ row.2 ∧ "feedback" ∉ row.2 ∧ "artifact" ∉ row.2) := by
  decide +kernel

/-! ### Stored with the turn (DR-055.c7) and served on demand (DR-055.c8) -/

/-- `TurnRecord.to_dict`: the keys written; `trace` only when there is one. -/
@[py_mirror "logic.persistence.TurnRecord.to_dict"]
def turnKeys (hasTrace : Bool) : List String :=
  ["prompt", "answer", "tier", "stop_reason", "prompt_tokens", "completion_tokens",
   "files_changed", "changes", "undone", "requirements", "route"] ++
  (if hasTrace then ["trace"] else [])

/-- A stored `trace` field, as `TurnRecord.from_dict` reads it. -/
inductive Stored where
  | missing | notAMapping | mapping
  deriving DecidableEq, Repr

/-- Whether `TurnRecord.from_dict` reads a `RunTrace` (otherwise `None`). -/
@[py_mirror "logic.persistence.TurnRecord.from_dict"]
def traceRead : Stored → Bool
  | .mapping => true
  | _ => false

/-- `Session.restore`: what goes onto each turn, and what `SessionMemory.restore` gets. -/
@[py_mirror "logic.session.Session.restore"]
def restoreInputs : List String × List String :=
  (["prompt", "answer", "tier", "stop_reason", "usage", "files_changed", "changes",
    "requirements", "route", "undone", "trace"], ["summary", "verbatim"])

/-- DR-055.c7: an old session (no `trace`) loads with none, a turn without one writes no
`trace` key, `restore` carries it to the turn, and nothing of it reaches `SessionMemory`. -/
@[dr_claim "DR-055.c7"]
theorem trace_optional_and_kept_out_of_memory :
    traceRead .missing = false ∧ "trace" ∉ turnKeys false ∧ "trace" ∈ turnKeys true ∧
    "trace" ∈ restoreInputs.1 ∧ "trace" ∉ restoreInputs.2 := by decide +kernel

/-- The `turn` query parameter. -/
inductive TurnQuery where
  | absent
  | number (n : Int)
  | notANumber
  deriving DecidableEq, Repr

/-- `GET /api/steps`: the status, and which turn is served. -/
@[py_mirror "gui.bridge.SessionBridge.steps" "gui.server._turn_of"]
def apiSteps (turns : Nat) (q : TurnQuery) : Nat × Option Nat :=
  match q with
  | .notANumber => (400, none)
  | .absent => if turns = 0 then (404, none) else (200, some (turns - 1))
  | .number n =>
    if turns = 0 then (404, none)
    else if 0 ≤ n ∧ n < turns then (200, some n.toNat) else (404, none)

/-- DR-055.c8: one turn's steps, the latest without `turn`; 404 for a turn that does not exist,
400 for one that is not a number. -/
@[dr_claim "DR-055.c8"]
theorem steps_endpoint (turns : Nat) (n : Int) :
    (turns > 0 → apiSteps turns .absent = (200, some (turns - 1))) ∧
    (0 ≤ n → n < turns → apiSteps turns (.number n) = (200, some n.toNat)) ∧
    ((n < 0 ∨ n ≥ turns) → (apiSteps turns (.number n)).1 = 404) ∧
    apiSteps turns .notANumber = (400, none) := by
  refine ⟨fun h => by simp [apiSteps]; omega, fun h1 h2 => ?_, fun h => ?_, rfl⟩
  · have ht : turns ≠ 0 := by omega
    have hc : 0 ≤ n ∧ n < turns := ⟨h1, h2⟩
    simp only [apiSteps, ht, ↓reduceIte, hc, and_self]
  · simp only [apiSteps]; split
    · rfl
    · split
      · omega
      · rfl


end AutoSE.Session.Steps
