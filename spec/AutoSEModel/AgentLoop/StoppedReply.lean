/-
A streamed reply stopped for repeating itself (DR-084.2) against DR-014's promise that the text
the user sees is the text of the turn the loop acted on.

Built from mirrors that already exist: `SmallModels.stopsAt` (where the OpenAI-compatible reader
raises `MalformedToolCallError`), `streamRound` (what `BaseAgent._stream_round` hands the Adapter:
the content of every chunk yielded before the raise), and `iterate` (DR-039's retry: the loop
asks again and acts on the next generation). Nothing in the loop withdraws text already yielded.
-/
import AutoSEModel.Trace
import AutoSEModel.AgentLoop.Loop
import AutoSEModel.AgentLoop.Stream
import AutoSEModel.SmallModels.Claims

namespace AutoSE.AgentLoop.StoppedReply
open AutoSE.AgentLoop

/-- One repeated line of a runaway reply. -/
def line : String := "x1 = check(1)\n"

/-- Six 300-character chunks whose latest 1,500 characters compress below 12%. -/
def sizes : List (Nat × Bool) := List.replicate 6 (300, true)

/-- The chunks `stream` yielded before it raised: those before the chunk it stopped after. -/
def shown : List Chunk :=
  (List.replicate 6 ({ content := line } : Chunk)).take ((SmallModels.stopsAt sizes 0 0 0).getD 6)

/-- DR-014: "A streaming round never issues a second request to recover its tool calls, and the
text the user sees is the text of the turn the loop acted on." A reply stopped for repeating
itself has already handed the Adapter four chunks of the runaway when the reader raises after the
fifth. DR-039's retry then asks again, and the loop acts on the second generation, `"Use a
loop."`: the user has seen four lines of a turn the loop discarded, followed by the answer. -/
@[dr_refutes "DR-014.c3" 110]
theorem repetition_stop_leaves_discarded_text :
    let r := iterate { stream := true } [.malformed, .ok { content := "Use a loop.", finish := "stop" }] {}
    SmallModels.stopsAt sizes 0 0 0 = some 4 ∧
      (streamRound shown).1 = List.replicate 4 line ∧
      r.1 = .result ⟨"Use a loop.", .answered⟩ ∧
      r.2.events.any (fun e => match e with | .toolCallMalformed _ _ => true | _ => false) := by
  decide +kernel

end AutoSE.AgentLoop.StoppedReply
