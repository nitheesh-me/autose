# DR-014: Streaming Rounds Carry Their Own Tool Calls (One Generation per Round)

- **Status:** Accepted
- **Date:** 2026-08-29
- **Decision owners:** AutoSE maintainers
- **Scope:** `src/logic/inference/` `ChatModel` interface and the shared agent loop in `src/logic/common/agent.py`. Amended for the text of a reply DR-039 retries (#110), and for a stream that drops part-way and is sent again (#22, decided in Discussion #145).

## Context

An interactive interface wants the model's final answer rendered token by token, while the agent loop needs each round's *tool calls* in structured form to decide whether there is another round at all. Those two needs pull in opposite directions, because a chat-completions stream delivers tool calls as incremental deltas rather than as a finished object.

The obvious way to sidestep the conflict — and the one the prior implementation used — is to run every round non-streaming, and then, once a round comes back with no tool calls, discard that round's text and re-issue the *same* request with `stream: true` purely to obtain the answer again as deltas. That is simple, but it generates the final answer twice: the whole answer is produced non-streaming, thrown away, and produced again. DR-006 commits AutoSE to running well on self-hosted and local models, where a second full generation of the longest output in the request is among the most expensive things the system could choose to do, and on slow hardware it is plainly visible as a stall before any text appears.

The two also differ in *content*, not just cost: the discarded and re-generated answers come from two separate samplings and need not agree, so what the user reads is not the turn the loop actually observed.

## Decision

`ChatModel` exposes streaming as `stream(...) -> Iterator[StreamChunk]`. Content arrives incrementally in `StreamChunk.content`; the **final** chunk of every stream carries `StreamChunk.result`, a fully assembled `CompletionResult` equivalent to what `complete()` would have returned for the same request — content, tool calls, usage, and finish reason.

Reassembling that result from SSE deltas — in particular stitching tool-call arguments back together across chunks, which are addressed by `index` rather than by `id` — is the responsibility of the provider implementation, at the DR-006 integration boundary. It is not visible above that boundary.

Consequently the shared agent loop has exactly one shape for both modes. A round issues either `complete()` or `stream()`, obtains one `CompletionResult` either way, and proceeds identically. A streaming round never issues a second request to recover its tool calls, and the text the user sees is the text of the turn the loop acted on; the one exception is a stream that drops part-way, which is sent again once, with the text already shown marked as cut off and the re-sent answer shown below the mark.

Content deltas from a round that turns out to contain tool calls are forwarded to the Adapter as they arrive, before that is known. In the staged workflows this loop serves, such rounds normally carry no content at all; when they do, it is the model reasoning aloud on the way to a tool call, which is legitimate interim output for an Adapter to render.

**Amended (2026-12-08, #110):** A reply DR-039 retries, such as one stopped for repeating itself (DR-084), may already have streamed text when it is stopped. That text has reached the Adapter and cannot be taken back, so it stays on screen. The `tool_call_malformed` event follows it before any text of the next round, and the terminal prints a line there saying it was discarded (DR-039). For a streamed reply, then, "the text the user sees" above means the text not marked as discarded. When no later reply is malformed, the text streamed after the last such line comes only from the replies that followed it. A malformed reply past the three retries is not asked again: the call fails, and the failure is reported under its text instead (DR-039).

**Amended (2026-12-12, #60):** An empty round is a silent turn: DR-019 nudges it within the call, and the call ends `empty_answer` (DR-016), not `answered`. The sentence above now says so; before, it said the loop treated it as an answered turn with no content (Discussion #140).

**Amended (2026-12-12, #22):** A stream can drop part-way, after some of its text was shown (a dropped connection, a TLS drop: DR-078, DR-082). The provider then sends the round again, once, as a non-streaming request with the same retries as any other, because removing that would bring back failed runs on flaky networks. The re-sent request is a new answer and can say something else, so the text already shown is not the turn the loop acts on. Before the request is sent, the provider's stream yields a chunk marking the re-send (`StreamChunk.resent`); the agent loop turns it into a `stream_resent` event, and then the re-sent answer's reasoning and text follow, as any streamed reasoning and text do. If reasoning had streamed before the drop, a line on the reasoning channel comes first, saying the reasoning above was cut off, so the two chains of thought do not read as one. The terminal prints a line under the cut-off text saying it was cut off and that the answer below replaces it; the dashboard puts the same line into the live text (the answer of a single-pass run, or the running stage's narration in craft and forge) and its activity feed, and keeps it in the run's stored steps; `--json` writes the event with the same words. A stream that drops before any answer text was shown (reasoning alone does not count) is sent again with no mark, since no answer text on screen needs one. Until more answer text follows, the terminal treats the cut-off text as it treats a discarded reply: the stop panel does not call it the answer. Decided in Discussion #145 (option A).

## Consequences

### Positive

- One generation per round in every mode: the final answer is produced once, not twice. On a local model this removes what would otherwise be the single largest avoidable latency and token cost in a request.
- The streamed text is the turn the loop observed, so the rendered answer cannot diverge from the one the workflow acted on.
- One loop, not two: streaming and non-streaming rounds cannot drift apart in behaviour, because they differ only in how the round's result was obtained.
- Provider streaming quirks stay behind the `ChatModel` boundary, as DR-006 requires.

### Negative

- Every `ChatModel` implementation must reassemble streamed tool calls correctly, which is more work than forwarding content deltas — a per-provider obligation, and a real source of subtle bugs if a provider's delta format is unusual.
- Interim content from a round that turns out to be a tool-call round has already been emitted by the time that is known, so an Adapter that renders it must be able to supersede it.
- A provider that ends a stream without a usable terminal state yields an empty result for that round, and the stream is not re-sent. The loop treats it like any silent turn: DR-019 nudges the model, and the call ends `empty_answer` (DR-016).

### Mitigations

- A provider whose streaming format cannot be reassembled reliably can fall back to `complete()` inside its own `stream()` and emit a single final chunk. The reference `openai-compatible` implementation already does exactly this when a backend rejects `stream: true`, so a non-SSE backend remains fully usable.

## Alternatives considered

### Run rounds non-streaming, then re-request the final answer as a stream

Rejected. This is the prior implementation's approach and the reason this DR exists: it generates the final answer twice, and the text shown to the user comes from a different sampling than the one the loop observed.

### Stream only the content and re-issue a non-streaming call whenever tool calls are suspected

Rejected. "Suspected" is not knowable without parsing the tool-call deltas — which is the work this decision does anyway — so it pays the same implementation cost while keeping the double-generation for exactly the rounds that matter most.

### Do not stream at all; render each round's answer once it is complete

Rejected. Waiting for a complete answer with no visible progress is the worst experience precisely on the slow local hardware DR-006 commits to supporting, and the interface layer has no way to improve on it.

### Buffer content deltas until the round is known not to be a tool-call round

Rejected. It removes the possibility of superseded interim text at the cost of removing streaming's only benefit — text appearing as it is produced — since the round is only known to be final once generation has finished.
