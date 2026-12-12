r"""The runaway check (DR-084) costs the same per chunk however long the reply.

`_RepetitionCheck.repeating` runs after every streamed chunk. It used to build the list of every
part written so far and sum their lengths each time, and to join the whole reply for each check
that was due, so a reply of `n` chunks cost time quadratic in `n` (GHSA-8jv9-hgv7-c8wm). It now
keeps a running count, the last characters of each part, and, in order, only the parts that
can still reach the window, so a check never walks every tool call the reply opened.

The differential tests drive the readers and a copy of the old code with the same chunks and
check that they stop at the same chunk with the same sample, and assemble the same result. The
timing tests have budgets far above the new code's time and far below the old code's.

The classifier's two patterns over the model's reply, `\{.*\}` and the fenced-JSON one, were
quadratic too; they are now found with `str.find`, checked against the patterns themselves.
"""

from __future__ import annotations

import hashlib
import time
import zlib

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from logic.classifier import _fenced, _json_candidates
from logic.inference import openai_compatible as oc
from logic.inference.ollama_chat import _NativeAccumulator
from logic.inference.types import ToolCall

# -- The old check, as it was before the fix ------------------------------------------------------


def _old_repeating(parts: list[str], checked_at: int) -> tuple[str, int]:
    """`_RepetitionCheck.repeating` before the fix: the sample, and the new `_checked_at`."""
    written = sum(len(part) for part in parts)
    if written < oc._REPEAT_WINDOW or written - checked_at < oc._REPEAT_CHECK_EVERY:
        return "", checked_at
    recent = "".join(parts)[-oc._REPEAT_WINDOW :].encode("utf-8", "replace")
    if len(zlib.compress(recent, 6)) >= oc._REPEAT_RATIO * len(recent):
        return "", written
    return " ".join(recent[-120:].decode("utf-8", "replace").split()), written


class _OldSse:
    """What `_StreamAccumulator` wrote, as the old check read it."""

    def __init__(self) -> None:
        self.content: list[str] = []
        self.calls: dict[int, str] = {}
        self.checked_at = 0

    def absorb(self, payload: dict) -> str:
        delta = payload["choices"][0]["delta"]
        for entry in delta.get("tool_calls") or []:
            index = entry.get("index")
            slot = int(index) if isinstance(index, int) else len(self.calls)
            self.calls.setdefault(slot, "")
            arguments = (entry.get("function") or {}).get("arguments")
            if isinstance(arguments, str):
                self.calls[slot] += arguments
        if delta.get("content"):
            self.content.append(delta["content"])
        sample, self.checked_at = _old_repeating(self.parts(), self.checked_at)
        return sample

    def parts(self) -> list[str]:
        return self.content + list(self.calls.values())


class _OldNative:
    """What `_NativeAccumulator` wrote, as the old check read it."""

    def __init__(self) -> None:
        self.content: list[str] = []
        self.calls: list[str] = []
        self.checked_at = 0

    def absorb(self, payload: dict) -> str:
        message = payload["message"]
        if message.get("content"):
            self.content.append(message["content"])
        for call in message.get("tool_calls") or []:
            self.calls.append(
                ToolCall.from_payload(call, fallback_index=len(self.calls)).raw_arguments
            )
        sample, self.checked_at = _old_repeating(self.parts(), self.checked_at)
        return sample

    def parts(self) -> list[str]:
        return self.content + self.calls


# -- Chunks ----------------------------------------------------------------------------------------

#: Text that does not repeat: hex digests, and any text.
_varied = st.one_of(
    st.integers(0, 10_000).map(lambda i: hashlib.sha256(str(i).encode()).hexdigest()),
    st.text(min_size=1, max_size=40),
)


@st.composite
def _texts(draw):
    """A strategy for one reply's pieces: mostly one short unit repeated (so the check fires part
    of the way through), sometimes text that does not repeat (so it stops firing, or never does).
    """
    unit = draw(st.text(alphabet="ab \n{}=", min_size=1, max_size=8))
    share = draw(st.sampled_from([0, 1, 3, 9]))  # out of ten pieces, how many are varied
    repeated = st.integers(1, 120).map(lambda k: unit * k)
    return st.integers(0, 9).flatmap(lambda i: _varied if i < share else repeated)


#: Many chunks, so the reply passes the 1,500-character window and several checks.
_SIZE = settings(max_examples=60, deadline=None)


@st.composite
def _sse_chunks(draw) -> list[dict]:
    _text = draw(_texts())
    # The text sometimes starts only after the calls (so it is never read again), and a call
    # is sometimes opened empty and written after later calls have a window between them.
    text_from = draw(st.sampled_from([0, 0, 40, 150]))
    calls_often = draw(st.booleans())
    chunks = []
    for number in range(draw(st.integers(1, 300))):
        delta: dict = {}
        if number >= text_from and draw(st.integers(0, 3)):
            delta["content"] = draw(_text)
        if draw(st.integers(0, 1 if calls_often else 3)) == 0:
            entry: dict = {"function": {}}
            index = draw(st.one_of(st.integers(0, 5), st.just(None), st.just("1"), st.just(None)))
            if index is not None or draw(st.booleans()):
                entry["index"] = index
            if draw(st.booleans()):
                entry["id"] = f"call_{draw(st.integers(0, 9))}"
            if draw(st.booleans()):
                entry["function"]["name"] = draw(
                    st.sampled_from(["read_file", "write_file"])
                )
            entry["function"]["arguments"] = draw(st.one_of(_text, st.just("")))
            delta["tool_calls"] = [entry]
        chunks.append({"choices": [{"delta": delta}]})
    return chunks


@st.composite
def _native_chunks(draw) -> list[dict]:
    _text = draw(_texts())
    text_from = draw(st.sampled_from([0, 0, 40, 150]))
    calls_often = draw(st.booleans())
    chunks = []
    for number in range(draw(st.integers(1, 300))):
        message: dict = {}
        if number >= text_from and draw(st.booleans()):
            message["content"] = draw(_text)
        if draw(st.integers(0, 1 if calls_often else 4)) == 0:
            message["tool_calls"] = [
                {
                    "function": {
                        "name": "write_file",
                        "arguments": {"content": draw(_text)},
                    }
                }
            ]
        chunks.append({"message": message})
    return chunks


def _check_recent(new) -> None:
    """The parts the check keeps: in reply order, their count right, and no more than needed
    (dropping the first would still leave less than a window), so a check never walks more."""
    recent = new._recent
    assert [tail.order for tail in recent] == sorted({tail.order for tail in recent})
    assert all(tail.state == oc._Tail.RECENT and tail.length for tail in recent)
    assert new._recent_held == sum(tail.held() for tail in recent)
    if len(recent) > 1:
        assert new._recent_held - recent[0].held() < oc._REPEAT_WINDOW


def _drive(new, old, chunks: list[dict]) -> int | None:
    """Feed both; they must agree after every chunk. The chunk the reply stops at, if any.

    Besides the verdict, the count and the window the check would read are compared directly:
    a window a little short of 1,500 characters usually gives the same verdict. The readers stop
    at the first verdict; here both go on, so that later checks are compared too.
    """
    stopped = None
    for number, chunk in enumerate(chunks):
        new.absorb(chunk)
        expected = old.absorb(chunk)
        parts = old.parts()
        assert new._written == sum(len(part) for part in parts)
        assert (
            oc._last_chars(new._recent, oc._REPEAT_WINDOW)
            == "".join(parts)[-oc._REPEAT_WINDOW :]
        )
        _check_recent(new)
        assert new.repeating() == expected
        if expected and stopped is None:
            stopped = number
    return stopped


@_SIZE
@given(_sse_chunks())
def test_the_sse_check_stops_where_the_old_one_did(chunks):
    new = oc._StreamAccumulator()
    _drive(new, _OldSse(), chunks)


@_SIZE
@given(_native_chunks())
def test_the_native_check_stops_where_the_old_one_did(chunks):
    new = _NativeAccumulator()
    _drive(new, _OldNative(), chunks)


@_SIZE
@given(_sse_chunks())
def test_the_assembled_reply_is_unchanged(chunks):
    """Content and each call's arguments, joined once at the end, are what was sent. Every
    call is kept, one with no name too (#23)."""
    accumulator = oc._StreamAccumulator()
    old = _OldSse()
    for chunk in chunks:
        accumulator.absorb(chunk)
        old.absorb(chunk)
    result = accumulator.finish()
    assert result.content == "".join(old.content)
    assert [call.raw_arguments for call in result.tool_calls] == [
        old.calls[index] for index in sorted(old.calls)
    ]


def test_the_window_is_the_same_on_a_long_reply_with_calls():
    """Every part longer than twice the window, so every tail has been cut more than once."""
    text = _varied_text(20_000)
    chunks = []
    for start in range(0, len(text), 7):
        piece = text[start : start + 7]
        if start % 3 == 0:
            delta = {"content": piece}
        else:
            delta = {
                "tool_calls": [
                    {"index": start % 2, "function": {"name": "w", "arguments": piece}}
                ]
            }
        chunks.append({"choices": [{"delta": delta}]})
    assert _drive(oc._StreamAccumulator(), _OldSse(), chunks) is None


@pytest.mark.parametrize("later", [1_440, 1_499, 1_500, 1_501, 3_100])
@pytest.mark.parametrize("late", ["text", "call"])
def test_a_part_first_written_after_later_parts_counts_only_when_it_can(later, late):
    """The text, or a call opened empty, first written once the parts after it hold `later`
    characters: it reaches the window only while they hold less than 1,500."""
    text = _varied_text(later + 400)
    chunks = [_slot(0, ""), _slot(1, "")]
    chunks += [_slot(1, text[i : i + 60]) for i in range(0, later, 60)]
    chunks[-1] = _slot(1, text[(len(chunks) - 3) * 60 : later])
    late_chunks = [text[later + i : later + i + 40] for i in range(0, 400, 40)]
    if late == "text":
        chunks += [{"choices": [{"delta": {"content": piece}}]} for piece in late_chunks]
    else:
        chunks += [_slot(0, piece) for piece in late_chunks]
    assert _drive(oc._StreamAccumulator(), _OldSse(), chunks) is None


def test_a_runaway_is_still_stopped():
    """A line written over and over is stopped by the new check, at the same chunk as the old."""
    chunks = [
        {"choices": [{"delta": {"content": f"print({i % 10})\n"}}]} for i in range(400)
    ]
    assert _drive(oc._StreamAccumulator(), _OldSse(), chunks) is not None


# -- Time ------------------------------------------------------------------------------------------


def _varied_text(n: int) -> str:
    """`n` characters that do not repeat, so the check never fires."""
    return "".join(
        hashlib.sha256(str(i).encode()).hexdigest() + " " for i in range(n // 65 + 1)
    )[:n]


def _timed(accumulator, payloads) -> float:
    start = time.perf_counter()
    for payload in payloads:
        accumulator.absorb(payload)
        oc._stop_if_repeating(accumulator)
    return time.perf_counter() - start


def test_sixty_four_thousand_one_character_chunks_take_well_under_a_few_seconds():
    """Before the fix: 69 s. After: about 0.2 s."""
    reply = _varied_text(64_000)
    accumulator = oc._StreamAccumulator()
    assert (
        _timed(accumulator, ({"choices": [{"delta": {"content": ch}}]} for ch in reply))
        < 5
    )
    assert accumulator.finish().content == reply


def test_one_character_argument_chunks_are_linear_too():
    """Before the fix: 6.1 s for 512,000, about 24 s for a million (each `+=` copied the
    arguments). After: about 2.7 s for a million; the budget leaves room for a slow CI runner."""
    reply = _varied_text(1_000_000)
    accumulator = oc._StreamAccumulator()
    first = {"index": 0, "id": "c", "function": {"name": "write_file", "arguments": ""}}
    payloads = [{"choices": [{"delta": {"tool_calls": [first]}}]}]
    rest = (
        {
            "choices": [
                {"delta": {"tool_calls": [{"index": 0, "function": {"arguments": ch}}]}}
            ]
        }
        for ch in reply
    )
    assert _timed(accumulator, [*payloads]) + _timed(accumulator, rest) < 15
    assert accumulator.finish().tool_calls[0].raw_arguments == reply


def _slot(index: int, arguments: str) -> dict:
    return {
        "choices": [
            {
                "delta": {
                    "tool_calls": [
                        {
                            "index": index,
                            "function": {"name": "w", "arguments": arguments},
                        }
                    ]
                }
            }
        ]
    }


def test_many_empty_tool_calls_do_not_slow_each_check():
    """A reply that opens 20,000 tool calls with no arguments, then writes 4,000 chunks of 300
    characters. Each check used to walk every call. Before the fix: 17 s. After: 0.2 s."""
    text = _varied_text(4_000 * 300)
    payloads = [_slot(i, "") for i in range(20_000)]
    payloads += [
        {"choices": [{"delta": {"content": text[i : i + 300]}}]}
        for i in range(0, len(text), 300)
    ]
    assert _timed(oc._StreamAccumulator(), payloads) < 3


def test_many_one_character_tool_calls_are_linear_too():
    """32,000 tool calls of one character each. Before the fix: 31 s. After: 0.2 s."""
    text = _varied_text(32_000)
    accumulator = oc._StreamAccumulator()
    assert _timed(accumulator, (_slot(i, ch) for i, ch in enumerate(text))) < 3
    assert "".join(call.raw_arguments for call in accumulator.finish().tool_calls) == text


def test_ollama_s_reader_is_linear_too():
    """Before the fix: 17 s for 32,000."""
    reply = _varied_text(64_000)
    accumulator = _NativeAccumulator()
    assert _timed(accumulator, ({"message": {"content": ch}} for ch in reply)) < 5
    assert accumulator.finish().content == reply


def test_the_classifier_s_brace_scan_is_linear():
    """Before the fix: 8.2 s for 160,000 `{`. After: under a millisecond."""
    start = time.perf_counter()
    _json_candidates("{" * 160_000)
    assert time.perf_counter() - start < 1


def test_the_classifier_s_fence_scan_is_linear():
    """A fence then 40,000 spaces and no closing fence. Before the fix: 10 s. After: well
    under a millisecond."""
    start = time.perf_counter()
    _json_candidates("```json" + " " * 40_000)
    assert time.perf_counter() - start < 1


@settings(max_examples=3000)
@given(
    st.lists(
        st.sampled_from(["`", "```", "json", "js", " ", "\n", "\u2003", "a", "{", "}"]),
        max_size=25,
    ).map("".join)
)
def test_the_fence_scan_captures_what_the_pattern_captured(text):
    import re

    fenced = re.search(r"```(?:json)?\s*(.+?)```", text, re.DOTALL)
    assert _fenced(text) == (fenced.group(1) if fenced else None)


@given(st.text(alphabet="{}ab\n `", max_size=60))
def test_the_brace_scan_finds_what_the_pattern_found(text):
    import re

    old = re.search(r"\{.*\}", text, re.DOTALL)
    candidates = _json_candidates(text)
    fenced = re.search(r"```(?:json)?\s*(.+?)```", text, re.DOTALL)
    expected = (
        [text]
        + ([fenced.group(1).strip()] if fenced else [])
        + ([old.group(0)] if old else [])
    )
    assert candidates == expected


# -- The control-token filter (#24), as it was before: it copied the rest of the delta per marker --


class _OldControlTokenFilter:
    _MAX_HELD = 64

    def __init__(self) -> None:
        self._held = ""

    def feed(self, text: str) -> str:
        buffer = self._held + text
        self._held = ""
        emitted: list[str] = []
        while buffer:
            start = buffer.find("<|")
            if start < 0:
                if buffer.endswith("<"):
                    self._held = "<"
                    buffer = buffer[:-1]
                emitted.append(buffer)
                break
            emitted.append(buffer[:start])
            remainder = buffer[start:]
            end = remainder.find(">")
            if end < 0:
                if len(remainder) <= self._MAX_HELD:
                    self._held = remainder
                else:
                    oc._ControlTokenFilter._release(self, remainder, emitted)  # type: ignore[arg-type]
                break
            if end >= self._MAX_HELD:
                emitted.append(remainder[:2])
                buffer = remainder[2:]
                continue
            buffer = remainder[end + 1 :]
        return "".join(emitted)

    def flush(self) -> str:
        held, self._held = self._held, ""
        return held


_MARKER_TEXT = st.lists(
    st.one_of(st.sampled_from(["<|", "<", "|", ">", "<|end|>", "<|channel>", "a", " "]),
              st.text(alphabet="ab<|> ", max_size=70)),
    max_size=12,
).map("".join)


@settings(max_examples=1500, deadline=None)
@given(deltas=st.lists(_MARKER_TEXT, max_size=6))
def test_the_control_token_filter_lets_out_what_it_did(deltas):
    new, old = oc._ControlTokenFilter(), _OldControlTokenFilter()
    for delta in deltas:
        assert new.feed(delta) == old.feed(delta)
        assert new._held == old._held
    assert new.flush() == old.flush()


@pytest.mark.parametrize("delta", [
    "<|a>" * 200_000,                       # many markers, each closed
    "<|" + "a" * 100 + ">" * 1 + "<|x" * 200_000 + ">",   # many `<|`, the `>` far away
    ("<|" + "b" * 100 + ">") * 40_000,      # markers too long to be markers
])
def test_the_control_token_filter_is_linear_in_one_delta(delta):
    start = time.perf_counter()
    oc._ControlTokenFilter().feed(delta)
    assert time.perf_counter() - start < 1.0


@pytest.mark.parametrize("gap", [61, 62, 63, 64, 65])
@pytest.mark.parametrize("split", [None, 1, 30, 64])
def test_a_marker_is_at_most_64_characters_as_before(gap, split):
    """`<|`, then `gap` letters, then `>`: the `>` at 63 or less from the `<|` ends a marker,
    at 64 or more it is prose, whole or split across two deltas."""
    text = "a <|" + "x" * gap + "> b"
    deltas = [text] if split is None else [text[:split], text[split:]]
    new, old = oc._ControlTokenFilter(), _OldControlTokenFilter()
    out_new = "".join(new.feed(d) for d in deltas) + new.flush()
    out_old = "".join(old.feed(d) for d in deltas) + old.flush()
    assert out_new == out_old
    assert out_new == ("a  b" if gap + 2 < 64 else text)
