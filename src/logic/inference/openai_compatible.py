"""The OpenAI-compatible chat-completions implementation of ``ChatModel``.

Deliberately built on ``urllib`` from the standard library rather than a
vendor SDK: DR-006 makes the wire shape the integration surface, and a
hand-rolled client keeps AutoSE installable with no provider package and no
opinion about which vendor's client library is present.
"""

from __future__ import annotations

import bisect
import errno
import http.client
import json
import socket
import ssl
import time
import urllib.error
import urllib.request
import zlib
from collections.abc import Iterator
from typing import Any

from ..errors import (
    InferenceError,
    InferenceTimeoutError,
    MalformedToolCallError,
    ProviderContextLengthError,
    ProviderRateLimitError,
)
from ..settings import setting
from .settings import InferenceSettings
from .types import CompletionResult, StreamChunk, ToolCall, Usage

__all__ = ["OpenAICompatibleChatModel"]

#: Substrings in a provider's error body that mean "your request was too long".
#: Matching on text is unavoidable — the OpenAI-compatible shape has no
#: standard machine-readable code for it — so keep this at the boundary, where
#: DR-006 says provider quirks belong.
_CONTEXT_ERROR_HINTS = ("context", "token", "length", "exceed", "maximum")
#: The statuses a context-window rejection comes back with: the request itself
#: was refused as too large. A rate limit or a gateway error is never one,
#: however its message is worded: "Rate limit exceeded" holds "exceed" (DR-079).
_CONTEXT_ERROR_CODES = frozenset({400, 413, 422})

#: Field names under which runtimes return a reasoning model's chain of
#: thought. None of these is in the OpenAI chat-completions spec, which is
#: precisely why reading them belongs here at the boundary (DR-006, DR-016).
_REASONING_FIELDS = ("reasoning", "reasoning_content", "thinking")


class _ControlTokenFilter:
    """Strips chat-template control tokens from a streamed text channel.

    Some models leak raw template markers (``<|channel>``, ``<|end|>``) into
    their reasoning output. They arrive split across deltas, so a per-delta
    regex cannot catch them: text is held back from the moment an opening
    ``<|`` is seen until its closing ``>`` arrives.
    """

    #: Longest held-back fragment before we conclude the ``<|`` was literal
    #: text rather than an unterminated marker, and release it. Also the
    #: longest marker: a ``<|`` whose ``>`` comes later than this is literal
    #: text too, so a whole reply loses no more than a stream would (#24).
    _MAX_HELD = 64

    def __init__(self) -> None:
        self._held = ""

    def feed(self, text: str) -> str:
        buffer = self._held + text
        self._held = ""
        emitted: list[str] = []
        # Indexes into one buffer, never its rest copied: a delta with many
        # `<|` in it cost time quadratic in its length (GHSA-8jv9-hgv7-c8wm).
        # Whether any `>` follows is known from the last one; where a marker
        # ends is looked for only as far as a marker can reach.
        last_close = buffer.rfind(">")
        position = 0
        while position < len(buffer):
            start = buffer.find("<|", position)
            if start < 0:
                # A trailing lone "<" could begin a marker in the next delta.
                if buffer.endswith("<"):
                    self._held = "<"
                    emitted.append(buffer[position:-1])
                else:
                    emitted.append(buffer[position:])
                break
            emitted.append(buffer[position:start])
            if last_close < start:
                remainder = buffer[start:]
                if len(remainder) <= self._MAX_HELD:
                    self._held = remainder
                else:
                    self._release(remainder, emitted)
                break
            end = buffer.find(">", start, start + self._MAX_HELD)
            if end < 0:
                # Longer than any marker: the `<|` is prose ("x <|y ... a > b").
                emitted.append("<|")
                position = start + 2
                continue
            position = end + 1
        return "".join(emitted)

    def _release(self, remainder: str, emitted: list[str]) -> None:
        """Let out an over-long fragment that has no ``>`` in it (#24).

        Its opening ``<|`` was literal text. A later ``<|`` in it can still
        open a marker that the next delta closes, so the fragment is released
        only up to its last ``<|``, which is held. Likewise a trailing lone
        ``<``. Nothing held is ever longer than ``_MAX_HELD``.
        """
        last = remainder.rfind("<|")
        if last > 0 and len(remainder) - last <= self._MAX_HELD:
            emitted.append(remainder[:last])
            self._held = remainder[last:]
        elif remainder.endswith("<"):
            emitted.append(remainder[:-1])
            self._held = "<"
        else:
            emitted.append(remainder)

    def flush(self) -> str:
        held, self._held = self._held, ""
        return held


def _strip_markers(text: str) -> str:
    """*text* with template markers removed, as one whole reasoning field (#24)."""
    markers = _ControlTokenFilter()
    return markers.feed(text) + markers.flush()


#: A runtime's own parser rejecting the tool call a model wrote (DR-039). Seen
#: from Ollama as "XML syntax error on line 3: element <function> closed by
#: </parameter>" (Qwen) and as "invalid arguments in call to tool "edit_file":
#: invalid character '\\t' in string literal" (Gemma 4).
_TOOL_CALL_ERROR_HINTS = (
    "xml syntax error", "tool call", "parsing tool", "parse tool", "in call to tool",
)


def raise_for_unparsed_tool_call(text: str) -> None:
    """Raise :class:`MalformedToolCallError` if *text* is a runtime's parser
    refusing the tool call the model wrote, so the agent loop asks again (DR-039)."""
    lowered = text.lower()
    if any(hint in lowered for hint in _TOOL_CALL_ERROR_HINTS):
        raise MalformedToolCallError(text)


#: The error code (or type) a provider gives a request over its rate limit.
_RATE_LIMIT_CODE = "rate_limit_exceeded"


def _error_fields(body: str) -> tuple[str, str, str]:
    """The ``code``, ``type`` and ``message`` of a JSON error body, else empty.

    Both shapes in use are read: ``{"error": {"code": …}}`` (OpenAI, Groq) and
    the same fields at the top level.
    """
    try:
        decoded = json.loads(body)
    except Exception:  # noqa: BLE001 - best-effort: a body nested too deep raises RecursionError
        return "", "", ""
    if not isinstance(decoded, dict):
        return "", "", ""
    error = decoded.get("error")
    fields = error if isinstance(error, dict) else decoded
    return tuple(  # type: ignore[return-value]
        str(fields.get(name) or "") for name in ("code", "type", "message")
    )


def _raise_for_per_minute_limit(status: int, body: str) -> None:
    """Raise :class:`ProviderRateLimitError` for a 413 the provider marks as a rate limit.

    Groq refuses a request larger than its tokens-per-minute budget with 413,
    a refusal status, and a body whose ``code`` is ``rate_limit_exceeded``.
    The field is the provider's own word for the error, not its prose, so it
    is read before the context hints (DR-079, #43). Waiting does not let that
    request pass, so it is not retried.
    """
    if status != 413:
        return
    code, kind, message = _error_fields(body)
    if _RATE_LIMIT_CODE not in (code, kind):
        return
    raise ProviderRateLimitError(
        "the provider refused the request as larger than its per-minute token limit "
        "(HTTP 413). Send less (a narrower request, or a smaller context window), "
        "or raise the limit with the provider."
        + (f" The provider said: {message}" if message else "")
    )


def _reasoning_of(payload: dict) -> str:
    for field in _REASONING_FIELDS:
        value = payload.get(field)
        if isinstance(value, str) and value:
            return value
    return ""


#: Gateway statuses a proxy in front of the runtime returns while its upstream
#: is briefly unreachable, plus 429: a rate limit (a hosted free tier's, say)
#: clears by itself, and giving up on it would end a long run on a blip.
_TRANSIENT_HTTP_CODES = frozenset({429, 502, 503, 504})
#: Put on the reasoning channel between a chain of thought a dropped stream cut
#: off and the re-sent request's own (DR-014, amended; #22).
_RESENT_REASONING = (
    "\n\n[the connection dropped part-way; the reasoning above was cut off, "
    "and the re-sent request's reasoning follows]\n\n"
)
#: Seconds to wait before each retry of a transient failure (about 15 minutes
#: in all), after which the last error is raised as before.
_TRANSIENT_RETRY_DELAYS = (5, 10, 20, 40, 60, 60, 60, 60, 120, 120, 120, 120, 120)

#: OS errors that mean this machine's own network changed under an open
#: connection: Wi-Fi switched, or a laptop woke from sleep and its old address
#: is gone ("Can't assign requested address"). Nothing is wrong with the
#: endpoint. Like a lost name lookup, they are retried only once the endpoint
#: has answered in this process; before that they more likely mean a wrong
#: address (DR-082).
_NETWORK_CHANGED_ERRNOS = frozenset(
    code
    for code in (
        getattr(errno, "EADDRNOTAVAIL", None),
        getattr(errno, "ENETDOWN", None),
        getattr(errno, "ENETRESET", None),
        getattr(errno, "EHOSTDOWN", None),
    )
    if code is not None
)


class _TransientInferenceError(Exception):
    """A failure worth retrying; carries the error to raise if retries run out."""

    def __init__(self, final: Exception) -> None:
        super().__init__(str(final))
        self.final = final


def _unwrap(exc: BaseException) -> BaseException | str:
    """The error to classify: a ``URLError``'s ``.reason``, else *exc* itself.

    Only a ``URLError`` wraps another error. An ``ssl.SSLError`` the ``ssl``
    module raised has a ``.reason`` of its own, the OpenSSL reason code (such
    as ``"UNEXPECTED_EOF_WHILE_READING"``); reading that instead of the
    exception hid a raw TLS drop from every check below (#41).
    """
    return exc.reason if isinstance(exc, urllib.error.URLError) else exc


def _is_connection_failure(exc: BaseException) -> bool:
    """A refused, reset, dropped or unreachable connection, not a slow response.

    Any of Python's ``ConnectionError`` kinds: refused, reset, aborted, and a
    broken pipe, where the server closed the connection while the request was
    still being sent (DR-082). A TLS connection the server closed without a proper shutdown
    (``ssl.SSLEOFError``, "EOF occurred in violation of protocol") is a
    dropped connection like a reset (DR-078). Other TLS errors, such as a
    certificate that fails verification, are not: retrying them would only
    hide a configuration problem for the length of the backoff.

    A server that closed the connection before sending the whole body it
    announced (``http.client.IncompleteRead``) dropped it too (#42).

    A read timeout is not retried: the request already waited the full
    configured timeout, and repeating it would double a long stall.
    """
    reason = _unwrap(exc)
    if isinstance(
        reason,
        (ConnectionError, ssl.SSLEOFError, http.client.IncompleteRead),
    ):
        return True
    text = str(reason).lower()
    return any(
        needle in text
        for needle in ("connection refused", "connection reset", "network is unreachable",
                       "remote end closed", "no route to host", "broken pipe",
                       "eof occurred in violation of protocol")
    )


def _is_name_lookup_failure(exc: BaseException) -> bool:
    """The endpoint's host name could not be resolved (DNS), however wrapped."""
    reason = _unwrap(exc)
    return isinstance(reason, socket.gaierror)


def _is_network_change(exc: BaseException) -> bool:
    """This machine's network changed under the connection, however wrapped."""
    reason = _unwrap(exc)
    return isinstance(reason, OSError) and reason.errno in _NETWORK_CHANGED_ERRNOS


class OpenAICompatibleChatModel:
    """Speaks ``POST {base_url}/chat/completions`` and nothing else."""

    def __init__(self, settings: InferenceSettings) -> None:
        self._settings = settings
        #: Whether the endpoint has answered at least once. A host name that
        #: has resolved before and stops resolving is a network blip (a laptop
        #: waking, Wi-Fi changing), worth retrying; one that never resolved is
        #: most likely a typo in the address, which should fail at once
        #: (DR-078).
        self._reached = False

    def _is_transient(self, exc: BaseException) -> bool:
        """Whether *exc* is a dropped connection worth retrying with backoff."""
        if _is_connection_failure(exc):
            return True
        return self._reached and (_is_name_lookup_failure(exc) or _is_network_change(exc))

    @property
    def model(self) -> str:
        return self._settings.model

    @property
    def settings(self) -> InferenceSettings:
        return self._settings

    # -- public API ----------------------------------------------------

    def complete(
        self,
        messages: list[dict],
        *,
        tools: list[dict] | None = None,
        max_output_tokens: int | None = None,
        reasoning_effort: str | None = None,
    ) -> CompletionResult:
        payload = self._request_body(
            messages,
            tools,
            max_output_tokens,
            stream=False,
            reasoning_effort=reasoning_effort,
        )
        response = self._post(payload)
        return self._normalise(response)

    def stream(
        self,
        messages: list[dict],
        *,
        tools: list[dict] | None = None,
        max_output_tokens: int | None = None,
        reasoning_effort: str | None = None,
    ) -> Iterator[StreamChunk]:
        if not self._settings.stream:
            # Same chunks a stream would end with, from one ordinary request.
            result = self.complete(
                messages,
                tools=tools,
                max_output_tokens=max_output_tokens,
                reasoning_effort=reasoning_effort,
            )
            if result.reasoning:
                yield StreamChunk(reasoning=result.reasoning)
            if result.content:
                yield StreamChunk(content=result.content)
            yield StreamChunk(result=result)
            return
        payload = self._request_body(
            messages,
            tools,
            max_output_tokens,
            stream=True,
            reasoning_effort=reasoning_effort,
        )
        request = self._build_request(payload)
        accumulator = _StreamAccumulator()
        streamed = False
        # Whether reasoning was streamed: the re-sent answer's reasoning is
        # then marked off from the cut-off chain, not run into it (#22).
        reasoned = False
        try:
            # S310: the URL is the operator's own configured endpoint, not
            # anything a model supplied.
            with urllib.request.urlopen(  # noqa: S310
                request, timeout=self._settings.timeout
            ) as response:
                self._reached = True
                for raw_line in response:
                    chunk = self._parse_sse_line(raw_line)
                    if chunk is None:
                        continue
                    content, reasoning = accumulator.absorb(chunk)
                    _stop_if_repeating(accumulator)
                    if content or reasoning:
                        # Whether answer text reached the screen: reasoning
                        # alone is not "the text above" a re-send marks (#22).
                        streamed = streamed or bool(content)
                        reasoned = reasoned or bool(reasoning)
                        yield StreamChunk(content=content, reasoning=reasoning)
        except urllib.error.HTTPError as exc:
            # A rate limit or a gateway error is retried with backoff by the
            # non-streaming path below; only a real refusal is translated here
            # (DR-079). Not every OpenAI-compatible server implements SSE
            # either, and falling back to one non-streaming call keeps those
            # usable.
            if exc.code not in _TRANSIENT_HTTP_CODES:
                self._raise_for_http_error(exc)
            yield from self._fall_back_to_complete(
                messages, streamed, tools, max_output_tokens, reasoning_effort,
                reasoned=reasoned,
            )
            return
        # Any other network error: an OSError (URLError, a timeout, a dropped
        # connection and a TLS error are all OSErrors) or an HTTP protocol
        # error (http.client.HTTPException, such as a body cut short). A
        # failure part-way through the body arrives unwrapped: a TLS drop
        # (DR-078) or the machine's address vanishing on wake (DR-082). An
        # OSError not worth retrying ends the run with AutoSE's own error. A
        # protocol error falls back like a dropped connection: the retried
        # request either recovers or ends with AutoSE's own error, never a
        # traceback (#42).
        except (OSError, http.client.HTTPException) as exc:
            if not self._is_transient(exc) and not isinstance(
                exc, http.client.HTTPException
            ):
                raise InferenceTimeoutError(self._unreachable_message(exc)) from exc
            yield from self._fall_back_to_complete(
                messages, streamed, tools, max_output_tokens, reasoning_effort,
                reasoned=reasoned,
            )
            return
        yield StreamChunk(result=accumulator.finish())

    def _fall_back_to_complete(
        self,
        messages: list[dict],
        streamed: bool,
        tools: list[dict] | None,
        max_output_tokens: int | None,
        reasoning_effort: str | None,
        *,
        reasoned: bool = False,
    ) -> Iterator[StreamChunk]:
        """Finish a failed stream with the retried non-streaming request.

        Streaming has no retry of its own, so the request is repeated the way
        a non-streaming one is (with backoff). Text already shown cannot be
        taken back, and the re-sent request is a new answer that can say
        something else: so first a `resent` chunk, which an Adapter shows as
        "the text above was cut off", then the new answer's text, which is the
        one the loop acts on (DR-014, amended; #22). Sent before the request,
        so the wait for it is explained while it lasts. *streamed* is whether
        answer text was shown; reasoning alone is not marked.

        The new answer's reasoning is yielded too, on its own channel, so the
        answer that replaces the text above does not lose its thinking. When
        reasoning had streamed (*reasoned*), a line on that channel comes
        first, so the cut-off chain and the new one do not read as one.
        """
        if streamed:
            yield StreamChunk(resent=True)
        result = self.complete(
            messages,
            tools=tools,
            max_output_tokens=max_output_tokens,
            reasoning_effort=reasoning_effort,
        )
        if result.reasoning:
            if reasoned:
                yield StreamChunk(reasoning=_RESENT_REASONING)
            yield StreamChunk(reasoning=result.reasoning)
        if result.content:
            yield StreamChunk(content=result.content)
        yield StreamChunk(result=result)

    # -- request construction ------------------------------------------

    def _request_body(
        self,
        messages: list[dict],
        tools: list[dict] | None,
        max_output_tokens: int | None,
        *,
        stream: bool,
        reasoning_effort: str | None = None,
    ) -> dict[str, Any]:
        body: dict[str, Any] = {
            "temperature": self._settings.temperature,
            **{
                key: value
                for key, value in self._settings.request_extras.items()
                if key not in ("model", "messages", "tools", "stream", "stream_options")
            },
            "model": self._settings.model,
            "messages": messages,
        }
        if tools:
            body["tools"] = tools
        if max_output_tokens and max_output_tokens > 0:
            body["max_tokens"] = max_output_tokens
        if reasoning_effort:
            # Standard OpenAI field (DR-020); a runtime that ignores it is
            # unaffected, one that honours it skips reasoning altogether.
            body["reasoning_effort"] = reasoning_effort
        if stream:
            body["stream"] = True
            # Standard OpenAI option; runtimes that ignore unknown fields are
            # unaffected, and one that rejects it falls back to the
            # non-streaming path below, which reports usage anyway.
            body["stream_options"] = {"include_usage": True}
        return body

    def _build_request(self, body: dict) -> urllib.request.Request:
        headers = {"Content-Type": "application/json"}
        if self._settings.api_key:
            headers["Authorization"] = f"Bearer {self._settings.api_key}"
        # S310: the base URL is the operator's own configured endpoint.
        return urllib.request.Request(  # noqa: S310
            f"{self._settings.base_url}/chat/completions",
            data=json.dumps(body).encode("utf-8"),
            headers=headers,
            method="POST",
        )

    def _post(self, body: dict) -> dict:
        """POST once, retrying transient gateway and connection failures.

        A proxy or tunnel between AutoSE and the runtime can drop for a few
        seconds; treating its 502 as fatal ended hour-long runs on a blip.
        """
        for delay in (*_TRANSIENT_RETRY_DELAYS, None):
            try:
                return self._post_once(body)
            except _TransientInferenceError as exc:
                if delay is None:
                    raise exc.final from exc.__cause__
                time.sleep(delay)
        raise AssertionError("unreachable")

    def _post_once(self, body: dict) -> dict:
        request = self._build_request(body)
        try:
            with urllib.request.urlopen(  # noqa: S310 - configured endpoint
                request, timeout=self._settings.timeout
            ) as response:
                self._reached = True
                # `json.loads` is typed `Any`; a provider that answers with a
                # list or a bare string is a protocol violation, and saying so
                # here beats an AttributeError three frames later.
                decoded = json.loads(response.read().decode("utf-8"))
                if not isinstance(decoded, dict):
                    raise InferenceError(
                        "inference backend returned a "
                        f"{type(decoded).__name__}, not a JSON object"
                    )
                return decoded
        except urllib.error.HTTPError as exc:
            if exc.code in _TRANSIENT_HTTP_CODES:
                final = InferenceError(f"inference backend returned HTTP {exc.code}")
                raise _TransientInferenceError(final) from exc
            self._raise_for_http_error(exc)
            if exc.code in (401, 403):
                raise InferenceError(
                    f"inference backend returned HTTP {exc.code}: "
                    + (
                        "it refused the API key. Check AUTOSE_API_KEY, or the key saved in the dashboard."
                        if self._settings.api_key
                        else "the server needs an API key. Set AUTOSE_API_KEY, or add it in the dashboard."
                    )
                ) from exc
            raise InferenceError(f"inference backend returned HTTP {exc.code}") from exc
        # Any OSError: a connection dropped while the body was being read
        # arrives unwrapped, not as a URLError (DR-078, DR-082). An HTTP
        # protocol error is not an OSError, and is classified the same way:
        # a body cut short is a dropped connection (#42).
        except (OSError, http.client.HTTPException) as exc:
            final = InferenceTimeoutError(self._unreachable_message(exc))
            if self._is_transient(exc):
                raise _TransientInferenceError(final) from exc
            raise final from exc
        except json.JSONDecodeError as exc:
            raise InferenceError(
                f"inference backend returned a non-JSON response: {exc}"
            ) from exc

    def _unreachable_message(self, exc: Exception) -> str:
        return (
            f"could not reach the inference backend at {self._settings.base_url}: {exc}"
        )

    @staticmethod
    def _raise_for_http_error(exc: urllib.error.HTTPError) -> None:
        """Translate a context-window rejection into its own typed error.

        Only a refused request (``_CONTEXT_ERROR_CODES``) can be one: the
        hints are common words, and a rate limit's "Rate limit exceeded" was
        read as a context overflow and ended the run (DR-079).
        """
        if exc.code not in _CONTEXT_ERROR_CODES:
            return
        try:
            body = exc.read().decode("utf-8", errors="replace")
        except Exception:  # noqa: BLE001 - body is best-effort diagnostics
            body = ""
        _raise_for_per_minute_limit(exc.code, body)
        lowered = body.lower()
        if any(hint in lowered for hint in _CONTEXT_ERROR_HINTS):
            raise ProviderContextLengthError(body or f"HTTP {exc.code}") from exc

    # -- response normalisation ----------------------------------------

    @staticmethod
    def _normalise(response: dict) -> CompletionResult:
        choices = response.get("choices") or []
        if not choices:
            raise InferenceError("inference backend returned no choices")
        choice = choices[0] or {}
        message = choice.get("message") or {}
        raw_calls = message.get("tool_calls") or []
        calls = tuple(
            ToolCall.from_payload(call, fallback_index=index)
            for index, call in enumerate(raw_calls)
            if isinstance(call, dict)
        )
        return CompletionResult(
            content=str(message.get("content") or ""),
            tool_calls=calls,
            usage=Usage.from_payload(response.get("usage")),
            finish_reason=str(choice.get("finish_reason") or ""),
            # The same filter a stream's reasoning goes through (DR-016, #24).
            reasoning=_strip_markers(_reasoning_of(message)),
        )

    @staticmethod
    def _parse_sse_line(raw_line: bytes) -> dict | None:
        """Return the decoded payload of one SSE line, or ``None`` to skip it."""
        line = raw_line.decode("utf-8", errors="replace").strip()
        if not line.startswith("data:"):
            return None
        data = line[len("data:") :].strip()
        if not data or data == "[DONE]":
            return None
        try:
            payload = json.loads(data)
        except json.JSONDecodeError:
            return None
        return payload if isinstance(payload, dict) else None


#: A streamed reply is checked for a runaway loop once it has this many
#: characters of text and tool arguments, and again every
#: `_REPEAT_CHECK_EVERY` characters after that (DR-084).
_REPEAT_WINDOW = 1500
_REPEAT_CHECK_EVERY = 300
#: The latest window compressing below this share of its size is a loop.
#: Ordinary code, prose and commands compress to about 0.3-0.5; a model
#: writing one line over and over with a counter in it, below 0.1.
_REPEAT_RATIO = 0.12


class _Tail:
    """How much of one part of a reply has been written, and its last characters.

    Holds at least the last `_REPEAT_WINDOW` characters (all of them while
    the part is shorter) and at most twice that, so adding a piece costs the
    piece and a bounded copy, never the whole part. *order* is the part's
    place in the reply as the check reads it: the text first, then each tool
    call's arguments in the order the calls appeared.
    """

    __slots__ = ("length", "text", "order", "state")

    #: `state`: not yet written to, among the recent tails, or left behind
    #: (later parts already hold a whole window, so it is never read again).
    NEW, RECENT, PAST = 0, 1, 2

    def __init__(self, order: int) -> None:
        self.length = 0
        self.text = ""
        self.order = order
        self.state = _Tail.NEW

    def add(self, piece: str) -> None:
        repeat_window_chars = setting("inference.repeat_window_chars", _REPEAT_WINDOW)
        self.length += len(piece)
        text = self.text + piece
        self.text = (
            text[-repeat_window_chars:] if len(text) > 2 * repeat_window_chars else text
        )

    def held(self) -> int:
        """How much of the window this part can give: at most a whole window."""
        return min(self.length, setting("inference.repeat_window_chars", _REPEAT_WINDOW))


def _last_chars(tails: list[_Tail], count: int) -> str:
    """The last *count* characters of the parts *tails* end, joined in order.

    Each tail holds at least the last *count* characters of its part, which
    is all that the end of the joined text can need from it. Walked from the
    end, it stops as soon as it has enough.
    """
    picked: list[str] = []
    have = 0
    for tail in reversed(tails):
        if have >= count:
            break
        picked.append(tail.text)
        have += len(tail.text)
    return "".join(reversed(picked))[-count:]


class _RepetitionCheck:
    """DR-084's runaway check, shared by both streaming readers.

    `_StreamAccumulator` (SSE) and Ollama's `_NativeAccumulator` (NDJSON)
    each say what the reply has written so far; the check itself, and the
    error that stops the reply, are the same for both (#69).

    It runs after every chunk, so it must not read the whole reply: the
    readers count what they write as they go (`_wrote`) and keep the end of
    each part (`_Tail`). Only the parts that can still reach the window are
    kept in order (`_recent`): the last ones that have been written to, until
    they hold a whole window between them. A part before those is never read
    again, since the parts after it only grow. So a chunk costs at most a
    window's worth of work, however long the reply and however many tool calls
    it opens (GHSA-8jv9-hgv7-c8wm).
    """

    def __init__(self) -> None:
        self._checked_at = 0
        self._written = 0
        self._recent: list[_Tail] = []
        self._recent_held = 0

    def _wrote(self, tail: _Tail, piece: str) -> None:
        """Add *piece* to the part *tail* ends, and to the running count."""
        repeat_window_chars = setting("inference.repeat_window_chars", _REPEAT_WINDOW)
        if not piece:
            return
        held = tail.held()
        tail.add(piece)
        self._written += len(piece)
        if tail.state == _Tail.RECENT:
            self._recent_held += tail.held() - held
        elif tail.state == _Tail.NEW:
            recent = self._recent
            if (
                recent
                and tail.order < recent[0].order
                and self._recent_held >= repeat_window_chars
            ):
                tail.state = _Tail.PAST
                return
            # At most a window's worth of tails (each holds a character).
            bisect.insort(recent, tail, key=lambda t: t.order)
            tail.state = _Tail.RECENT
            self._recent_held += tail.held()
        else:
            return
        recent = self._recent
        while (
            len(recent) > 1
            and self._recent_held - recent[0].held() >= repeat_window_chars
        ):
            past = recent.pop(0)
            past.state = _Tail.PAST
            self._recent_held -= past.held()

    def repeating(self) -> str:
        """A short sample of the reply when it has started repeating itself.

        Returns "" when it has not, or when it is too soon to tell. Reasoning
        is left out: it is not run, and the cap still bounds it.
        """
        repeat_window_chars = setting("inference.repeat_window_chars", _REPEAT_WINDOW)
        written = self._written
        if written < repeat_window_chars or written - self._checked_at < setting(
            "inference.repeat_check_every_chars", _REPEAT_CHECK_EVERY
        ):
            return ""
        self._checked_at = written
        recent = _last_chars(self._recent, repeat_window_chars).encode("utf-8", "replace")
        if len(zlib.compress(recent, 6)) >= setting(
            "inference.repeat_ratio", _REPEAT_RATIO
        ) * len(recent):
            return ""
        return " ".join(recent[-120:].decode("utf-8", "replace").split())


def _stop_if_repeating(accumulator: _RepetitionCheck) -> None:
    """Stop a streamed reply that has started repeating itself (DR-084).

    Stopped here, not at the output cap: the agent loop asks again through
    DR-039's malformed-call retry instead of waiting minutes for 8K tokens of
    the same line.
    """
    loop = accumulator.repeating()
    if loop:
        raise MalformedToolCallError(
            "the reply was stopped because it kept repeating "
            f"itself ({loop}). Keep commands short: generate "
            "many cases with a loop instead of writing each one out",
            reason="it kept repeating itself",
        )


class _CallSlot:
    """One streamed tool call as its deltas arrive: id, name and argument pieces."""

    __slots__ = ("id", "name", "arguments", "tail")

    def __init__(self, order: int) -> None:
        self.id = ""
        self.name = ""
        self.arguments: list[str] = []
        self.tail = _Tail(order)


class _StreamAccumulator(_RepetitionCheck):
    """Reassembles a streamed turn — content and tool calls — from SSE deltas.

    Tool-call arguments arrive split across arbitrarily many chunks and are
    addressed by ``index`` rather than by ``id``, so they are stitched back
    together per index here. Doing this at the provider boundary is what lets
    the agent loop treat a streamed round exactly like a non-streamed one.
    """

    def __init__(self) -> None:
        super().__init__()
        self._content: list[str] = []
        self._content_tail = _Tail(-1)
        self._reasoning: list[str] = []
        self._reasoning_filter = _ControlTokenFilter()
        self._calls: dict[int, _CallSlot] = {}
        self._finish_reason = ""
        self._usage = Usage()

    def absorb(self, payload: dict) -> tuple[str, str]:
        """Fold one chunk in, returning its ``(content, reasoning)`` deltas."""
        # Ollama reports a tool call it could not parse as an error chunk in a
        # stream that opened with 200. Skipped, the round looked like a model
        # that chose to say nothing, and the call was lost (DR-039).
        error = payload.get("error")
        if error:
            message = error.get("message") if isinstance(error, dict) else error
            raise_for_unparsed_tool_call(str(message or ""))
        usage = payload.get("usage")
        if isinstance(usage, dict):
            self._usage = Usage.from_payload(usage)

        choices = payload.get("choices") or []
        if not choices or not isinstance(choices[0], dict):
            return "", ""
        choice = choices[0]
        if choice.get("finish_reason"):
            self._finish_reason = str(choice["finish_reason"])

        delta = choice.get("delta") or {}
        if not isinstance(delta, dict):
            return "", ""

        for entry in delta.get("tool_calls") or []:
            if isinstance(entry, dict):
                self._absorb_tool_call(entry)

        content = delta.get("content")
        content = content if isinstance(content, str) else ""
        if content:
            self._content.append(content)
            self._wrote(self._content_tail, content)

        reasoning = self._reasoning_filter.feed(_reasoning_of(delta))
        if reasoning:
            self._reasoning.append(reasoning)

        return content, reasoning

    def _absorb_tool_call(self, entry: dict) -> None:
        index = entry.get("index")
        key = int(index) if isinstance(index, int) else len(self._calls)
        slot = self._calls.get(key)
        if slot is None:
            # Ordered as the calls appeared, as the check has always read them.
            slot = self._calls[key] = _CallSlot(len(self._calls))
        if entry.get("id"):
            slot.id = str(entry["id"])
        function = entry.get("function") or {}
        if not isinstance(function, dict):
            return
        if function.get("name"):
            slot.name = str(function["name"])
        arguments = function.get("arguments")
        if isinstance(arguments, str) and arguments:
            # Kept as pieces and joined once: `+=` on a string held in a
            # container copies it every time.
            slot.arguments.append(arguments)
            self._wrote(slot.tail, arguments)

    def finish(self) -> CompletionResult:
        trailing = self._reasoning_filter.flush()
        if trailing:
            self._reasoning.append(trailing)
        calls = tuple(
            ToolCall.from_payload(
                {
                    "id": slot.id,
                    "function": {
                        "name": slot.name,
                        "arguments": "".join(slot.arguments),
                    },
                },
                fallback_index=index,
            )
            # Every call, as `_normalise` keeps every call object: one with
            # no name is run like any other and answered with an unknown-tool
            # error the model can correct, rather than vanishing from a
            # streamed round only (DR-014, #23).
            for index, slot in sorted(self._calls.items())
        )
        return CompletionResult(
            content="".join(self._content),
            tool_calls=calls,
            usage=self._usage,
            finish_reason=self._finish_reason,
            reasoning="".join(self._reasoning),
        )
