"""Network tool handlers: web search and URL fetch.

Both are approval-gated in the shared executor (DR-012). The handlers add the
boundary approval cannot express: a user approving "fetch this URL" is not
approving a request to a loopback, link-local, or private address. Because
config-driven inference backends commonly *are* on localhost, and cloud
metadata endpoints are one link-local hop away, every hostname is resolved and
refused if any of its addresses is non-global — closing the local SSRF path
even on an approved call.

That check is worth nothing if it only guards the URL the user saw. A redirect
is a second request to an address nobody approved, so DR-023 requires the same
check on **every hop**: the opener below re-validates each ``Location`` before
following it, and refuses the redirect otherwise. Without that, a public page
answering 302 with ``http://169.254.169.254/`` reaches cloud metadata through
a guard that already said yes.

Checking a name is not checking the address that is used. urllib parses the
URL again (it unquotes the host) and resolves the name again when it
connects, so a name server that answers the check with a public address and
the connection with ``127.0.0.1`` (DNS rebinding), or a host the two parsers
read differently, got past the check. So the opener's own connections do the
check (GHSA-p87p-2c7r-f56j): each one resolves the host it is about to
connect to once, refuses if any address is non-global, and connects only to
the addresses it checked. The checks before a request and before a redirect
stay, so a refusal still names the URL and the hop.
"""

from __future__ import annotations

import functools
import http.client
import ipaddress
import re
import socket
import urllib.error
import urllib.parse
import urllib.request
from html.parser import HTMLParser
from typing import Final

from ...settings import DEFAULT, Default, setting
from ..workspace import Workspace

__all__ = ["fetch_url", "web_search", "BlockedRedirectError", "NonPublicAddressError"]

_REQUEST_TIMEOUT: Final[int] = 15
_USER_AGENT: Final[str] = (
    "AutoSE-Agent/1.0 (+tool-call; https://github.com/AutoSE-Labs)"
)
_MAX_FETCH_BYTES: Final[int] = 2_000_000
_DEFAULT_FETCH_CHARS: Final[int] = 6_000
_MAX_FETCH_CHARS: Final[int] = 20_000
_MAX_SEARCH_RESULTS: Final[int] = 10

_URL_PREFIX = re.compile(r"^(https?)://([^/:?#]+)", re.IGNORECASE)
_CHARSET = re.compile(r"charset=([\w-]+)", re.IGNORECASE)
_TAG = re.compile(r"<[^>]+>")

_DUCKDUCKGO_RESULT = re.compile(
    r'<a[^>]+class="result__a"[^>]+href="([^"]+)"[^>]*>(.*?)</a>.*?'
    r'(?:<a[^>]+class="result__snippet"[^>]*>(.*?)</a>)?',
    re.DOTALL,
)


class _TextExtractor(HTMLParser):
    """Minimal stdlib HTML-to-text extraction — no third-party dependency."""

    _SKIP_TAGS = frozenset({"script", "style", "noscript", "template"})
    _BREAK_TAGS = frozenset({"p", "br", "div", "li", "tr", "h1", "h2", "h3", "h4"})

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self._skip_depth = 0
        self.chunks: list[str] = []

    def handle_starttag(self, tag: str, attrs) -> None:
        if tag in self._SKIP_TAGS:
            self._skip_depth += 1
        elif tag in self._BREAK_TAGS:
            self.chunks.append("\n")

    def handle_endtag(self, tag: str) -> None:
        if tag in self._SKIP_TAGS and self._skip_depth > 0:
            self._skip_depth -= 1

    def handle_data(self, data: str) -> None:
        if self._skip_depth == 0 and data.strip():
            self.chunks.append(data.strip())

    def text(self) -> str:
        joined = " ".join(self.chunks)
        return re.sub(r"[ \t]+", " ", re.sub(r"\n\s*", "\n", joined)).strip()


#: IPv6 prefixes whose last 32 bits are an IPv4 address that a translator
#: (NAT64, SIIT) or a dual-stack host may deliver to. `ipaddress` calls
#: `64:ff9b::7f00:1` global, but a NAT64 gateway forwards it to 127.0.0.1.
#: The well-known NAT64 prefix (RFC 6052), IPv4-mapped, SIIT's IPv4-translated
#: and the old IPv4-compatible form. A NAT64 prefix an operator chose for their
#: own network cannot be known here.
_WRAPS_IPV4 = tuple(
    ipaddress.ip_network(prefix)
    for prefix in ("64:ff9b::/96", "::ffff:0:0/96", "::ffff:0:0:0/96", "::/96")
)


def _is_public(ip: ipaddress.IPv4Address | ipaddress.IPv6Address) -> bool:
    """Whether *ip* is global, and so is any IPv4 address it stands for."""
    if not ip.is_global:
        return False
    if isinstance(ip, ipaddress.IPv6Address) and any(ip in net for net in _WRAPS_IPV4):
        return ipaddress.IPv4Address(int(ip) & 0xFFFFFFFF).is_global
    return True


def _refuse_non_public_url(url: str) -> str | None:
    """Return an error string unless *url* is an http(s) URL on a global address."""
    match = _URL_PREFIX.match(url.strip())
    if not match:
        return "Error: only absolute http:// or https:// URLs are supported."
    host = match.group(2)
    try:
        addresses = {info[4][0] for info in socket.getaddrinfo(host, None)}
    except (socket.gaierror, UnicodeError) as exc:
        # UnicodeError: a label IDNA cannot encode (longer than 63 characters, say).
        return f"Error: could not resolve host '{host}': {exc}"
    for address in addresses:
        try:
            ip = ipaddress.ip_address(address)
        except ValueError:
            continue
        if not _is_public(ip):
            return "Error: " + _non_public_reason(host, str(address))
    return None


def _non_public_reason(host: str, address: str) -> str:
    return (
        f"'{host}' resolves to a non-public address ({address}); "
        "fetching internal or private network locations is not allowed."
    )


class NonPublicAddressError(OSError):
    """A connection refused because its host resolved to a non-global address."""

    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.blocked_reason = reason


def _public_addresses(host: str, port: int) -> list[tuple[str, int]]:
    """Resolve *host* once and return where to connect, all of it checked.

    Raises :class:`NonPublicAddressError` if any address is not public
    (:func:`_is_public`), the same rule as :func:`_refuse_non_public_url`. An
    answer that is not an IP address is never connected to.
    """
    infos = socket.getaddrinfo(host, port, 0, socket.SOCK_STREAM)
    targets: list[tuple[str, int]] = []
    for info in infos:
        address = str(info[4][0])
        try:
            ip = ipaddress.ip_address(address)
        except ValueError:
            continue
        if not _is_public(ip):
            raise NonPublicAddressError(_non_public_reason(host, address))
        targets.append((address, port))
    if not targets:
        raise OSError(f"getaddrinfo returned no usable address for '{host}'")
    return targets


def _connect_checked(
    address: tuple[str, int],
    timeout: float | None,
    source_address: tuple[str, int] | None = None,
) -> socket.socket:
    """``socket.create_connection`` to an address :func:`_public_addresses` checked.

    ``http.client`` calls it as ``_create_connection((host, port), timeout,
    source_address)``, *timeout* possibly being socket's "no timeout given"
    default, passed through as is. The host name is resolved here and nowhere
    else: what is connected to is an IP literal from that one answer, so the
    name cannot be asked again.
    """
    host, port = address
    error: OSError | None = None
    for target in _public_addresses(host, port):
        try:
            return socket.create_connection(target, timeout, source_address)
        except OSError as exc:
            error = exc
    assert error is not None
    raise error


class _CheckedHTTPConnection(http.client.HTTPConnection):
    """An ``HTTPConnection`` that connects only to checked, global addresses.

    ``Host`` and, for HTTPS, the TLS server name are still the URL's host:
    only the lookup is replaced.
    """

    def __init__(self, *args, checked: bool = True, **kwargs) -> None:
        super().__init__(*args, **kwargs)
        if checked:
            self._create_connection = _connect_checked


class _CheckedHTTPSConnection(http.client.HTTPSConnection):
    """The HTTPS form of :class:`_CheckedHTTPConnection`."""

    def __init__(self, *args, checked: bool = True, **kwargs) -> None:
        super().__init__(*args, **kwargs)
        if checked:
            self._create_connection = _connect_checked


def _through_proxy(req: urllib.request.Request) -> bool:
    """Whether urllib sends *req* to a proxy the user configured.

    The connection then goes to the proxy, which resolves the URL's host
    itself: only the checks before the request and each redirect apply.
    """
    return bool(getattr(req, "_tunnel_host", None)) or req.has_proxy()


class _CheckedHTTPHandler(urllib.request.HTTPHandler):
    def http_open(self, req):  # Protocol implementation.
        return self.do_open(
            functools.partial(_CheckedHTTPConnection, checked=not _through_proxy(req)), req
        )


class _CheckedHTTPSHandler(urllib.request.HTTPSHandler):
    def https_open(self, req):  # Protocol implementation.
        return self.do_open(
            functools.partial(_CheckedHTTPSConnection, checked=not _through_proxy(req)),
            req,
            context=self._context,  # type: ignore[attr-defined]  # set by HTTPSHandler
        )


class BlockedRedirectError(urllib.error.HTTPError):
    """A redirect whose destination failed the non-public address check."""

    def __init__(self, url: str, reason: str) -> None:
        super().__init__(url, 403, reason, {}, None)  # type: ignore[arg-type]
        self.blocked_reason = reason


class _GuardedRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Re-runs the address check on every hop before following it (DR-023).

    Subclassing rather than disabling redirects keeps urllib's own loop and
    depth limits, which a hand-rolled follow loop would have to reimplement.
    """

    def redirect_request(self, req, fp, code, msg, headers, newurl):  # Protocol implementation.
        refusal = _refuse_non_public_url(newurl)
        if refusal:
            raise BlockedRedirectError(newurl, refusal.removeprefix("Error: "))
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _guarded_opener() -> urllib.request.OpenerDirector:
    """An opener that validates redirect targets and connects only to checked addresses."""
    return urllib.request.build_opener(
        _GuardedRedirectHandler, _CheckedHTTPHandler, _CheckedHTTPSHandler
    )


def _refused_connection(exc: BaseException) -> str:
    """The refusal a checked connection raised under *exc*, or ``""``."""
    reason = getattr(exc, "reason", None)
    return reason.blocked_reason if isinstance(reason, NonPublicAddressError) else ""


def fetch_url(
    url: str,
    max_chars: int | Default = DEFAULT,
    *,
    workspace: Workspace | None = None,
) -> str:
    """Fetch a public web page and return its visible text, bounded."""
    max_chars = setting("web.default_fetch_chars", _DEFAULT_FETCH_CHARS, max_chars)
    default_fetch_chars = setting("web.default_fetch_chars", _DEFAULT_FETCH_CHARS)
    max_fetch_bytes = setting("web.max_fetch_bytes", _MAX_FETCH_BYTES)
    refusal = _refuse_non_public_url(url)
    if refusal:
        return refusal
    try:
        limit = int(max_chars) if max_chars else default_fetch_chars
    except (TypeError, ValueError):
        limit = default_fetch_chars
    limit = max(1, min(limit, setting("web.max_fetch_chars", _MAX_FETCH_CHARS)))

    # S310: `url` has already been validated as public http(s), and is
    # re-validated on every redirect hop (DR-023).
    request = urllib.request.Request(  # noqa: S310
        url,
        headers={
            "User-Agent": setting("web.user_agent", _USER_AGENT),
            "Accept": "text/html,application/xhtml+xml",
        },
    )
    try:
        with _guarded_opener().open(
            request, timeout=setting("web.request_timeout_seconds", _REQUEST_TIMEOUT)
        ) as response:
            content_type = response.headers.get("Content-Type", "")
            raw = response.read(max_fetch_bytes + 1)
    except BlockedRedirectError as exc:
        return (
            f"Error: {url} redirected to a non-public address, which was refused. "
            f"{exc.blocked_reason}"
        )
    except urllib.error.HTTPError as exc:
        return f"Error: HTTP {exc.code} fetching {url}"
    except (urllib.error.URLError, OSError, ValueError, http.client.HTTPException) as exc:
        # OSError: a timeout, or the connection reset while the body is read.
        # ValueError: a label IDNA cannot encode (`UnicodeError`).
        # HTTPException: a host http.client refuses (`InvalidURL`, on the
        # first URL or a redirect's), or a malformed or cut-off response.
        refused = _refused_connection(exc)
        if refused:
            return (
                f"Error: fetching {url} reached a non-public address when connecting, "
                f"which was refused. {refused}"
            )
        return f"Error: could not fetch {url}: {exc}"
    raw = raw[:max_fetch_bytes]

    charset = _CHARSET.search(content_type)
    try:
        body = raw.decode(charset.group(1) if charset else "utf-8", errors="replace")
    except LookupError:
        body = raw.decode("utf-8", errors="replace")

    if "html" in content_type.lower() or "<html" in body[:1000].lower():
        extractor = _TextExtractor()
        extractor.feed(body)
        text = extractor.text()
    else:
        text = body.strip()

    suffix = (
        f"\n\n[Truncated to {limit} characters. Raise max_chars for more.]"
        if len(text) > limit
        else ""
    )
    return f"# {url}\n" + text[:limit] + suffix


def web_search(
    query: str,
    max_results: int = 5,
    *,
    workspace: Workspace | None = None,
) -> str:
    """Search the web and return the top results as title/URL/snippet lines."""
    query = (query or "").strip()
    if not query:
        return "Error: query must not be empty."
    try:
        count = int(max_results) if max_results else 5
    except (TypeError, ValueError):
        count = 5
    count = max(1, min(count, setting("web.max_search_results", _MAX_SEARCH_RESULTS)))

    search_url = "https://duckduckgo.com/html/?q=" + urllib.parse.quote(query)
    refusal = _refuse_non_public_url(search_url)
    if refusal:
        return refusal

    request = urllib.request.Request(
        search_url,
        headers={
            "User-Agent": setting("web.user_agent", _USER_AGENT),
            "Accept": "text/html",
        },
    )
    try:
        with _guarded_opener().open(
            request, timeout=setting("web.request_timeout_seconds", _REQUEST_TIMEOUT)
        ) as response:
            body = response.read(setting("web.max_fetch_bytes", _MAX_FETCH_BYTES)).decode(
                "utf-8", errors="replace"
            )
    except BlockedRedirectError as exc:
        return (
            "Error: the search backend redirected to a non-public address, "
            f"which was refused. {exc.blocked_reason}"
        )
    except urllib.error.HTTPError as exc:
        return f"Error: search backend returned HTTP {exc.code}"
    except (urllib.error.URLError, OSError, ValueError, http.client.HTTPException) as exc:
        refused = _refused_connection(exc)
        if refused:
            return (
                "Error: the search backend reached a non-public address when "
                f"connecting, which was refused. {refused}"
            )
        return f"Error: could not reach search backend: {exc}"

    results = _parse_results(body, count)
    if not results:
        return f"No results for '{query}'."
    lines = [f"Search results for '{query}':"]
    for position, (title, href, snippet) in enumerate(results, start=1):
        lines.append(f"{position}. {title}\n   {href}\n   {snippet}".rstrip())
    return "\n".join(lines)


def _parse_results(html: str, max_results: int) -> list[tuple[str, str, str]]:
    results: list[tuple[str, str, str]] = []
    for block in _DUCKDUCKGO_RESULT.finditer(html):
        href = block.group(1)
        title = _TAG.sub("", block.group(2)).strip()
        snippet = _TAG.sub("", block.group(3) or "").strip()
        if not title or not href:
            continue
        results.append((title, href, snippet))
        if len(results) >= max_results:
            break
    return results
