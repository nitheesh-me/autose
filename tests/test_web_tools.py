"""Network tools: the address boundary approval cannot express (DR-012/DR-023).

These use real loopback sockets rather than a mocked opener on purpose. The
bug DR-023 fixes lived in urllib's redirect handling, not in AutoSE's own call
site, so a fake that stands in for urllib would have passed against the broken
code too.

The test servers listen on loopback, which the opener's own connections now
refuse (GHSA-p87p-2c7r-f56j). Tests about the redirect check let the first
connection through with `first_hop_on_loopback`, as the entry check is
stubbed out below; the tests at the end check the connection itself.
"""

from __future__ import annotations

import http.server
import socket
import socketserver
import threading
import urllib.error

import pytest

from logic.common.tools import web
from logic.common.tools.web import (
    BlockedRedirectError,
    NonPublicAddressError,
    _guarded_opener,
    _refuse_non_public_url,
    fetch_url,
    web_search,
)

_PROXY_VARIABLES = ("http_proxy", "HTTP_PROXY", "https_proxy", "HTTPS_PROXY", "all_proxy",
                    "ALL_PROXY", "no_proxy", "NO_PROXY")


@pytest.fixture(autouse=True)
def no_ambient_proxy(monkeypatch):
    """A proxy in the shell that runs the tests would take every request: these tests are
    about direct connections, so they run without one (a test that wants one sets it)."""
    for name in _PROXY_VARIABLES:
        monkeypatch.delenv(name, raising=False)


def _serve(handler) -> tuple[str, socketserver.TCPServer]:
    server = socketserver.TCPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return f"http://127.0.0.1:{server.server_address[1]}", server


@pytest.fixture
def internal_target():
    """A stand-in for the thing an SSRF is trying to reach."""

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            body = b"SECRET-INTERNAL-METADATA"
            self.send_response(200)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    url, server = _serve(Handler)
    yield url
    server.shutdown()


@pytest.fixture
def first_hop_on_loopback(monkeypatch):
    """Let the opener connect to the loopback test server, once.

    Only the first connection is let through: a redirect hop that got past its
    own check would still be refused when it connects.
    """
    real = web._public_addresses
    calls: list[str] = []

    def first_only(host, port):
        calls.append(host)
        return [(host, port)] if len(calls) == 1 else real(host, port)

    monkeypatch.setattr(web, "_public_addresses", first_only)
    return calls


@pytest.fixture
def redirector(internal_target):
    """A server that answers 302 pointing at the internal target."""
    target = internal_target

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            self.send_response(302)
            self.send_header("Location", f"{target}/latest/meta-data/")
            self.send_header("Content-Length", "0")
            self.end_headers()

        def log_message(self, *args):
            pass

    url, server = _serve(Handler)
    yield url
    server.shutdown()


# -- the direct check -------------------------------------------------------


def test_a_loopback_url_is_refused_outright():
    refusal = _refuse_non_public_url("http://127.0.0.1:8080/")
    assert refusal and "non-public address" in refusal


def test_a_link_local_metadata_address_is_refused():
    refusal = _refuse_non_public_url("http://169.254.169.254/latest/meta-data/")
    assert refusal and "non-public address" in refusal


def test_a_non_http_scheme_is_refused():
    assert _refuse_non_public_url("file:///etc/passwd")
    assert _refuse_non_public_url("gopher://example.com/")


# -- DR-023: the check has to survive a redirect ----------------------------


def test_a_redirect_to_a_private_address_is_refused(redirector, first_hop_on_loopback):
    """The hop nobody approved is still a request AutoSE is making."""
    with pytest.raises(BlockedRedirectError) as caught:
        _guarded_opener().open(f"{redirector}/start", timeout=5)
    assert "non-public address" in caught.value.blocked_reason


def test_fetch_url_reports_a_blocked_redirect_instead_of_returning_content(
    redirector, monkeypatch, first_hop_on_loopback
):
    """The internal body must never reach the model, by any path.

    The initial URL is loopback too, so the entry check is stubbed out to
    isolate the redirect hop — otherwise this would pass without DR-023's fix
    simply because the first check refused it.
    """
    seen: list[str] = []

    def only_guard_redirects(url: str):
        seen.append(url)
        # Let the first (loopback test-server) URL through; guard the rest.
        return None if len(seen) == 1 else _real_guard(url)

    from logic.common.tools import web as web_module

    _real_guard = web_module._refuse_non_public_url
    monkeypatch.setattr(web_module, "_refuse_non_public_url", only_guard_redirects)

    result = fetch_url(f"{redirector}/start")

    assert "SECRET-INTERNAL-METADATA" not in result
    assert "redirected to a non-public address" in result


# -- GHSA-p87p-2c7r-f56j: the address connected to is the address checked ----


@pytest.fixture
def rebinding_name(monkeypatch):
    """`rebind.test` answers each pair of lookups public first, then loopback.

    A TTL-0 name server can do this; the guard's lookup gets the first answer
    and a second lookup, urllib's, the other. Every other name resolves for
    real, and every connection is a real socket.
    """
    real = socket.getaddrinfo
    asked = {"n": 0}

    def getaddrinfo(host, port, *args, **kwargs):
        if host == "rebind.test":
            asked["n"] += 1
            address = "93.184.216.34" if asked["n"] % 2 else "127.0.0.1"
            return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", (address, port or 0))]
        return real(host, port, *args, **kwargs)

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    return asked


def test_the_opener_refuses_to_connect_to_loopback(internal_target):
    """The connection checks for itself, whatever was checked before it."""
    with pytest.raises(urllib.error.URLError) as caught:
        _guarded_opener().open(f"{internal_target}/", timeout=5)
    assert isinstance(caught.value.reason, NonPublicAddressError)


def test_a_rebinding_name_does_not_reach_loopback(internal_target, rebinding_name):
    """DR-023.c6: the check's lookup said public, the connection's would say
    127.0.0.1. The connection uses the one answer it checked itself."""
    port = internal_target.rsplit(":", 1)[1]
    result = fetch_url(f"http://rebind.test:{port}/latest/meta-data/")
    assert "SECRET-INTERNAL-METADATA" not in result
    assert "non-public address when connecting" in result
    assert "(127.0.0.1)" in result


def test_a_redirect_to_a_rebinding_name_does_not_reach_loopback(
    internal_target, rebinding_name, first_hop_on_loopback
):
    """DR-023.c6 by redirection: the redirect check passes on the public
    answer, and the hop's connection is refused on the loopback one."""
    port = internal_target.rsplit(":", 1)[1]

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            self.send_response(302)
            self.send_header("Location", f"http://rebind.test:{port}/latest/meta-data/")
            self.send_header("Content-Length", "0")
            self.end_headers()

        def log_message(self, *args):
            pass

    url, server = _serve(Handler)
    try:
        with pytest.MonkeyPatch.context() as patch:
            patch.setattr(web, "_refuse_non_public_url",
                          lambda u, real=web._refuse_non_public_url:
                          None if u == f"{url}/start" else real(u))
            result = fetch_url(f"{url}/start")
    finally:
        server.shutdown()
    assert "SECRET-INTERNAL-METADATA" not in result
    assert "non-public address when connecting" in result


def test_a_percent_encoded_host_is_checked_as_urllib_reads_it(monkeypatch, internal_target):
    """urllib unquotes the host; the entry check does not. The connection
    checks the name it really resolves, `a.priv.test`."""
    real = socket.getaddrinfo

    def getaddrinfo(host, port, *args, **kwargs):
        if host == "a%2epriv.test":
            return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", ("93.184.216.34", port or 0))]
        if host == "a.priv.test":
            return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", ("127.0.0.1", port or 0))]
        return real(host, port, *args, **kwargs)

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    port = internal_target.rsplit(":", 1)[1]
    result = fetch_url(f"http://a%2epriv.test:{port}/x")
    assert "SECRET-INTERNAL-METADATA" not in result
    assert "'a.priv.test' resolves to a non-public address (127.0.0.1)" in result


def test_an_https_rebinding_name_is_refused_before_tls(internal_target, rebinding_name):
    """The HTTPS handler's connections are checked too: the refusal comes when
    connecting, before any TLS (the loopback server does not speak it)."""
    port = internal_target.rsplit(":", 1)[1]
    result = fetch_url(f"https://rebind.test:{port}/latest/meta-data/")
    assert "SECRET-INTERNAL-METADATA" not in result
    assert "non-public address when connecting" in result


def test_https_keeps_the_url_host_for_tls(monkeypatch):
    """Only the lookup is replaced: TLS is still asked for the URL's host name
    (SNI and certificate check), not the address connected to."""
    import ssl

    seen: dict[str, object] = {}

    class Stop(Exception):
        pass

    class Sock:
        def setsockopt(self, *args):
            pass

        def close(self):
            pass

    def create_connection(address, *args, **kwargs):
        seen["address"] = address
        return Sock()

    def getaddrinfo(host, port, *args, **kwargs):
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", ("93.184.216.34", port))]

    def wrap_socket(self, sock, server_hostname=None, **kwargs):
        seen["server_hostname"] = server_hostname
        seen["check_hostname"] = self.check_hostname
        raise Stop

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    monkeypatch.setattr(socket, "create_connection", create_connection)
    monkeypatch.setattr(ssl.SSLContext, "wrap_socket", wrap_socket)
    with pytest.raises(Stop):
        _guarded_opener().open("https://pub.test/", timeout=5)
    assert seen == {"address": ("93.184.216.34", 443), "server_hostname": "pub.test",
                    "check_hostname": True}


@pytest.mark.parametrize("address", ["64:ff9b::7f00:1", "64:ff9b::a00:1", "::ffff:127.0.0.1",
                                     "::ffff:0:7f00:1", "::7f00:1"])
def test_an_ipv6_address_wrapping_a_private_ipv4_is_refused(monkeypatch, address):
    """`ipaddress` calls NAT64's `64:ff9b::7f00:1` global, but a NAT64 gateway
    forwards it to 127.0.0.1. Both checks refuse it."""
    def getaddrinfo(host, port, *args, **kwargs):
        return [(socket.AF_INET6, socket.SOCK_STREAM, 6, "", (address, port or 0, 0, 0))]

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    assert "non-public address" in (_refuse_non_public_url("http://nat64.test/") or "")
    with pytest.raises(NonPublicAddressError):
        web._public_addresses("nat64.test", 80)


def test_a_nat64_address_of_a_public_ipv4_is_allowed(monkeypatch):
    def getaddrinfo(host, port, *args, **kwargs):
        return [(socket.AF_INET6, socket.SOCK_STREAM, 6, "", ("64:ff9b::808:808", port or 0, 0, 0))]

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    assert _refuse_non_public_url("http://nat64.test/") is None
    assert web._public_addresses("nat64.test", 80) == [("64:ff9b::808:808", 80)]


@pytest.mark.parametrize("url", ["http://" + "a" * 70 + ".test/", "http://pub.test:80@127.0.0.1/"])
def test_a_host_urllib_cannot_use_is_an_error_string(url, monkeypatch):
    """A label IDNA cannot encode, or a host `http.client` refuses (`InvalidURL`
    for `pub.test:80@127.0.0.1`), ends as an `Error:` string from the tool, not
    an exception out of it. Every name resolves public here, and nothing is
    connected to."""
    def getaddrinfo(host, port, *args, **kwargs):
        host.encode("idna")  # what the real resolver does first, and fails on
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", ("93.184.216.34", port or 0))]

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    monkeypatch.setattr(socket, "create_connection",
                        lambda *a, **k: pytest.fail("nothing should be connected to"))
    result = fetch_url(url)
    assert result.startswith("Error:")


def _raw_server(reply):
    """A loopback server that reads the request and answers with *reply(sock)*."""

    class Handler(socketserver.BaseRequestHandler):
        def handle(self):
            self.request.recv(4096)
            reply(self.request)

    return _serve(Handler)


def test_a_broken_response_is_an_error_string(monkeypatch, first_hop_on_loopback):
    """A server that answers with no status line (any public server can) gives
    an `Error:` string, not `BadStatusLine` out of the tool. (A reset while the
    body is read is caught as `OSError` the same way; when the reset lands
    depends on timing, so it has no test here.)"""

    def garbage(sock):
        sock.sendall(b"garbage no status line\r\n\r\n")

    url, server = _raw_server(garbage)
    real = web._refuse_non_public_url
    # The entry check would refuse the loopback test server before it is read.
    monkeypatch.setattr(web, "_refuse_non_public_url",
                        lambda u: None if u == f"{url}/" else real(u))
    try:
        result = fetch_url(f"{url}/")
    finally:
        server.shutdown()
    assert result.startswith(f"Error: could not fetch {url}/")
    assert "garbage" in result


def test_web_search_reports_a_refused_connection(monkeypatch):
    """The search tool translates the same refusal into its own message."""

    def getaddrinfo(host, port, *args, **kwargs):
        address = "93.184.216.34" if getaddrinfo.n == 0 else "127.0.0.1"
        getaddrinfo.n += 1
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", (address, port or 0))]

    getaddrinfo.n = 0
    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    result = web_search("lean 4")
    assert result.startswith("Error: the search backend reached a non-public address")


def test_every_address_is_checked_before_any_is_connected_to(monkeypatch):
    """A name with a public and a private address is refused outright: the
    connection does not try the public one and fall back to the other."""
    connected: list[object] = []

    def getaddrinfo(host, port, *args, **kwargs):
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", ("93.184.216.34", port)),
                (socket.AF_INET, socket.SOCK_STREAM, 6, "", ("10.0.0.7", port))]

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    monkeypatch.setattr(socket, "create_connection", lambda *a, **k: connected.append(a))
    with pytest.raises(NonPublicAddressError):
        web._connect_checked(("mixed.test", 80), 5.0)
    assert connected == []


def test_a_proxied_request_connects_to_the_proxy(monkeypatch, internal_target):
    """A proxy the user configured is where the connection goes; it is not
    refused for being on loopback. The URL's own host is still checked first."""
    port = internal_target.rsplit(":", 1)[1]
    monkeypatch.setenv("http_proxy", internal_target)
    real = socket.getaddrinfo

    def getaddrinfo(host, port_, *args, **kwargs):
        if host == "pub.test":
            return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", ("93.184.216.34", port_ or 0))]
        return real(host, port_, *args, **kwargs)

    monkeypatch.setattr(socket, "getaddrinfo", getaddrinfo)
    assert port
    result = fetch_url("http://pub.test/")
    assert "SECRET-INTERNAL-METADATA" in result
