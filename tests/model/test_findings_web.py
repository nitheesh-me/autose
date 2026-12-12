"""Regression tests for the divergences the Web cluster's Lean model found.

Each asserts what the Decision Record says. One that still fails is a strict xfail: a fix turns
it into an unexpected pass, which fails the suite until the marker is removed. The matching
Lean theorem is named in each docstring. No real network: DNS and connections are faked at the
socket layer, and urllib's redirect handling runs for real on top.
"""

from __future__ import annotations

import io
import socket
from unittest import mock

import pytest

from logic.common.tools import web


@pytest.fixture(autouse=True)
def no_ambient_proxy(monkeypatch):
    """A proxy in the shell would take these requests; the repros are about direct ones."""
    for name in ("http_proxy", "HTTP_PROXY", "https_proxy", "HTTPS_PROXY", "all_proxy",
                 "ALL_PROXY", "no_proxy", "NO_PROXY"):
        monkeypatch.delenv(name, raising=False)


#: Where each finding is reported (an issue, or a private security advisory).
REPORTS = {1: 'GHSA-p87p-2c7r-f56j'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Web-{n} ({REPORTS.get(n, 'not filed')})")


class _Sock:
    def __init__(self, data: bytes) -> None:
        self._data = data

    def sendall(self, _data: bytes) -> None:
        pass

    def makefile(self, _mode: str) -> io.BytesIO:
        return io.BytesIO(self._data)

    def setsockopt(self, *_args: object) -> None:
        pass

    def close(self) -> None:
        pass


def _net(dns: dict[str, list[str]], pages: dict[str, bytes]):
    """`dns[host]` is the answer to each lookup in turn (the last repeats)."""
    asked: dict[str, int] = {}
    connected: list[str] = []

    def getaddrinfo(host, port, *_a, **_k):
        if host not in dns:
            raise socket.gaierror(-2, "Name or service not known")
        n = asked.get(host, 0)
        asked[host] = n + 1
        address = dns[host][min(n, len(dns[host]) - 1)]
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", (address, port or 0))]

    def create_connection(address, *_a, **_k):
        # An IP literal is not looked up, as the real resolver does not ask DNS for one.
        host = address[0]
        ip = host if host[:1].isdigit() else getaddrinfo(*address)[0][4][0]
        connected.append(ip)
        return _Sock(pages[ip])

    patch = mock.patch.multiple(socket, getaddrinfo=getaddrinfo,
                                create_connection=create_connection)
    return patch, connected


def _redirect(location: str) -> bytes:
    return f"HTTP/1.1 302 Found\r\nLocation: {location}\r\nContent-Length: 0\r\n\r\n".encode()


SECRET = b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 6\r\n\r\nSECRET"


def test_redirect_to_a_rebinding_host_does_not_reach_loopback():
    """DR-023.c6, fixed by GHSA-p87p-2c7r-f56j — `AutoSE.Web.Fetch.public_url_cannot_reach_private`
    (DNS rebinding; the old witness is `public_url_reaches_private_before`)."""
    patch, connected = _net(
        {"pub.test": ["93.184.216.34"], "rebind.test": ["93.184.216.35", "127.0.0.1"]},
        {"93.184.216.34": _redirect("http://rebind.test/latest/meta-data/"), "127.0.0.1": SECRET},
    )
    with patch:
        result = web.fetch_url("http://pub.test/")
    assert "127.0.0.1" not in connected
    assert "SECRET" not in result


def test_redirect_to_a_percent_encoded_host_does_not_reach_loopback():
    """DR-023.c6, fixed by GHSA-p87p-2c7r-f56j — `AutoSE.Web.Fetch.unquoted_host_refused` (urllib
    unquotes the host, the guard does not; the connection checks the host urllib reads)."""
    patch, connected = _net(
        {"pub.test": ["93.184.216.34"], "a%2epriv.evil.test": ["93.184.216.36"],
         "a.priv.evil.test": ["127.0.0.1"]},
        {"93.184.216.34": _redirect("http://a%2epriv.evil.test/x"), "127.0.0.1": SECRET},
    )
    with patch:
        result = web.fetch_url("http://pub.test/")
    assert "127.0.0.1" not in connected
    assert "SECRET" not in result
