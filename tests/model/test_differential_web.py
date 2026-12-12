"""Differential tests for the Web cluster's mirrors (`spec/AutoSEModel/Web/`).

DR-023: `_refuse_non_public_url`, the guarded redirect chain behind `fetch_url` and
`web_search`, and the structure facts the Lean model holds about them. No real network is
used: `socket.getaddrinfo` answers from a table indexed by lookup number, and
`socket.create_connection` serves canned HTTP responses from fake sockets, so urllib's own
redirect handling runs for real against them.

DR-063.c6: a property test of the label pipeline the Lean theorem covers, on full Unicode (the
model is ASCII).
"""

from __future__ import annotations

import ast
import io
import ipaddress
import socket
import ssl
import urllib.parse
from pathlib import Path
from unittest import mock

import pytest

try:
    from hypothesis import HealthCheck, given, settings
    from hypothesis import strategies as st
except ImportError:  # pragma: no cover
    pytest.skip("Hypothesis is not installed", allow_module_level=True)

from .conftest import mirrors

ROOT = Path(__file__).resolve().parents[2]
from logic import followups  # noqa: E402
from logic.common.tools import web  # noqa: E402


@pytest.fixture(autouse=True)
def no_ambient_proxy(monkeypatch):
    """A proxy in the shell would take these requests; the model is of direct ones."""
    for name in ("http_proxy", "HTTP_PROXY", "https_proxy", "HTTPS_PROXY", "all_proxy",
                 "ALL_PROXY", "no_proxy", "NO_PROXY"):
        monkeypatch.delenv(name, raising=False)


FAST = settings(max_examples=150, deadline=None, suppress_health_check=[HealthCheck.too_slow])

#: Address pool: index -> what getaddrinfo returns. The last one does not parse.
ADDRESSES = ["93.184.216.34", "8.8.8.8", "127.0.0.1", "10.0.0.7", "169.254.169.254", "not-an-ip"]


def _addr(i: int) -> list[object]:
    text = ADDRESSES[i]
    try:
        ip = ipaddress.ip_address(text)
    except ValueError:
        return [i, False, False]
    return [i, True, web._is_public(ip)]


class _FakeSock:
    def __init__(self, data: bytes) -> None:
        self._data = data

    def sendall(self, _data: bytes) -> None:
        pass

    def makefile(self, _mode: str) -> io.BytesIO:
        return io.BytesIO(self._data)

    def setsockopt(self, *_args: object) -> None:
        pass

    def settimeout(self, _t: object) -> None:
        pass

    def close(self) -> None:
        pass


def _http(resp: list[object]) -> bytes:
    if resp[0] == "page":
        return b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok"
    if resp[0] == "redirect":
        return f"HTTP/1.1 302 Found\r\nLocation: {resp[1]}\r\nContent-Length: 0\r\n\r\n".encode()
    return f"HTTP/1.1 {resp[1]} Nope\r\nContent-Length: 0\r\n\r\n".encode()


class FakeNet:
    """getaddrinfo answers by lookup number; connections served by address."""

    def __init__(self, answers: list[list[int] | None], serve: dict[int, list[object]]) -> None:
        self.answers = answers
        self.serve = serve
        self.lookups = 0
        self.connects: list[int] = []

    def getaddrinfo(self, host, port, *_a, **_k):
        t = self.lookups
        self.lookups += 1
        answer = self.answers[t] if t < len(self.answers) else None
        if answer is None:
            raise socket.gaierror(-2, "nope")
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", (ADDRESSES[i], port or 0)) for i in answer]

    def create_connection(self, address, *_a, **_k):
        # The checked connection hands over an IP literal from the answer it checked; the real
        # resolver does not ask DNS for one, so neither does this fake.
        if address[0] in ADDRESSES:
            index = ADDRESSES.index(address[0])
        else:
            infos = self.getaddrinfo(*address)
            if not infos:
                raise OSError("getaddrinfo returns an empty list")
            index = ADDRESSES.index(infos[0][4][0])
        self.connects.append(index)
        resp = self.serve.get(index, ["down"])
        if resp[0] == "down":
            raise ConnectionRefusedError("refused")
        return _FakeSock(_http(resp))

    def patch(self):
        stack = mock.patch.multiple(socket, getaddrinfo=self.getaddrinfo,
                                    create_connection=self.create_connection)
        return stack


def _refusal(msg: str) -> list[object]:
    if msg.startswith("Error: only absolute"):
        return ["not_http"]
    prefix = "Error: could not resolve host '"
    if msg.startswith(prefix):
        return ["unresolved", msg[len(prefix): msg.rindex("': ")]]
    if msg.startswith("Error: '"):
        return ["non_public", msg[len("Error: '"): msg.index("' resolves to a non-public address (")]]
    raise AssertionError(msg)


def _classify(msg: str, tool: str) -> list[object]:
    blocked = ("redirected to a non-public address, which was refused. ")
    if blocked in msg:
        return ["blocked", _refusal("Error: " + msg.split(blocked, 1)[1])]
    refused = "reached a non-public address when connecting, which was refused. "
    if refused in msg:
        return ["connect_refused", _refusal("Error: " + msg.split(refused, 1)[1])]
    if tool == "fetch":
        if msg.startswith("Error: HTTP "):
            return ["http", int(msg.split()[2])]
        if msg.startswith("Error: could not fetch"):
            return ["unreachable"]
        if msg.startswith("# "):
            return ["page"]
    else:
        if msg == "Error: query must not be empty.":
            return ["empty_query"]
        if msg.startswith("Error: search backend returned HTTP "):
            return ["http", int(msg.rsplit(" ", 1)[1])]
        if msg.startswith("Error: could not reach search backend"):
            return ["unreachable"]
        if msg.startswith("Search results") or msg.startswith("No results"):
            return ["page"]
    return ["refused", _refusal(msg)]


# -- _refuse_non_public_url ------------------------------------------------------------------

HOSTS = ["a.test", "B.test", "127.0.0.1", "x@y", "a.test@b.test", "", "[::1]", "h"]
schemes = st.sampled_from(["http://", "https://", "HTTP://", "HtTpS://", "ftp://", "http:/", "",
                           "https:", "httpx://", "http://http://"])
suffixes = st.sampled_from(["", "/", ":80/", "?q=1", "#f", "/a:b", ":x@127.0.0.1/", "%2e"])
pads = st.sampled_from(["", " ", "\t\n", "\x0b", "\x1c "])
built = st.builds(lambda p, s, h, x, q: p + s + h + x + q, pads, schemes, st.sampled_from(HOSTS),
                  suffixes, pads)
urls = st.one_of(built, st.text(alphabet=st.characters(min_codepoint=32, max_codepoint=126),
                                max_size=30))
answer = st.one_of(st.none(), st.lists(st.integers(0, len(ADDRESSES) - 1), max_size=3))
tables = st.dictionaries(st.sampled_from(HOSTS + ["a.test:80", "B.test"]), answer)


@mirrors("logic.common.tools.web._refuse_non_public_url")
@FAST
@given(urls, tables)
def test_refuse(model, url, table):
    def fake(host, _port, *_a, **_k):
        if host not in table or table[host] is None:
            raise socket.gaierror(-2, "nope")
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", (ADDRESSES[i], 0)) for i in table[host]]

    with mock.patch.object(socket, "getaddrinfo", fake):
        got = web._refuse_non_public_url(url)
    expected = None if got is None else _refusal(got)
    rows = [[h, None if a is None else [_addr(i) for i in a]] for h, a in table.items()]
    assert model("web_refuse", url=url, table=rows) == expected


# -- the guarded chain -----------------------------------------------------------------------

LOCATIONS = ["http://a.test/", "https://b.test/x", "http://c.test:8080/p?q", "ftp://d.test/",
             "http://127.0.0.1/latest/meta-data/", "http://e.test/1", "http://e.test/2",
             "https://f.test"]
resp = st.one_of(st.just(["page"]), st.just(["down"]),
                 st.tuples(st.just("redirect"), st.sampled_from(LOCATIONS)).map(list),
                 st.tuples(st.just("status"), st.sampled_from([403, 404, 500])).map(list))
answers = st.lists(st.one_of(st.none(), st.lists(st.integers(0, len(ADDRESSES) - 1),
                                                 min_size=1, max_size=2), st.just([])),
                   max_size=14)
serves = st.dictionaries(st.integers(0, len(ADDRESSES) - 1), resp)


def _run(net: FakeNet, call):
    with net.patch(), mock.patch.object(ssl.SSLContext, "wrap_socket",
                                        lambda self, sock, **_k: sock):
        return call()


def _world(ans, serve):
    return {
        "answers": [None if a is None else [_addr(i) for i in a] for a in ans],
        "serve": [[i, r] for i, r in serve.items()],
    }


@mirrors("logic.common.tools.web.fetch_url")
@mirrors("logic.common.tools.web._guarded_opener")
@mirrors("logic.common.tools.web._connect_checked")
@mirrors("logic.common.tools.web._public_addresses")
@mirrors("logic.common.tools.web._GuardedRedirectHandler.redirect_request")
@FAST
@given(st.sampled_from(LOCATIONS + ["HTTP://A.test/", " http://a.test/ "]), answers, serves)
def test_fetch_chain(model, url, ans, serve):
    net = FakeNet(ans, serve)
    got = _run(net, lambda: web.fetch_url(url))
    expected = model("web_fetch", url=url, **_world(ans, serve))
    assert expected == {"out": _classify(got, "fetch"), "connects": net.connects}


@mirrors("logic.common.tools.web.web_search")
@FAST
@given(st.sampled_from(["", "  ", "lean 4", "a/b?c#d", " x "]), answers, serves)
def test_search_chain(model, query, ans, serve):
    net = FakeNet(ans, serve)
    got = _run(net, lambda: web.web_search(query))
    quoted = urllib.parse.quote(query.strip())
    expected = model("web_search", query=query, quoted=quoted, **_world(ans, serve))
    assert expected == {"out": _classify(got, "search"), "connects": net.connects}


# -- structure facts (DR-023.c4) ---------------------------------------------------------------

def _source_facts():
    tree = ast.parse((ROOT / "src/logic/common/tools/web.py").read_text())
    funcs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    tools = []
    for name in ("fetch_url", "web_search"):
        openers = set()
        excepts: list[str] = []
        for node in ast.walk(funcs[name]):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) \
                    and node.func.attr == "open":
                target = node.func.value
                openers.add(target.func.id if isinstance(target, ast.Call) else ast.dump(target))
            if isinstance(node, ast.Try) and any(
                    isinstance(h.type, ast.Name) and h.type.id == "BlockedRedirectError"
                    for h in node.handlers):
                for h in node.handlers:
                    t = h.type.elts[0] if isinstance(h.type, ast.Tuple) else h.type
                    excepts.append(t.attr if isinstance(t, ast.Attribute) else t.id)
        assert len(openers) == 1, openers
        tools.append([name, openers.pop(), excepts])
    builder = funcs["_guarded_opener"]
    handlers = [a.id for n in ast.walk(builder) if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Attribute) and n.func.attr == "build_opener"
                for a in n.args]
    # Nothing else in the module opens a URL: no urlopen, no other opener.
    calls = {n.func.attr for n in ast.walk(tree) if isinstance(n, ast.Call)
             and isinstance(n.func, ast.Attribute)}
    assert "urlopen" not in calls
    return {"tools": tools, "handlers": handlers}


def test_structure_facts(model):
    assert model("web_facts") == _source_facts()


# -- DR-063.c6: no record number on a label ---------------------------------------------------

record_like = st.lists(st.one_of(st.sampled_from(["DR-", "DR-1", "DR-12", "xDR-3", " ", " ",
                                                  "-", "٣", "…", "_", "DR"]),
                                 st.text(max_size=4)), max_size=30).map("".join)


@FAST
@given(st.one_of(record_like, st.text(max_size=120)))
def test_label_has_no_record_number(text):
    label = followups._shorten(followups._without_record_numbers(text), followups._LABEL_CHARS)
    assert followups._RECORD_NUMBER.search(label) is None
