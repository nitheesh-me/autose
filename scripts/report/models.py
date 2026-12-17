"""Optional local models through Ollama, every answer cached by the hash of its input.

    embeddinggemma-2  768-d text embeddings (`/api/embed`), kept at 256 dimensions
                      (Matryoshka truncation, re-normalised) to keep the cache small
    d3                a decision model that scores the options it is given

With models off (the default) nothing is called; answers already in the cache are still
used, so a run is a pure function of its inputs and the cache. What a model produced is
always shown as a suggestion, never as fact.
"""

from __future__ import annotations

import hashlib
import json
import math
import subprocess
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

OLLAMA = "http://localhost:11434"
EMBED_MODEL = "embeddinggemma-2"
DECIDE_MODEL = "d3"
DIMS = 256


def _key(*parts: str) -> str:
    return hashlib.sha256("\x1f".join(parts).encode("utf-8")).hexdigest()[:32]


class Models:
    def __init__(self, cache: Path, enabled: bool) -> None:
        self.path = cache
        self.enabled = enabled
        self.calls = 0
        self.hits = 0
        self.failed: str | None = None
        raw: Any = None
        if cache.exists():
            try:
                raw = json.loads(cache.read_text(encoding="utf-8"))
            except ValueError:
                raw = None
        self.data: dict[str, Any] = raw if isinstance(raw, dict) else {}
        self.data.setdefault("embed", {})
        self.data.setdefault("decide", {})
        self.dirty = False

    # -- embeddings -----------------------------------------------------------------------

    def embed(self, texts: list[str], prefix: str) -> list[list[float] | None]:
        """One vector per text (None where it is neither cached nor computable)."""
        store: dict[str, list[float]] = self.data["embed"]
        keys = [_key(EMBED_MODEL, prefix, t) for t in texts]
        todo = [i for i, k in enumerate(keys) if k not in store]
        self.hits += len(texts) - len(todo)
        if todo and self.enabled and not self.failed:
            for start in range(0, len(todo), 32):
                batch = todo[start:start + 32]
                vectors = self._embed_call([prefix + texts[i] for i in batch])
                if vectors is None:
                    break
                for i, v in zip(batch, vectors, strict=True):
                    store[keys[i]] = _truncate(v)
                self.dirty = True
        return [store.get(k) for k in keys]

    def _embed_call(self, texts: list[str]) -> list[list[float]] | None:
        body = json.dumps({"model": EMBED_MODEL, "input": texts}).encode()
        req = urllib.request.Request(f"{OLLAMA}/api/embed", data=body,  # noqa: S310
                                     headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=300) as resp:  # noqa: S310 - localhost
                self.calls += 1
                return list(json.load(resp)["embeddings"])
        except (OSError, urllib.error.URLError, ValueError, KeyError) as exc:
            self.failed = f"{EMBED_MODEL}: {exc}"
            return None

    # -- decisions ------------------------------------------------------------------------

    def decide(self, text: str, ask: str, choices: dict[str, str] | None = None
               ) -> dict[str, Any] | None:
        """d3's answer: {"choice": label, "probabilities": {label: p}} for a choice, or
        {"yes": p} for a yes/no question. None when not cached and not computable."""
        store: dict[str, Any] = self.data["decide"]
        key = _key(DECIDE_MODEL, text, ask, json.dumps(choices or {}, sort_keys=True))
        if key in store:
            self.hits += 1
            return dict(store[key])
        if not self.enabled or self.failed:
            return None
        cmd = ["ollama", "run", DECIDE_MODEL, text, "--ask", ask]
        for label, desc in (choices or {}).items():
            cmd += ["--choice", f"{label}={desc}"]
        cmd += ["--format", "json"]
        try:
            out = subprocess.run(cmd, capture_output=True, text=True, check=True,  # noqa: S603
                                 stdin=subprocess.DEVNULL, timeout=300).stdout
            answer = json.loads(out)["answers"]["q1"]
        except (OSError, subprocess.SubprocessError, ValueError, KeyError) as exc:
            self.failed = f"{DECIDE_MODEL}: {exc}"
            return None
        self.calls += 1
        probs = {k: round(float(v), 4) for k, v in (answer.get("probabilities") or {}).items()}
        result: dict[str, Any] = {"choice": answer.get("choice"), "probabilities": probs}
        if not choices:
            result = {"yes": probs.get("yes", 1.0 if answer.get("choice") == "yes" else 0.0)}
        store[key] = result
        self.dirty = True
        return dict(result)

    def save(self) -> None:
        if not self.dirty:
            return
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text(json.dumps(self.data, sort_keys=True), encoding="utf-8")
        self.dirty = False


def _truncate(v: list[float]) -> list[float]:
    head = v[:DIMS]
    norm = math.sqrt(sum(x * x for x in head)) or 1.0
    return [round(x / norm, 5) for x in head]


def cosine(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b, strict=False))
