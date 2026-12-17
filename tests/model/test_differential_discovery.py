"""Differential tests for `DetectedRuntime` (`src/logic/inference/discovery.py`) against
`AutoSE.Providers.Config.Runtime`."""

from __future__ import annotations

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.errors import ConfigurationError  # noqa: E402
from logic.inference.catalog import ModelInfo  # noqa: E402
from logic.inference.discovery import DetectedRuntime  # noqa: E402
from tests.model.conftest import mirrors  # noqa: E402

NAMES = st.sampled_from(["qwen3:8b", "llama3", "a", "b", "c"])


@mirrors("logic.inference.discovery.DetectedRuntime.has_models")
@mirrors("logic.inference.discovery.DetectedRuntime.usable")
@mirrors("logic.inference.discovery.DetectedRuntime.model")
@mirrors("logic.inference.discovery.DetectedRuntime.settings")
@mirrors("logic.inference.discovery.DetectedRuntime.summary")
@settings(max_examples=300, deadline=None)
@given(provider=st.sampled_from(["ollama", "lmstudio"]),
       base_url=st.sampled_from(["http://localhost:11434", "", " http://h:1/ ", "  "]), reachable=st.booleans(),
       models=st.lists(st.tuples(NAMES, st.one_of(st.none(), st.integers(1, 131072))), max_size=5),
       ask=st.one_of(st.just(""), NAMES))
def test_detected_runtime(model, provider, base_url, reachable, models, ask):
    runtime = DetectedRuntime(provider=provider, base_url=base_url, reachable=reachable,
                              models=tuple(ModelInfo(name=n, context_length=c) for n, c in models))
    try:
        chosen = runtime.settings(ask)
        made = [chosen.base_url, chosen.model, chosen.provider, chosen.context_limit]
    except ConfigurationError as exc:
        made = {"error": str(exc)}
    found = runtime.model(ask)
    assert model("discovery_runtime", provider=provider, base_url=base_url, reachable=reachable,
                 models=[list(m) for m in models], ask=ask) == {
        "has_models": runtime.has_models, "usable": runtime.usable,
        "model": [found.name, found.context_length] if found else None,
        "settings": made,
        "summary": runtime.summary(),
    }
