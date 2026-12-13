"""Differential tests for `InferenceSettings` (`src/logic/inference/settings.py`) against
`AutoSE.Providers.Config.InferenceSettings`."""

from __future__ import annotations

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.errors import ConfigurationError  # noqa: E402
from logic.inference.settings import InferenceSettings  # noqa: E402
from tests.model.conftest import mirrors  # noqa: E402

URLS = st.sampled_from(["http://localhost:11434/v1", " http://h:1/ ", "http://h//", "", "  "])
TEXT = st.sampled_from(["", " m ", "qwen3:8b", "  "])


def _py(make):
    try:
        s = make()
    except ConfigurationError as exc:
        return {"error": str(exc)}
    return {"base_url": s.base_url, "model": s.model, "api_key": s.api_key,
            "provider": s.provider, "context_limit": s.context_limit}


@mirrors("logic.inference.settings.InferenceSettings.__post_init__")
@mirrors("logic.inference.settings.InferenceSettings.require_model")
@mirrors("logic.inference.settings.InferenceSettings.with_model")
@mirrors("logic.inference.settings.InferenceSettings.with_context_limit")
@settings(max_examples=300, deadline=None)
@given(base_url=URLS, model_=TEXT, provider=st.sampled_from(["", "vllm", " lm-studio "]),
       api_key=st.sampled_from(["", "k"]), limit=st.one_of(st.none(), st.integers(1, 9)),
       new_model=TEXT, new_limit=st.one_of(st.none(), st.integers(1, 9)))
def test_inference_settings(model, base_url, model_, provider, api_key, limit, new_model, new_limit):
    args = {"base_url": base_url, "model": model_, "provider": provider, "api_key": api_key,
            "context_limit": limit}
    made = _py(lambda: InferenceSettings(**args))
    lean = model("settings_ops", **args, new_model=new_model, new_limit=new_limit)
    assert lean["init"] == made
    if "error" in made:
        return
    s = InferenceSettings(**args)
    assert lean["require"] == _py(s.require_model)
    assert lean["with_model"] == _py(lambda: s.with_model(new_model))
    assert lean["with_limit"] == _py(lambda: s.with_context_limit(new_limit))


ADDRESSES = st.sampled_from(["", "http://a:1/v1", "HTTP://A:1/v1/", "http://a:1/V1", "http://b:1",
                             "http://[::1]/v1", "http://[::1/v1", "http://::1]/v1"])


@mirrors("logic.inference.settings.same_address")
@settings(max_examples=200, deadline=None)
@given(left=ADDRESSES, right=ADDRESSES)
def test_same_address(model, left, right):
    from logic.inference.settings import same_address

    assert model("settings_same_address", left=left, right=right) == same_address(left, right)
