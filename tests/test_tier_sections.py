"""#35 (DR-003): the per-tier tuning sections, the classifier's prose hints and spark's round
cap come from `TIERS`, and give the shipped tiers exactly what they had before.

The "before" side of each comparison is the code as it was on `verified-se` before #35, kept
here verbatim in reduced form: one named `Tuning` field per tier, read by name.
"""

from __future__ import annotations

import copy
import dataclasses
import pickle
import re

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from logic.classifier import _TEXT_HINTS, TaskClassifier
from logic.common.events import RecordingEventSink
from logic.common.workspace import Workspace
from logic.errors import ConfigurationError
from logic.limits import count_limit
from logic.tiers import TIERS
from logic.tuning import TierBounds, Tuning, _merged
from logic.workflows import WorkflowRequest
from logic.workflows.spark import SparkWorkflow
from logic.workflows.staged import WorkflowBounds, _bounds_from_tuning
from tests.support.fakes import RecordingApprovalGate, ScriptedChatModel

SHIPPED = ("spark", "craft", "forge")

# -- before #35 ------------------------------------------------------------------------------

#: `classifier._TEXT_HINTS` before #35.
OLD_TEXT_HINTS: tuple[tuple[str, str], ...] = (
    (r"\bforge\b", "forge"),
    (r"\bcraft\b", "craft"),
    (r"\bspark\b", "spark"),
    (r"\barchitect\w*\b", "forge"),
    (r"\bredesign\b|\brefactor\b|\brestructure\b", "forge"),
    (r"\bimplement\b|\bfeature\b|\bbug\b", "craft"),
    (r"\btrivial\b|\bsimple question\b|\bone[- ]line\b", "spark"),
)


def _old_scan(text: str) -> str | None:
    lowered = text.lower()
    for pattern, tier in OLD_TEXT_HINTS:
        if re.search(pattern, lowered):
            return tier
    return None


def _old_tier_sections(doc: dict) -> dict[str, TierBounds]:
    """`Tuning.from_mapping`'s `spark=`, `craft=`, `forge=` arguments before #35."""
    defaults = TierBounds()
    return {
        "spark": _merged(defaults, doc.get("spark"), "tuning.spark"),
        "craft": _merged(defaults, doc.get("craft"), "tuning.craft"),
        "forge": _merged(defaults, doc.get("forge"), "tuning.forge"),
    }


def _old_bounds_from_tuning(section: TierBounds) -> WorkflowBounds:
    """`_bounds_from_tuning` before #35, given what `getattr(tuning, tier)` returned."""
    return WorkflowBounds(
        max_validation_iterations=section.max_validation_iterations,
        time_budget_seconds=section.time_budget_seconds,
        max_format_retries=section.max_format_retries,
        max_tool_rounds=section.max_tool_rounds,
    )


def _outcome(call):
    try:
        return ("ok", call())
    except ConfigurationError as exc:
        return ("error", str(exc))


# -- strategies ------------------------------------------------------------------------------

_VALUES = st.one_of(st.integers(-3, 50), st.floats(-2, 100, allow_nan=False),
                    st.sampled_from(["7", "1.5", "x", "", "-1"]), st.booleans(), st.none(),
                    st.lists(st.integers(), max_size=2))
_KEYS = st.sampled_from(["max_tool_rounds", "max_validation_iterations", "time_budget_seconds",
                         "max_format_retries", "max_rounds"])
_SECTION = st.one_of(st.dictionaries(_KEYS, _VALUES, max_size=4), st.integers(), st.text(max_size=3),
                     st.none())
_DOC = st.dictionaries(st.sampled_from(SHIPPED), _SECTION, max_size=3)


def test_the_shipped_tiers_are_the_ones_compared():
    assert TIERS == SHIPPED


@settings(max_examples=400, deadline=None)
@given(doc=_DOC)
def test_every_shipped_tier_gets_the_same_section_as_before(doc):
    """Each tier's section, its `WorkflowBounds`, or the error a bad section gives."""
    old = _outcome(lambda: _old_tier_sections(doc))
    new = _outcome(lambda: Tuning.from_mapping(doc))
    assert old[0] == new[0]
    if old[0] == "error":
        assert old[1] == new[1]
        return
    for tier in SHIPPED:
        assert new[1].bounds(tier) == old[1][tier]
        assert _bounds_from_tuning(tier, new[1]) == _old_bounds_from_tuning(old[1][tier])


@settings(max_examples=100, deadline=None)
@given(doc=_DOC)
def test_spark_takes_the_same_round_cap_as_before(doc, tmp_path_factory):
    try:
        old = _old_tier_sections(doc)["spark"].max_tool_rounds
    except ConfigurationError:
        return
    ws = Workspace.at(tmp_path_factory.mktemp("ws"))
    request = WorkflowRequest(prompt="p", workspace=ws, model=ScriptedChatModel([]),
                              events=RecordingEventSink(),
                              approval_gate=RecordingApprovalGate(default=True),
                              tuning=Tuning.from_mapping(doc))
    assert SparkWorkflow._build(request).max_tool_rounds == count_limit(old)


def test_the_prose_hints_are_the_same_as_before():
    assert _TEXT_HINTS == OLD_TEXT_HINTS


@settings(max_examples=400, deadline=None)
@given(words=st.lists(st.sampled_from(
    ["forge", "Craft", "SPARK", "architecture", "architects", "redesign", "refactor",
     "restructure", "implement", "feature", "bug", "trivial", "simple", "question", "one",
     "line", "one-line", "this", "is", "a", "change", "crafted", "sparkle", "bugfix"]),
    max_size=6), sep=st.sampled_from([" ", ", ", "\n", "-"]))
def test_the_prose_scan_answers_as_before(words, sep):
    text = sep.join(words)
    assert TaskClassifier._scan(text) == _old_scan(text)


# -- a tier added to TIERS -------------------------------------------------------------------


def test_a_tier_added_to_tiers_gets_its_own_section(monkeypatch):
    """What #35 is for: no edit to `Tuning` or `_bounds_from_tuning` for a new tier."""
    import logic.tuning as tuning_module

    monkeypatch.setattr(tuning_module, "TIERS", (*TIERS, "anvil"))
    tuning = Tuning.from_mapping({"anvil": {"max_tool_rounds": 3}, "craft": {"max_tool_rounds": 9}})
    assert tuning.bounds("anvil") == TierBounds(max_tool_rounds=3)
    assert _bounds_from_tuning("anvil", tuning).max_tool_rounds == 3
    assert tuning.bounds("craft").max_tool_rounds == 9
    assert Tuning().bounds("anvil") == TierBounds()
    with pytest.raises(ConfigurationError, match=r"tuning\.anvil"):
        Tuning.from_mapping({"anvil": {"rounds": 3}})


def test_every_tier_has_a_section_and_no_other_name_does():
    tuning = Tuning(tiers={"craft": TierBounds(max_tool_rounds=4)})
    assert tuple(tuning.tiers) == TIERS
    assert tuning.bounds("craft").max_tool_rounds == 4
    assert tuning.bounds("spark") == TierBounds()
    with pytest.raises(ValueError, match="unknown tier"):
        Tuning(tiers={"anvil": TierBounds()})
    with pytest.raises(KeyError):
        Tuning().bounds("anvil")


def test_tuning_stays_equal_and_hashable():
    assert Tuning() == Tuning.from_mapping({})
    assert hash(Tuning()) == hash(Tuning.from_mapping({}))
    assert Tuning.from_mapping({"spark": {"max_tool_rounds": 2}}) != Tuning()


def test_tuning_still_copies_pickles_and_converts():
    tuning = Tuning.from_mapping({"forge": {"max_tool_rounds": 5}})
    assert copy.deepcopy(tuning) == tuning
    assert pickle.loads(pickle.dumps(tuning)) == tuning
    assert dataclasses.replace(tuning) == tuning
    assert dataclasses.asdict(tuning)["tiers"]["forge"]["max_tool_rounds"] == 5


def test_the_classifier_and_spark_prompts_are_the_same_as_before(tmp_path):
    """The guidance lines and spark's prompt and refusal now take the names from `tiers.py`."""
    from logic.classifier import _SYSTEM_PROMPT
    from logic.workflows.spark import MORE_THAN_ONE_FILE, SparkAgent

    classifier = TaskClassifier(ScriptedChatModel([]))
    prompt = classifier._system_prompt()
    assert "{guidance}" in _SYSTEM_PROMPT
    assert OLD_GUIDANCE in prompt
    assert MORE_THAN_ONE_FILE == "this needs more than one file; switch to craft"
    ws = Workspace.at(tmp_path)
    agent = SparkAgent(model=ScriptedChatModel([]), tools={}, workspace=ws,
                       events=RecordingEventSink(),
                       approval_gate=RecordingApprovalGate(default=True))
    spark_prompt = agent.system_prompt()
    assert spark_prompt.startswith("You are AutoSE running in `spark` mode: the fast")
    assert "Say plainly that it needs the `craft` tier and why" in spark_prompt


#: The classifier's guidance lines before #35.
OLD_GUIDANCE = """\
- "How does X work?", "what does this file do?", "fix this typo" -> spark.
- "Add feature X", "fix this bug", "write tests for Y" -> craft.
- "Restructure X", "design Y", "change how the system does Z", anything
  spanning many files or requiring you to make significant design decisions
  yourself -> forge.
"""
