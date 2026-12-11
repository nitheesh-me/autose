"""Property tests for `asks_for_no_changes` over many phrasings (DR-085.9, #75, #76).

A request for no changes is built from the parts the code knows (a negation, a verb, a
determiner, an object), put after an ordinary first sentence, and ended in the ways people
end it. The same phrase followed by a word that narrows it, and "no changes" inside a bug
report, must not count. The text is the person's, so the check must stay linear in it.
"""

from __future__ import annotations

import time

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.workflows.staged import asks_for_no_changes  # noqa: E402

FIRST = ["", "Explain how the parser works. ", "What does agent.py do?\n",
         "Walk me through run.py, ", "I only want to understand the retry logic; "]
NEGATIONS = ["do not", "don't", "Don't", "DO NOT", "dont", "never", "without", "Don’t",
             "please do not"]
CHANGE_VERBS = ["change", "modify", "edit", "touch", "alter", "write", "changing", "editing"]
MAKE_VERBS = ["make", "making", "do"]
DETERMINERS = ["", "any ", "the ", "my ", "a "]
OBJECTS = ["file", "files", "code", "anything"]
NOUNS = ["changes", "change", "edits", "modifications", "code changes", "file changes"]
ENDS = ["", ".", "!", ", just explain", " and tell me why", " at all.", " please.",
        "; I want to read it first", " - only explain", "\nthanks", " (read only)",
        " just explain", " now", " yet.", "**.", "`", "\"", "…", " 🙏", " for now.",
        " until I approve.", " unless I ask.", " before we agree on a plan.", " right now.",
        " this time.", " here.", " directly.", " yourself.", " because I only want a review.",
        " i'm just curious"]
#: Words that make the phrase narrower or part of a longer one.
NARROWERS = [" style", " in harness/", " under src/", " outside tests", " except the tests",
             " other than the tests", " but the docs", " formatting", " base", " comments",
             " that parses dates", " for the parser", " when it fails"]
TO_PLACES = [" directly on the main branch", " directly in production config", " to harness/", " to the tests", " to run.py", " to src/", " needed in the tests",
             " required by the linter", " are needed to the code under src/"]


@settings(max_examples=400, deadline=None)
@given(st.sampled_from(FIRST), st.sampled_from(NEGATIONS), st.sampled_from(CHANGE_VERBS),
       st.sampled_from(DETERMINERS), st.sampled_from(OBJECTS), st.sampled_from(ENDS))
def test_do_not_change_the_files_is_a_request(first, neg, verb, det, obj, end):
    assert asks_for_no_changes(f"{first}{neg} {verb} {det}{obj}{end}")


@settings(max_examples=400, deadline=None)
@given(st.sampled_from(FIRST), st.sampled_from(NEGATIONS), st.sampled_from(MAKE_VERBS),
       st.sampled_from(DETERMINERS), st.sampled_from(NOUNS),
       st.sampled_from(["", " to the code", " to any files", " to anything"]),
       st.sampled_from(ENDS))
def test_do_not_make_any_changes_is_a_request(first, neg, verb, det, noun, to, end):
    """#76: "Do not make any changes" asks for none."""
    assert asks_for_no_changes(f"{first}{neg} {verb} {det}{noun}{to}{end}")


@settings(max_examples=200, deadline=None)
@given(st.sampled_from(FIRST),
       st.sampled_from(["No changes", "Make no changes", "no file changes", "Just explain, no changes",
                        "explain it but make no changes", "please, no changes", "**No changes**",
                        "* No changes", "`no changes`", "\"No changes\"", "… no changes",
                        "> no changes", "\U0001f64f no changes", "No code changes",
                        "Make sure no changes", "Strictly no changes"]),
       st.sampled_from(["", ".", " please", " to the code.", ", just tell me", " needed.",
                        " are required; just tell me what is wrong", " necessary",
                        " should be made.", " must be made to the code.", " to be made", " are made.",
                        " to the codebase.", " to the repo, just explain", " to the source code.",
                        " to the source files, just explain"]))
def test_no_changes_as_a_request(first, phrase, end):
    assert asks_for_no_changes(f"{first}{phrase}{end}")


@settings(max_examples=400, deadline=None)
@given(st.sampled_from(["Fix the off-by-one in pager.py. ", "Add a --verbose flag. ", ""]),
       st.sampled_from(NEGATIONS), st.sampled_from(CHANGE_VERBS), st.sampled_from(DETERMINERS),
       st.sampled_from(OBJECTS), st.sampled_from(NARROWERS), st.sampled_from(["", "."]))
def test_a_narrower_phrase_is_not_a_request(first, neg, verb, det, obj, narrower, end):
    """#75: "Don't change the code style" asks for a change that keeps the style."""
    assert not asks_for_no_changes(f"{first}{neg} {verb} {det}{obj}{narrower}{end}")


@settings(max_examples=200, deadline=None)
@given(st.sampled_from(NEGATIONS), st.sampled_from(MAKE_VERBS), st.sampled_from(DETERMINERS),
       st.sampled_from(NOUNS), st.sampled_from(TO_PLACES + [" to the code style"]))
def test_changes_to_one_place_is_not_a_request(neg, verb, det, noun, place):
    assert not asks_for_no_changes(f"Refactor the loader. {neg} {verb} {det}{noun}{place}.")


@pytest.mark.parametrize("report", [
    "Fix the crash when saving a document with no changes.",
    "The save button does nothing when there are no changes.",
    "Commit fails if there are no changes staged; make it a warning.",
    "Show a message when a run has no changes to undo.",
    "If no changes are made, the status bar still says modified.",
    "Commit says there are no changes needed to push.",
])
def test_a_bug_report_that_mentions_no_changes_is_not_a_request(report):
    """#75: the words "no changes" inside a bug report ask for a fix."""
    assert not asks_for_no_changes(report)


ADVERSARIAL = ["do not make any ", "don't change the code ", "no ", " ", "a-", "-", "x'",
               "do  not  make  no  "]


def _seconds(text: str) -> float:
    best = float("inf")
    for _ in range(2):
        started = time.perf_counter()
        asks_for_no_changes(text)
        best = min(best, time.perf_counter() - started)
    return best


@pytest.mark.parametrize("unit", ADVERSARIAL)
def test_the_check_is_linear_in_the_request(unit):
    """The prompt is the person's text: eight times as long takes about eight times as long
    (a quadratic check would take 64 times), and 1,600,000 characters a few seconds at most."""
    small = unit * (200_000 // len(unit))
    large = unit * (1_600_000 // len(unit))
    took = _seconds(large)
    assert took < 4.0
    assert took < 32 * max(_seconds(small), 1e-2)
