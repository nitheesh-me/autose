"""Differential tests for the terminal's mirrors (`spec/AutoSEModel/Terminal/`).

Each test draws inputs with Hypothesis, runs them through the Python and through its Lean mirror
(`autose-model`, the `terminal_*` cases), and compares.
"""

from __future__ import annotations

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from tui.keys import strip_escapes  # noqa: E402

from .conftest import mirrors  # noqa: E402

#: The escape character, the characters each alternative of `_ESCAPE_SEQUENCE` tests for, a
#: few just outside its classes, and ordinary text.
TYPED = st.text(st.sampled_from(["\x1b", "[", "O", "0", "9", ";", "?", " ", "/", "!", "@", "A",
                                 "Z", "\\", "]", "_", "`", "a", "~", "\x7f", "é", "\n"]),
                max_size=30)


@mirrors("tui.keys.strip_escapes")
@settings(max_examples=500, deadline=None)
@given(text=TYPED)
@example(text="ab\x1b[Acd")  # an arrow key
@example(text="\x1b[1;5C\x1bOP\x1b")  # ctrl-right, F1, a lone escape
@example(text="\x1b[12\x7f")  # a CSI with no final character: only the escape goes
@example(text="\x1bO!")  # SS3 with no final character: escape and O go
@example(text="\x1b[")
def test_strip_escapes(model, text):
    assert model("terminal_strip_escapes", text=text) == strip_escapes(text)
