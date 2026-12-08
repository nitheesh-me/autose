"""Rendering and undoing a turn's changes in the terminal (DR-024).

The Adapter's job here is presentation only: every decision — what a change
is, whether it can be reverted, whether reverting is safe — belongs to
``logic`` and is tested there. What these check is that the terminal shows it
and calls it.
"""

from __future__ import annotations

import io

import pytest
from rich.console import Console

from logic.common.approval import ApprovalRequest
from logic.common.changes import ChangeJournal, FileChange, RevertReport
from logic.common.workspace import Workspace
from logic.inference.catalog import ModelInfo
from logic.inference.registry import Provider, register_provider
from logic.inference.settings import InferenceSettings
from logic.session import Session
from tests.support.fakes import ScriptedChatModel, answer, calls, tool_call
from tui.activity import ActivityIndicator
from tui.approval import TerminalApprovalGate
from tui.commands import command_help, dispatch
from tui.render import (
    approval_panel,
    changes_summary,
    diff_panel,
    revert_report,
)

_MODEL = ModelInfo(name="gemma4:12b", context_length=262144, supports_tools=True)


def _console() -> Console:
    return Console(file=io.StringIO(), width=100, force_terminal=False, highlight=False)


def _render(renderable) -> str:
    console = _console()
    console.print(renderable)
    return console.file.getvalue()


@pytest.fixture
def make_session(tmp_path):
    """Build a session around a scripted model.

    A factory rather than a fixture value because ``Session`` builds its chat
    model in its constructor, so the script has to be decided before it exists.
    """
    holder: dict = {}

    class _Catalog:
        def __init__(self, settings):
            pass

        def list_models(self):
            return (_MODEL,)

    register_provider(
        Provider(
            name="test-tui-changes",
            chat_model=lambda settings: holder["model"],
            catalog=_Catalog,
            is_local=True,
        ),
        replace=True,
    )

    def build(script) -> Session:
        holder["model"] = ScriptedChatModel(script)
        return Session(
            inference=InferenceSettings(
                base_url="http://test/v1",
                model=_MODEL.name,
                provider="test-tui-changes",
            ),
            workspace=Workspace.at(tmp_path),
            model_info=_MODEL,
            auto_classify=False,
        )

    return build


class _App:
    def __init__(self, session, console):
        self.session = session
        self.console = console
        self.approval_gate = TerminalApprovalGate(console)
        self.activity = ActivityIndicator(console)


@pytest.fixture
def app(make_session):
    return _App(make_session([answer("nothing to do")]), _console())


@pytest.fixture
def app_that_edited(make_session, tmp_path):
    """An app whose session has already run one turn that edited a file."""
    (tmp_path / "m.py").write_text("value = 1\n", encoding="utf-8")
    session = make_session(
        [
            calls(
                tool_call(
                    "edit_file",
                    path="m.py",
                    edits=[{"old_str": "value = 1", "new_str": "value = 2"}],
                )
            ),
            answer("Done."),
        ]
    )
    session.run("bump it")
    return _App(session, _console())


# -- the summary --------------------------------------------------------------


def test_the_summary_names_the_file_and_the_size_of_the_change():
    changes = (FileChange(path="m.py", before=b"a\n", after=b"b\nc\n"),)
    rendered = changes_summary(changes)
    text = _render(rendered)

    assert "m.py" in text
    assert "+2" in text
    assert "1" in text
    assert "changed" in text


def test_the_summary_distinguishes_a_new_file():
    changes = (FileChange(path="fresh.py", before=None, after=b"x\n"),)
    assert "new" in _render(changes_summary(changes))


def test_the_summary_says_how_to_review_and_undo():
    text = _render(changes_summary((FileChange(path="m.py", before=b"a", after=b"b"),)))
    assert "/diff" in text and "/undo" in text
    assert "shell" in text


def test_the_diff_says_shell_changes_are_not_restored():
    text = _render(diff_panel((FileChange(path="m.py", before=b"a\n", after=b"b\n"),)))
    assert "shell" in text
    assert "not restored" in text


def test_a_change_too_large_to_record_is_labelled_rather_than_counted():
    change = FileChange(
        path="big.bin", before=None, after=None, restorable=False, reason="too large"
    )
    assert "unrecorded" in _render(changes_summary((change,)))


# -- the diff -----------------------------------------------------------------


def test_the_diff_panel_shows_both_sides():
    changes = (FileChange(path="m.py", before=b"one\n", after=b"two\n"),)
    text = _render(diff_panel(changes))

    assert "-one" in text
    assert "+two" in text


def test_the_diff_panel_titles_itself_with_the_totals():
    changes = (FileChange(path="m.py", before=b"a\n", after=b"b\nc\n"),)
    text = _render(diff_panel(changes))
    assert "1 file" in text


def test_an_empty_diff_says_so_rather_than_rendering_a_blank_panel():
    assert "nothing has been changed" in _render(diff_panel(()))


# -- the revert report ---------------------------------------------------------


def test_the_report_names_what_was_restored():
    text = _render(revert_report(RevertReport(restored=("m.py",))))
    assert "m.py" in text and "restored" in text


def test_the_report_explains_what_it_would_not_touch():
    report = RevertReport(skipped=(("m.py", "it has changed since AutoSE wrote it"),))
    text = _render(revert_report(report))

    assert "left alone" in text
    assert "changed since AutoSE wrote it" in text


def test_an_empty_report_says_there_was_nothing_to_undo():
    assert "nothing to undo" in _render(revert_report(RevertReport()))


# -- the commands ---------------------------------------------------------------


def test_the_new_commands_are_listed_in_help():
    listing = command_help()
    assert "/diff" in listing
    assert "/undo" in listing
    assert "/changes" in listing


def test_diff_reviews_what_the_session_wrote(app_that_edited):
    app = app_that_edited

    dispatch(app, "/diff")

    output = app.console.file.getvalue()
    assert "-value = 1" in output
    assert "+value = 2" in output


def test_changes_lists_without_the_diff(app_that_edited):
    app = app_that_edited

    dispatch(app, "/changes")

    output = app.console.file.getvalue()
    assert "m.py" in output
    assert "-value = 1" not in output


def test_undo_restores_the_file_and_says_so(app_that_edited, tmp_path):
    app = app_that_edited

    dispatch(app, "/undo")

    assert (tmp_path / "m.py").read_text(encoding="utf-8") == "value = 1\n"
    assert "restored" in app.console.file.getvalue()


def test_undo_with_nothing_to_undo_is_not_an_error(app):
    assert dispatch(app, "/undo") is True
    assert "nothing to undo" in app.console.file.getvalue()


def test_diff_with_nothing_written_says_so(app):
    dispatch(app, "/diff")
    assert "nothing has been changed" in app.console.file.getvalue()


def test_undo_warns_when_it_left_a_file_alone(app_that_edited, tmp_path):
    app = app_that_edited
    (tmp_path / "m.py").write_text("mine now\n", encoding="utf-8")

    dispatch(app, "/undo")

    output = app.console.file.getvalue()
    assert "left alone" in output
    assert (tmp_path / "m.py").read_text(encoding="utf-8") == "mine now\n"


def test_undo_does_not_say_a_file_kept_out_of_undo_was_edited_since(app, monkeypatch):
    """#51: a file past the file cap was left alone because it was never kept, not edited."""
    reason = "it came after the 500 files AutoSE keeps for undo in one turn"
    monkeypatch.setattr(
        app.session,
        "undo_last_change",
        lambda: RevertReport(restored=("a.py",), skipped=(("b.py", reason),)),
    )

    dispatch(app, "/undo")

    output = " ".join(app.console.file.getvalue().split())
    assert reason in output
    assert "has changed since" not in output
    assert "not every file was put back" in output


def test_undo_gives_both_warnings_when_it_skipped_both_kinds_of_file(app, monkeypatch):
    skipped = (
        ("b.py", "it came after the 500 files AutoSE keeps for undo in one turn"),
        ("c.py", "it has changed since AutoSE wrote it"),
    )
    monkeypatch.setattr(app.session, "undo_last_change", lambda: RevertReport(skipped=skipped))

    dispatch(app, "/undo")

    output = " ".join(app.console.file.getvalue().split())
    assert "has changed since — it was left alone" in output
    assert "not every file was put back" in output


@pytest.mark.parametrize(
    "reason",
    [
        "it has changed since AutoSE wrote it",
        "it can no longer be read",
        "it is no longer inside the workspace",
    ],
)
def test_undo_of_an_edited_file_alone_gives_only_the_changed_since_warning(
    app, monkeypatch, reason
):
    """A file grown past the snapshot cap or moved out since AutoSE wrote it was changed too."""
    skipped = (("c.py", reason),)
    monkeypatch.setattr(app.session, "undo_last_change", lambda: RevertReport(skipped=skipped))

    dispatch(app, "/undo")

    output = " ".join(app.console.file.getvalue().split())
    assert "has changed since — it was left alone" in output
    assert "not every file was put back" not in output


def test_undo_says_which_newer_runs_it_passed_over_and_which_run_it_undid(app, monkeypatch):
    """#102: a newer run whose changes can never be undone is passed over, and said so."""
    why = "run 2's change to it cannot be undone: it is larger than the 2048 KiB AutoSE keeps for undo"
    report = RevertReport(restored=("todo.txt",), passed_over=(("build.log", why),), turn=0)
    monkeypatch.setattr(app.session, "undo_last_change", lambda: report)

    dispatch(app, "/undo")

    output = " ".join(app.console.file.getvalue().split())
    assert f"build.log passed over — {why}" in output
    assert "so /undo went back to run 1:" in output
    assert "todo.txt restored" in output
    # Passing a run over is not a file this undo left alone.
    assert "not every file was put back" not in output


def test_a_run_whose_changes_cannot_be_undone_does_not_point_at_undo():
    """#102: /undo passes over a run whose changes can never be put back, so the
    hint under that run must not invite an undo; it names the run /undo would revert."""
    from tui.render import undo_note

    why = "it is larger than the 2048 KiB AutoSE keeps for undo"
    stuck = (FileChange(path="build.log", restorable=False, reason=why),)
    note = undo_note(stuck, index=1, undo_turn=0)
    assert note == f"  /diff to review — these cannot be undone ({why}); /undo would go back to run 1"

    output = _render(changes_summary(stuck, undo_note=note))
    assert "/undo would go back to run 1" in output
    assert "/undo to put these back" not in output

    undoable = (FileChange(path="todo.txt", before=b"1", after=b"2"),)
    assert undo_note(undoable, index=1, undo_turn=1) is None
    assert "/undo to put these back" in _render(changes_summary(undoable, undo_note=None))

    # The run /undo would revert, when nothing anywhere can be put back: no undo offered.
    assert undo_note(stuck, index=0, undo_turn=0) == f"  /diff to review — these cannot be undone ({why})"


def test_changes_lists_every_run_but_says_which_run_undo_reverts(app, monkeypatch):
    """#102: /changes spans every run, and /undo reverts one of them; the hint says which,
    and offers no undo when every change of that run can never be undone."""
    from logic.session import Turn

    why = "it is larger than the 2048 KiB AutoSE keeps for undo"
    todo = FileChange(path="todo.txt", before=b"1", after=b"2")
    stuck = FileChange(path="build.log", restorable=False, reason=why)
    runs = (Turn(prompt="1", answer="", tier="spark", changes=(todo,)),
            Turn(prompt="2", answer="", tier="spark", changes=(stuck,)))
    session = type(app.session)
    monkeypatch.setattr(session, "history", property(lambda self: runs))
    monkeypatch.setattr(session, "undo_turn", property(lambda self: 0))

    dispatch(app, "/changes")
    output = " ".join(app.console.file.getvalue().split())
    assert "/undo puts back what it can of run 1's changes" in output
    assert "not a shell command" in output
    assert "/undo to put these back" not in output

    # After run 1 is undone, only run 2's build.log is left, and /undo would restore nothing.
    runs = (Turn(prompt="1", answer="", tier="spark"), runs[1])
    monkeypatch.setattr(session, "undo_turn", property(lambda self: 1))
    app.console.file.truncate(0)
    app.console.file.seek(0)
    dispatch(app, "/changes")
    output = " ".join(app.console.file.getvalue().split())
    assert f"these cannot be undone ({why})" in output
    assert "/undo puts back" not in output


def test_the_hint_after_a_run_follows_the_session(monkeypatch):
    """#102: App passes the finished run and the session's undo_turn to the hint."""
    import io

    from rich.console import Console

    from logic.session import Turn
    from tui.activity import ActivityIndicator
    from tui.app import App

    why = "it is larger than the 2048 KiB AutoSE keeps for undo"
    earlier = Turn(prompt="1", answer="", tier="spark",
                   changes=(FileChange(path="todo.txt", before=b"1", after=b"2"),))
    stuck = Turn(prompt="2", answer="", tier="spark",
                 changes=(FileChange(path="build.log", restorable=False, reason=why),))

    class _Session:
        history = (earlier, stuck)
        undo_turn = 0

    console = Console(file=io.StringIO(), width=200, force_terminal=False, highlight=False)
    app = App(_Session(), console=console, approval_gate=None, activity=ActivityIndicator(console))
    app._render_outcome(stuck)
    assert f"these cannot be undone ({why}); /undo would go back to run 1" in console.file.getvalue()


# -- the approval panel for a gated edit ----------------------------------------


def test_a_gated_edit_shows_what_it_would_replace():
    request = ApprovalRequest(
        tool_name="edit_file",
        arguments={
            "path": "src/thing.py",
            "edits": [{"old_str": "timeout = 5", "new_str": "timeout = 30"}],
        },
    )
    text = _render(approval_panel(request))

    assert "src/thing.py" in text
    assert "- timeout = 5" in text
    assert "+ timeout = 30" in text


def test_a_gated_write_shows_the_content_it_would_land():
    request = ApprovalRequest(
        tool_name="write_file",
        arguments={"path": "new.py", "content": "print('hello')\n"},
    )
    text = _render(approval_panel(request))

    assert "new.py" in text
    assert "+ print('hello')" in text


def test_a_long_proposed_write_is_truncated_rather_than_flooding_the_prompt():
    content = "\n".join(f"line {index}" for index in range(50))
    request = ApprovalRequest(
        tool_name="write_file", arguments={"path": "big.py", "content": content}
    )
    text = _render(approval_panel(request))

    assert "more line(s)" in text
    assert "line 49" not in text


def test_a_shell_call_is_unaffected_by_the_edit_preview():
    request = ApprovalRequest(tool_name="run_command", arguments={"command": "pytest -q"})
    text = _render(approval_panel(request))

    assert "pytest -q" in text


def test_the_journal_and_the_renderer_agree_on_a_real_edit(tmp_path):
    """End to end: a real write, journalled, rendered."""
    workspace = Workspace.at(tmp_path)
    (tmp_path / "m.py").write_text("one\n", encoding="utf-8")
    journal = ChangeJournal(workspace)
    from logic.common.tools.filesystem import write_file

    journal.observe(write_file, tool="write_file")("m.py", "two\n", workspace=workspace)

    assert "+two" in _render(diff_panel(journal.changes))


# -- the Pro-only knowledge surface is absent (DR-032) ---------------------------


def test_knowledge_is_not_a_command_in_the_free_edition(app):
    assert "/knowledge" not in command_help()
    dispatch(app, "/knowledge")
    assert "unknown command" in app.console.file.getvalue().lower()


def test_undo_points_at_an_earlier_session_that_still_has_changes(app, tmp_path):
    """A fresh session must not read as though the record had been lost."""
    from logic.common.changes import FileChange
    from logic.persistence import FileSessionStore, SessionRecord, TurnRecord

    store = FileSessionStore(tmp_path / ".autose" / "sessions")
    store.save(
        SessionRecord(
            id="20260830-120000-aaaaaa",
            turns=(
                TurnRecord(
                    prompt="earlier work",
                    answer="done",
                    tier="spark",
                    changes=(FileChange(path="m.py", before=b"a\n", after=b"b\n"),),
                ),
            ),
        )
    )
    app.session._store = store

    dispatch(app, "/undo")

    output = app.console.file.getvalue()
    assert "there is nothing to undo" in output
    assert "20260830-120000-aaaaaa" in output
    assert "--resume" in output


def test_no_hint_when_there_is_no_earlier_session(app):
    dispatch(app, "/undo")
    assert "--resume" not in app.console.file.getvalue()
