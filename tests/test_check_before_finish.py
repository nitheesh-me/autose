"""DR-087: Execute runs what it changed, and looks at a similar file, before it finishes."""

from __future__ import annotations

import pytest

from logic.common.agent import BaseAgent, _is_check
from logic.common.approval import ApprovalDecision, AutoApproveGate
from logic.common.events import RecordingEventSink
from logic.common.tools import catalog_subset
from logic.inference.types import CompletionResult, ToolCall
from logic.settings import configure_settings
from tests.support.fakes import ScriptedChatModel


class _Execute(BaseAgent):
    name = "execute"
    requires_changes = True

    def system_prompt(self) -> str:
        return "Implement."


def _call(name, **arguments):
    return CompletionResult(tool_calls=(ToolCall(id="c", name=name, arguments=arguments),))


def _write(path="pkg/new.py", content="x = 1\n"):
    return _call("write_file", path=path, content=content)


DONE = CompletionResult(content="Done.")


def _run(workspace, *turns, gate=None, request=""):
    events = RecordingEventSink()
    model = ScriptedChatModel([*turns, *[DONE] * 12])
    agent = _Execute(model=model, tools=catalog_subset("read_file", "write_file", "run_command"),
                     workspace=workspace, events=events,
                     approval_gate=gate or AutoApproveGate(authorized_by="test"))
    agent.original_request = request
    result = agent.run("q")
    sent = "\n".join(str(m.get("content")) for m in model.requests[-1]["messages"])
    return [e.data["cause"] for e in events.of_type("agent_nudged")], sent, result


PASSES = _call("run_command", command="python3 -c 'assert 1'")
FAILS = _call("run_command", command="python3 -c 'raise SystemExit(3)'")


def test_code_nothing_ran_is_sent_back_then_let_finish(workspace):
    causes, sent, result = _run(workspace, _write())
    assert causes == ["unchecked"] * 3  # the first, then two answered in words
    assert "pkg/new.py" in sent
    assert result.content == "Done."


def test_a_passing_check_is_followed_by_one_look_for_what_it_missed(workspace):
    causes, sent, _ = _run(workspace, _write(), PASSES)
    assert causes == ["satisfied"]
    assert "python3 -c 'assert 1'" in sent


def test_the_look_repeats_the_persons_own_request(workspace):
    _, sent, _ = _run(workspace, _write(), PASSES, request="Make the thing add.")
    assert "Make the thing add." in sent


def test_a_failing_check_is_sent_back_with_its_output_until_it_passes(workspace):
    causes, sent, _ = _run(workspace, _write(), FAILS, DONE, _write(content="x = 2\n"), PASSES)
    assert causes == ["failed_check", "satisfied"]
    assert "Exit code: 3" in sent


def test_a_gap_found_is_tested_and_then_looked_over_again(workspace):
    """The loop ends when the model, asked, changes nothing more."""
    causes, _, _ = _run(workspace, _write(), PASSES, DONE, _write(path="pkg/test_new.py"),
                        PASSES)
    assert causes == ["satisfied", "satisfied"]


def test_a_check_the_person_refuses_is_not_asked_for_again(workspace):
    class _NoCommands(AutoApproveGate):
        def request(self, request):
            if request.tool_name == "run_command":
                return ApprovalDecision.deny("no")
            return super().request(request)

    causes, _, _ = _run(workspace, _write(), _call("run_command", command="python3 -c pass"),
                        gate=_NoCommands(authorized_by="test"))
    assert causes == []


def test_a_change_after_the_check_needs_another(workspace):
    causes, _, _ = _run(workspace, _write(), _call("run_command", command="python3 -c pass"),
                        _write(content="x = 2\n"))
    assert causes[0] == "unchecked"


def test_prose_needs_no_check(workspace):
    assert _run(workspace, _write(path="NOTES.md", content="hi\n"))[0] == []


@pytest.mark.parametrize("command, check", [
    ("npm test", True), ("cd web && npx jest", True), ("CI=1 pytest -q", True),
    ("git add -A && git commit -m x", False), ("ls src", False), ("mkdir a; touch a/b", False),
    ("cat package.json", False),
])
def test_which_commands_are_checks(command, check):
    assert _is_check(command) is check


def _neighbours(workspace):
    folder = workspace.root / "pkg"
    folder.mkdir()
    for name in ("a.py", "b.py", "c.py"):
        (folder / name).write_text("y = 1\n")


def test_a_new_file_beside_unopened_ones_of_its_kind_says_so_once(workspace):
    _neighbours(workspace)
    _, sent, _ = _run(workspace, _write(), _write(path="pkg/other.py"))
    assert sent.count("you have opened none of them") == 1
    assert "a.py, b.py, c.py" in sent


def test_no_reminder_once_one_was_opened(workspace):
    _neighbours(workspace)
    _, sent, _ = _run(workspace, _call("read_file", path="pkg/b.py"), _write())
    assert "opened none" not in sent


def test_both_can_be_switched_off(workspace):
    _neighbours(workspace)
    configure_settings({"agent.max_self_check_rounds": 0, "agent.similar_files_shown": 0})
    try:
        causes, sent, _ = _run(workspace, _write())
    finally:
        configure_settings({})
    assert causes == [] and "opened none" not in sent


@pytest.mark.parametrize("output", [
    "Ran 8 tests in 0.002s\\n\\nFAILED (failures=2)", "2 failed, 3 passed in 0.1s",
    "=== 1 failed, 3 passed in 0.1s ===", "3 passed, 1 error in 0.1s",
    "--- FAIL: TestX (0.00s)", "Tests:       1 failed, 4 passed, 5 total",
    "test result: FAILED. 1 passed; 1 failed", "R1: PASS\\nR5: FAIL - no exception was raised",
    "--- Some tests failed. Review the output above. ---", "Test 1 Failed: no FF",
    "\u274c Test 3 (Decrypt) Failed due to Exception", "R4 Passed\\nFailed. Expected: 1",
])
def test_a_failure_in_the_output_counts_whatever_the_exit_code(workspace, output):
    """Seen with gemma4:e4b: its own unittest script exited 0 with two failures."""
    run = _call("run_command", command=f"python3 -c 'print(\"{output}\")'")
    assert _run(workspace, _write(), run)[0][0] == "failed_check"


@pytest.mark.parametrize("output", ["5 passed in 0.1s", "Ran 8 tests\\n\\nOK", "0 failed, 3 passed",
                                    "handles a failed login", "PASSED: 9, FAILED: 0", "9 passed, 0 FAILED",
                                    "Tests:       5 passed, 5 total"])
def test_passing_output_is_a_pass(workspace, output):
    run = _call("run_command", command=f"python3 -c 'assert 1; print(\"{output}\")'")
    assert _run(workspace, _write(), run)[0] == ["satisfied"]


def test_the_same_failure_after_a_change_says_to_look_elsewhere(workspace):
    causes, sent, _ = _run(workspace, _write(), FAILS, _write(content="x = 2\n"), FAILS)
    assert causes[0] == "same_failure"
    assert sent.count("failed the same way 2 times") == 1


def test_a_different_failure_is_progress(workspace):
    other = _call("run_command", command="python3 -c 'print(\"other\"); raise SystemExit(3)'")
    causes, _, _ = _run(workspace, _write(), FAILS, _write(content="x = 2\n"), other)
    assert "same_failure" not in causes


def test_a_rerun_without_a_change_is_not_a_repeat(workspace):
    again = _call("run_command", command="python3  -c 'raise SystemExit(3)'")
    causes, _, _ = _run(workspace, _write(), FAILS, again)
    assert "same_failure" not in causes


def test_a_reminder_answered_in_words_is_not_repeated_word_for_word(workspace):
    _, sent, _ = _run(workspace, _write())
    assert sent.count("You answered without calling a tool") == 2


def test_a_command_the_shell_refused_says_the_code_did_not_run(workspace):
    _, sent, _ = _run(workspace, _write(), _call("run_command", command="python3 -c pass ("))
    assert "your code was not run" in sent


LEDGER = "Did it.\n\n## REQUIREMENTS STATUS\n- R1 [Implemented] \u2014 adds"


@pytest.mark.parametrize("turns, proven", [
    ([], False), ([FAILS], False), ([PASSES], True),
])
def test_nothing_unproven_is_reported_as_implemented(workspace, turns, proven):
    claim = CompletionResult(content=LEDGER)
    _, _, result = _run(workspace, _write(), *turns, *[claim] * 8)
    assert ("[Implemented]" in result.content) is proven
    assert result.content.startswith("AutoSE: ") is not proven


def test_a_failure_is_known_again_whatever_moves_around_it():
    from logic.common.agent import _failure_signature as signature

    one = ("self = <a.P object at 0x7e91aaf0fcb0>\na.py:147: in f\n    x = 1\n"
           "E       ValueError: no delimiter\nFAILED t.py::test_a - ValueError: no\n"
           "1 failed in 0.10s\nExit code: 1")
    two = ("self = <a.P object at 0x799415afbcb0>\na.py:155: in f\n    y = 2\n"
           "E       ValueError: no delimiter\nFAILED t.py::test_a - ValueError: no\n"
           "1 failed in 0.31s\nExit code: 1")
    assert signature(one) == signature(two)
    assert signature(one) != signature(two.replace("test_a", "test_b"))
    assert signature("got 1\nExit code: 3") == signature("got 2\nExit code: 3")


def test_names_the_request_never_gave_are_pointed_out(workspace):
    (workspace.root / "robot.py").write_text("class Robot:\n    def reset(self):\n        pass\n")
    code = ("class Robot:\n    def reset(self):\n        pass\n\n    def turn_on(self):\n"
            "        pass\n\n    def _helper(self):\n        pass\n\n    def name(self):\n"
            "        pass\n")
    _, sent, _ = _run(workspace, _write(path="robot.py", content=code),
                      _write(path="test_robot.py", content="def test_it():\n    pass\n"), PASSES,
                      request="Give each robot a name.")
    assert "does not mention: turn_on." in sent


def test_no_word_about_names_when_none_were_invented(workspace):
    _, sent, _ = _run(workspace, _write(content="def add():\n    pass\n"), PASSES,
                      request="Write add.")
    assert "does not mention" not in sent


def test_exact_texts_the_request_gives_and_nothing_holds_are_listed(workspace):
    _, sent, _ = _run(
        workspace, _write(content="raise ValueError('letters not permitted')\n"),
        _call("run_command", command="python3 -c 'a = 1; assert a, 1, \"too short\"'".replace(", 1, ", ", ")),
        request='Raise "letters not permitted", "too short" or "punctuations not permitted".')
    assert 'any test you ran: "punctuations not permitted".' in sent


def test_changing_the_test_and_not_the_code_after_a_failure_is_questioned(workspace):
    causes, sent, _ = _run(workspace, _write(), _write(path="test_new.py"), FAILS,
                           _write(path="test_new.py", content="x = 2\n"), PASSES)
    assert causes == ["test_changed", "satisfied"]
    assert "you changed the test, not the code" in sent


def test_changing_the_code_first_is_not(workspace):
    causes, _, _ = _run(workspace, _write(), _write(path="test_new.py"), FAILS,
                        _write(content="x = 2\n"), _write(path="test_new.py", content="x = 2\n"),
                        PASSES)
    assert causes == ["satisfied"]


def test_a_text_only_in_a_comment_is_not_tested(workspace):
    _, sent, _ = _run(workspace, _write(content="x = 1  # gives ybty\n"), PASSES,
                      request='It gives "ybty".')
    assert 'any test you ran: "ybty".' in sent


@pytest.mark.parametrize("path, test", [
    ("test_a.py", True), ("a_test.go", True), ("src/a.test.ts", True), ("tests/a.py", True),
    ("a.spec.js", True), ("latest.py", False), ("contest/a.py", False), ("inspector.py", False),
])
def test_which_files_are_tests(path, test):
    from logic.common.agent import _is_test_file

    assert _is_test_file(path) is test


def test_a_failure_that_keeps_coming_back_puts_the_test_in_doubt(workspace):
    changes = [_write(content=f"x = {n}\n") for n in range(3)]
    _, sent, _ = _run(workspace, changes[0], FAILS, changes[1], FAILS, changes[2], FAILS)
    assert "the code you are changing is not what decides" in sent
    assert "failed the same way 3 times" in sent
    assert "The code may be right and the test wrong" in sent


def test_a_failure_that_comes_back_brings_the_request_with_it(workspace):
    _, sent, _ = _run(workspace, _write(), FAILS, _write(content="x = 2\n"), FAILS,
                      request="Leave out punctuation.")
    assert "the request is right, its examples above all. The request says:\nLeave out" in sent


def test_a_run_that_compares_nothing_is_not_a_check(workspace):
    """Seen with gemma4:e4b: it ran its solution, which printed an answer."""
    run = _call("run_command", command="python3 pkg/new.py")
    causes, sent, _ = _run(workspace, _write(content="print(30)\n"), run)
    assert causes[0] == "unchecked"
    assert "it compares nothing with an expected result" in sent


@pytest.mark.parametrize("content, command", [
    ("assert 1 + 1 == 2\n", "python3 pkg/new.py"),
    ("x = 1\n", "python3 -c 'assert 1'"),
])
def test_an_assertion_in_the_command_or_the_file_is_a_check(workspace, content, command):
    causes, _, _ = _run(workspace, _write(content=content), _call("run_command", command=command))
    assert causes == ["satisfied"]
