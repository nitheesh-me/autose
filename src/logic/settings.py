"""The ``settings:`` section of the config file: values AutoSE would otherwise fix in code (DR-021).

Each setting's default is a named constant in the module that uses it, where a
comment says why it has that value; :data:`SETTINGS` repeats the default (a
test keeps the two equal) with what the dashboard's Settings panel and the
config template need: what it does, its bounds, and which file may set it.
Code reads a setting with :func:`setting`, passing the constant::

    timeout = setting("git.timeout_seconds", GIT_TIMEOUT_SECONDS)

A workspace's own ``.autose/config.yaml`` can be written by the agent working
in it, so it may hold only the settings that shape what is shown or sent to the
model (``workspace=True`` below), each up to ten times its default. Settings
for time, processes, disk, memory, the network or the shell check come only
from the user's own config file. Nothing in a workspace's file stops AutoSE:
what it may not set is ignored with a warning, as ``sandbox:`` is.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from typing import Any, TypeVar, cast

from .errors import ConfigurationError

__all__ = [
    "DEFAULT",
    "GROUPS",
    "LARGEST",
    "SETTINGS",
    "WORKSPACE_FACTOR",
    "Default",
    "Setting",
    "check_setting",
    "configure_settings",
    "current_settings",
    "example_section",
    "read_settings",
    "setting",
]

_T = TypeVar("_T")

Value = int | float | str


@dataclass(frozen=True)
class Setting:
    """One setting."""

    #: Where its default lives in the code: ``"module:CONSTANT"``.
    source: str
    default: Value
    #: What it does, for the Settings panel and error messages.
    help: str
    #: Whether a workspace's own config file may set it.
    workspace: bool = False
    #: The smallest number accepted.
    minimum: float = 1
    #: Whether it is a share of something, so at most 1 too.
    fraction: bool = False

    @property
    def kind(self) -> str:
        """``"int"``, ``"float"`` or ``"str"``: the type of its value."""
        return type(self.default).__name__


def _s(source: str, default: Value, help: str, *, workspace: bool = False,
       minimum: float = 1, fraction: bool = False) -> Setting:
    return Setting(source, default, help, workspace, minimum, fraction)


#: Each group's title in the Settings panel, in the order shown.
GROUPS: Mapping[str, str] = {
    "shell": "Shell commands",
    "processes": "Commands left running",
    "background": "Background commands, as the model sees them",
    "git": "Git",
    "git_log": "Git history",
    "read_file": "Reading files",
    "search": "Searching files",
    "web": "The web",
    "agent": "The agent loop",
    "workflow": "Staged runs",
    "memory": "What a run remembers",
    "context": "The context window",
    "events": "Events",
    "session": "Sessions",
    "followups": "Follow-ups",
    "inference": "The model",
    "storage": "Disk",
    "undo": "Undo",
    "trace": "Run traces",
    "allowances": "Allowances",
    "automation": "Automations",
    "dashboard": "The dashboard",
}

_SHELL = "logic.common.tools.shell"
_FILES = "logic.common.tools.filesystem"
_WEB = "logic.common.tools.web"
_PROC = "logic.common.processes"
_BG = "logic.common.tools.background"
_AGENT = "logic.common.agent"
_STAGED = "logic.workflows.staged"
_MEMORY = "logic.common.memory"
_CONTEXT = "logic.common.context"
_STORE = "logic.persistence"
_TRACE = "logic.common.trace"
_REPEAT = "logic.inference.openai_compatible"
_ADVICE = "logic.inference.context_advice"
_AUTO = "logic.automation"
_BRIDGE = "gui.bridge"
_BROWSE = "logic.common.browse"

#: Every setting the ``settings:`` section can hold, by its key there.
SETTINGS: Mapping[str, Setting] = {
    # The shell and its check.
    "shell.max_timeout_seconds": _s(f"{_SHELL}:COMMAND_MAX_TIMEOUT_SECONDS", 600.0,
                                    "longest timeout a run_command call may ask for"),
    "shell.max_nesting": _s(f"{_SHELL}:_MAX_DEPTH", 4,
                            "how deeply the shell check reads nested commands before refusing"),
    "shell.max_heredocs": _s(f"{_SHELL}:_MAX_HEREDOCS", 32,
                             "here-documents one command may hold before the check refuses it"),
    "shell.max_brace_alternatives": _s(
        f"{_SHELL}:_MAX_ALTERNATIVES", 64,
        "words a {a,b} expansion may produce before the check refuses it"),
    # Git.
    "git.timeout_seconds": _s("logic.common.repository:GIT_TIMEOUT_SECONDS", 30.0,
                              "how long one git command may run"),
    "git_log.default_count": _s("logic.common.tools.git:GIT_LOG_DEFAULT_COUNT", 15,
                                "commits git_log shows when the model asks for no count",
                                workspace=True),
    "git_log.max_count": _s("logic.common.tools.git:GIT_LOG_MAX_COUNT", 100,
                            "most commits one git_log call shows", workspace=True),
    # Reading and searching files.
    "read_file.default_max_lines": _s(f"{_FILES}:READ_FILE_DEFAULT_MAX_LINES", 150,
                                      "lines read_file returns when no end line is given",
                                      workspace=True),
    "read_file.default_max_chars": _s(f"{_FILES}:READ_FILE_DEFAULT_MAX_CHARS", 3000,
                                      "characters one read_file call returns", workspace=True),
    "search.timeout_seconds": _s(f"{_FILES}:SEARCH_TIMEOUT_SECONDS", 60.0,
                                 "how long one search_files call may run"),
    "search.stall_seconds": _s(f"{_FILES}:SEARCH_STALL_SECONDS", 5.0,
                               "how long a running search may go without progress"),
    "search.start_seconds": _s(f"{_FILES}:SEARCH_START_SECONDS", 30.0,
                               "how long a search may take to start"),
    # The web.
    "web.request_timeout_seconds": _s(f"{_WEB}:_REQUEST_TIMEOUT", 15,
                                      "how long one web request may take"),
    "web.max_fetch_bytes": _s(f"{_WEB}:_MAX_FETCH_BYTES", 2_000_000, "bytes read from one fetched page"),
    "web.default_fetch_chars": _s(f"{_WEB}:_DEFAULT_FETCH_CHARS", 6000,
                                  "characters of a page fetch_url returns by default",
                                  workspace=True),
    "web.max_fetch_chars": _s(f"{_WEB}:_MAX_FETCH_CHARS", 20_000,
                              "most characters of a page fetch_url returns", workspace=True),
    "web.user_agent": _s(f"{_WEB}:_USER_AGENT", "AutoSE-Agent/1.0 (+tool-call; https://github.com/AutoSE-Labs)",
                         "the User-Agent header web requests send"),
    "web.max_search_results": _s(f"{_WEB}:_MAX_SEARCH_RESULTS", 10,
                                 "most results one web_search returns", workspace=True),
    # Commands left running.
    "processes.max_running_per_session": _s(f"{_PROC}:MAX_RUNNING_PER_SESSION", 8,
                                            "background commands one session may run at once"),
    "processes.stop_grace_seconds": _s(f"{_PROC}:STOP_GRACE_SECONDS", 2.0,
                                       "how long a stopped command gets before it is killed",
                                       minimum=0),
    "processes.max_output_lines": _s(f"{_PROC}:MAX_OUTPUT_LINES", 2000,
                                     "lines of a background command's output kept"),
    "processes.max_line_chars": _s(f"{_PROC}:_MAX_LINE_CHARS", 4000,
                                   "characters of one output line kept"),
    "background.first_look_seconds": _s(
        f"{_BG}:FIRST_LOOK_SECONDS", 2.0,
        "how long a started command is watched before the model is told", minimum=0),
    "background.first_look_lines": _s(f"{_BG}:_FIRST_LOOK_LINES", 40,
                                      "output lines shown from that first look", workspace=True),
    "background.output_default_lines": _s(f"{_BG}:OUTPUT_DEFAULT_LINES", 50,
                                          "output lines command_output shows by default",
                                          workspace=True),
    "background.output_max_lines": _s(f"{_BG}:OUTPUT_MAX_LINES", 400,
                                      "most output lines one command_output call shows",
                                      workspace=True),
    "background.wait_default_seconds": _s(f"{_BG}:WAIT_DEFAULT_SECONDS", 120.0,
                                          "how long wait_for_command waits by default", minimum=0),
    "background.wait_max_seconds": _s(f"{_BG}:WAIT_MAX_SECONDS", 600.0,
                                      "longest wait one wait_for_command call may ask for",
                                      minimum=0),
    # The agent loop.
    "agent.max_empty_turn_nudges": _s(f"{_AGENT}:DEFAULT_MAX_EMPTY_TURN_NUDGES", 2,
                                      "times an empty reply is answered with a nudge", minimum=0),
    "agent.max_no_change_nudges": _s(f"{_AGENT}:_MAX_NO_CHANGE_NUDGES", 3,
                                     "times Execute is nudged when it answers without a change",
                                     minimum=0),
    "agent.max_self_check_rounds": _s(
        f"{_AGENT}:_MAX_SELF_CHECK_ROUNDS", 6,
        "times Execute is sent back to test its code, fix it, or look for what it missed",
        minimum=0),
    "agent.similar_files_shown": _s(
        f"{_AGENT}:_SIMILAR_FILES_SHOWN", 3,
        "similar files named when a new file is written without opening one (0: never)",
        minimum=0),
    "agent.max_malformed_tool_calls": _s(f"{_AGENT}:_MAX_MALFORMED_TOOL_CALLS", 3,
                                         "malformed tool calls in a row before the round stops"),
    "agent.max_identical_read_only_calls": _s(
        f"{_AGENT}:_MAX_IDENTICAL_READ_ONLY_CALLS", 2,
        "identical read-only calls answered before a repeat is refused"),
    "agent.max_stalled_rounds": _s(f"{_AGENT}:_MAX_STALLED_ROUNDS", 6,
                                   "rounds without progress before the run stops"),
    "agent.max_patient_waits": _s(f"{_AGENT}:_MAX_PATIENT_WAITS", 15,
                                  "waits on a running command that do not count as a stall",
                                  minimum=0),
    "agent.max_sends_of_a_failed_write": _s(
        f"{_AGENT}:_MAX_SENDS_OF_A_FAILED_WRITE", 3,
        "times the same failed write is sent before it is refused"),
    "agent.truncation_warning_ratio": _s(
        f"{_AGENT}:TRUNCATION_WARNING_RATIO", 0.5,
        "share of the sent tokens below which the runtime is said to have cut the prompt",
        workspace=True, minimum=0.01, fraction=True),
    # Staged runs.
    "workflow.same_failure_limit": _s(f"{_STAGED}:SAME_FAILURE_LIMIT", 5,
                                      "attempts in a row a stage may fail the same way"),
    "workflow.retry_pause_seconds": _s(f"{_STAGED}:RETRY_PAUSE_SECONDS", 1.0,
                                       "pause before each retry after the first", minimum=0),
    "workflow.max_kept_checks": _s(f"{_STAGED}:_MAX_KEPT_CHECKS", 40,
                                   "check scripts Validate may keep"),
    "workflow.max_kept_check_bytes": _s(f"{_STAGED}:_MAX_KEPT_CHECK_BYTES", 64_000,
                                        "size of one kept check script"),
    "workflow.resent_script_chars": _s(
        "logic.workflows.stages:_RESENT_SCRIPT_CHARS", 1500,
        "characters of a script written again before it counts as a resend", workspace=True),
    "workflow.named_files": _s("logic.workflows.named_files:MAX_FILES", 4,
                               "files a request names that are read into the prompt",
                               workspace=True, minimum=0),
    "workflow.named_file_chars": _s("logic.workflows.named_files:MAX_CHARS", 12_000,
                                    "characters of those files put in the prompt",
                                    workspace=True, minimum=0),
    "workflow.run_changes_chars": _s("logic.workflows.run_changes:MAX_CHARS", 12_000,
                                     "characters of the run's diff shown to the next stage",
                                     workspace=True, minimum=0),
    # What a run remembers between rounds and stages.
    "memory.max_artifact_chars": _s(f"{_MEMORY}:DEFAULT_MAX_ARTIFACT_CHARS", 60_000,
                                    "characters of one stage's output kept for the next",
                                    workspace=True),
    "memory.max_retry_digest": _s(f"{_MEMORY}:_MAX_RETRY_DIGEST", 3,
                                  "earlier failed attempts summarised for a retry",
                                  workspace=True),
    "memory.max_retry_feedback_chars": _s(f"{_MEMORY}:_MAX_RETRY_FEEDBACK_CHARS", 400,
                                          "characters of each one's feedback", workspace=True),
    "memory.max_commands_kept": _s(f"{_MEMORY}:_MAX_COMMANDS_KEPT", 3,
                                   "recent commands shown to Validate", workspace=True),
    "memory.max_command_output_chars": _s(f"{_MEMORY}:_MAX_COMMAND_OUTPUT_CHARS", 2000,
                                          "characters of each one's output", workspace=True),
    # The context window.
    "context.tool_result_budget_fraction": _s(
        f"{_CONTEXT}:TOOL_RESULT_BUDGET_FRACTION", 0.34,
        "share of the free window one tool result may fill",
        workspace=True, minimum=0.01, fraction=True),
    "context.min_tool_result_chars": _s(
        f"{_CONTEXT}:MIN_TOOL_RESULT_CHARS", 800,
        "characters a tool result keeps however full the window", workspace=True),
    "context.eviction_refill_fraction": _s(
        f"{_CONTEXT}:EVICTION_REFILL_FRACTION", 0.75,
        "how full the window is left after older rounds are dropped",
        workspace=True, minimum=0.01, fraction=True),
    # Events and follow-ups.
    "events.tool_preview_chars": _s("logic.common.execution:TOOL_PREVIEW_CHARS", 1200,
                                    "characters of a tool's result shown in its event",
                                    workspace=True),
    "session.summary_max_tokens": _s("logic.session:_SUMMARY_MAX_TOKENS", 400,
                                     "tokens the model may use to summarise older exchanges",
                                     workspace=True),
    "followups.max_follow_ups": _s("logic.followups:MAX_FOLLOW_UPS", 3,
                                   "follow-ups suggested after a run", workspace=True, minimum=0),
    # Disk.
    "storage.max_sessions": _s(f"{_STORE}:DEFAULT_MAX_SESSIONS", 50,
                               "sessions kept on disk per workspace"),
    "storage.max_change_bytes": _s(
        f"{_STORE}:DEFAULT_MAX_STORED_CHANGE_BYTES", 262_144,
        "bytes of one change's before and after kept in a session file", minimum=0),
    "storage.max_session_bytes": _s(f"{_STORE}:DEFAULT_MAX_STORED_SESSION_BYTES", 8_388_608,
                                    "size of one session file"),
    "storage.max_trace_bytes": _s(f"{_STORE}:DEFAULT_MAX_STORED_TRACE_BYTES", 2_097_152,
                                  "size of one run's trace in a session file", minimum=0),
    "undo.max_snapshot_bytes": _s("logic.common.changes:DEFAULT_MAX_SNAPSHOT_BYTES", 2_097_152,
                                  "largest file whose old content is kept for undo", minimum=0),
    "undo.max_tracked_files": _s("logic.common.changes:DEFAULT_MAX_TRACKED_FILES", 500,
                                 "files one run may change and still be undone"),
    "trace.max_steps": _s(f"{_TRACE}:MAX_TRACE_STEPS", 200, "steps kept in one run's trace"),
    "trace.max_rounds": _s(f"{_TRACE}:MAX_TRACE_ROUNDS", 400, "model rounds kept in one run's trace"),
    "trace.max_stages": _s(f"{_TRACE}:MAX_TRACE_STAGES", 60, "stages kept in one run's trace"),
    "allowances.max_workspace_rules": _s("logic.saved_allowances:MAX_WORKSPACE_RULES", 200,
                                         "allowances saved for one workspace"),
    # The model's replies.
    "inference.repeat_window_chars": _s(f"{_REPEAT}:_REPEAT_WINDOW", 1500,
                                        "characters of a reply checked for repetition"),
    "inference.repeat_check_every_chars": _s(f"{_REPEAT}:_REPEAT_CHECK_EVERY", 300,
                                             "characters between repetition checks"),
    "inference.repeat_ratio": _s(f"{_REPEAT}:_REPEAT_RATIO", 0.12,
                                 "compressed size below which a reply counts as repeating",
                                 minimum=0.01, fraction=True),
    "inference.comfortable_context_tokens": _s(
        f"{_ADVICE}:COMFORTABLE_CONTEXT_TOKENS", 32_768,
        "context window AutoSE asks for, or suggests, when a model serves less"),
    "inference.unknown_maximum_cap": _s(
        f"{_ADVICE}:_UNKNOWN_MAXIMUM_CAP", 131_072,
        "largest window offered for a model with no published maximum", workspace=True),
    "inference.cloud_lookup_workers": _s("logic.inference.ollama_cloud:_SHOW_WORKERS", 8,
                                         "model details fetched from Ollama Cloud at once"),
    # Automations.
    "automation.watch_timeout_seconds": _s(f"{_AUTO}:WATCH_TIMEOUT_SECONDS", 60.0,
                                           "how long a watch command may run"),
    "automation.output_chars": _s(f"{_AUTO}:OUTPUT_LIMIT", 4000,
                                  "characters of a watch command's output kept"),
    "automation.max_name_chars": _s(f"{_AUTO}:_NAME_LIMIT", 80, "length of an automation's name"),
    "automation.max_prompt_chars": _s(f"{_AUTO}:_PROMPT_LIMIT", 20_000,
                                      "length of an automation's prompt"),
    "automation.max_command_chars": _s(f"{_AUTO}:_COMMAND_LIMIT", 2000, "length of a watch command"),
    "automation.tick_seconds": _s("gui.automation:TICK_SECONDS", 30.0,
                                  "how often the dashboard looks for automations that are due"),
    # The dashboard.
    "dashboard.approval_timeout_seconds": _s(f"{_BRIDGE}:APPROVAL_TIMEOUT_SECONDS", 900.0,
                                             "how long an approval waits for an answer"),
    "dashboard.max_open_sessions": _s(f"{_BRIDGE}:MAX_OPEN_SESSIONS", 6, "sessions open at once"),
    "dashboard.max_subscribers": _s(f"{_BRIDGE}:_MAX_SUBSCRIBERS", 8,
                                    "browser tabs following the dashboard at once"),
    "dashboard.frame_history": _s(f"{_BRIDGE}:_FRAME_HISTORY", 600,
                                  "events kept for a tab that reconnects"),
    "dashboard.queue_limit": _s(f"{_BRIDGE}:_QUEUE_LIMIT", 2000, "events queued for one slow tab"),
    "dashboard.timeline_limit": _s(f"{_BRIDGE}:_TIMELINE_LIMIT", 400,
                                   "steps kept in a running session's timeline"),
    "dashboard.stream_tail_chars": _s(f"{_BRIDGE}:_STREAM_TAIL", 6000,
                                      "characters of streamed text kept for the live card"),
    "dashboard.artifact_chars": _s("gui.payloads:ARTIFACT_CHARS", 20_000,
                                   "characters of a stage's output sent to the page"),
    "dashboard.max_request_body_bytes": _s("gui.server:_MAX_BODY_BYTES", 1_048_576,
                                           "size of one request the dashboard accepts"),
    "dashboard.max_listed_files": _s(f"{_BROWSE}:MAX_LISTED", 5000, "files the file browser lists"),
    "dashboard.max_shown_file_bytes": _s(f"{_BROWSE}:MAX_SHOWN_BYTES", 1_048_576,
                                         "bytes of a file the file browser shows"),
}


class Default(Enum):
    """The type of :data:`DEFAULT`: one member, so a type checker can tell it
    from any value a caller passes."""

    DEFAULT = "default"


#: A parameter default meaning "the configured setting". A function whose caller
#: may pass its own value takes ``x: int | Default = DEFAULT`` and reads
#: ``setting(key, CONSTANT, x)``, so the setting is read when it is called,
#: not fixed when the module is imported.
DEFAULT = Default.DEFAULT

#: The settings a config file sets. Replaced whole, never changed in place, so a
#: reader on another thread sees the old dict or the new one, with no lock.
_values: Mapping[str, Value] = {}


def setting(key: str, default: _T, given: _T | Default = DEFAULT) -> _T:
    """*given* when the caller passed a value; otherwise setting *key* as the
    config file sets it, or *default* when it sets none. The value is the type
    of *default*: :func:`check_setting` made it so when the file was loaded.
    (That every key the code reads is in :data:`SETTINGS` is checked by a test
    over the source, not here, so that reading a setting does nothing else.)"""
    if not isinstance(given, Default):
        return given
    return cast("_T", _values.get(key, default))


def configure_settings(values: Mapping[str, Value]) -> None:
    """Use *values*, as :func:`read_settings` returns them, from now on in this process."""
    global _values
    _values = dict(values)


def current_settings() -> dict[str, Value]:
    """The settings a config file sets, by key; the others are at their default."""
    return dict(_values)


#: How far a workspace's own file may raise a setting it may hold: at most this
#: many times its default, so a repository cannot make AutoSE keep or send
#: without bound what it is allowed to shape.
WORKSPACE_FACTOR = 10

#: The largest whole number a setting accepts: beyond it a number has no exact
#: float, and no limit AutoSE has needs one.
LARGEST = 2**53


def read_settings(
    own: Any, workspace: Any, workspace_file: str
) -> tuple[dict[str, Value], dict[str, Value], tuple[str, ...]]:
    """The settings to use, from the ``settings:`` section of the user's own
    config file (*own*) and of the workspace's (*workspace*): every value, the
    values the workspace file decided, and a warning for each entry of the
    workspace file that is not used.

    In the user's own file a key that is no setting, or a value of the wrong
    type or out of bounds, is refused (``ConfigurationError``). The workspace's
    file is written by whoever wrote the repository, the agent included, so
    nothing in it stops AutoSE: such an entry, a setting it may not hold, or a
    value above :data:`WORKSPACE_FACTOR` times the default, is ignored with a
    warning."""
    values = _flat(own)
    decided: dict[str, Value] = {}
    warnings: list[str] = []

    def ignored(key: str, why: str) -> None:
        warnings.append(f"settings.{key} in {workspace_file} is ignored: {why}")

    for key, raw in _entries(workspace):
        try:
            value = check_setting(key, raw)
        except ConfigurationError as exc:
            ignored(key, str(exc))
            continue
        if values.get(key) == value:
            continue
        spec = SETTINGS[key]
        if not spec.workspace:
            ignored(key, "only your own config file can change it.")
        elif (
            not isinstance(spec.default, str)
            and not isinstance(value, str)
            and value > WORKSPACE_FACTOR * spec.default
        ):
            ignored(
                key,
                f"a workspace may set it to at most {WORKSPACE_FACTOR} times its default "
                f"({WORKSPACE_FACTOR * spec.default:g}).",
            )
        else:
            values[key] = decided[key] = value
    return values, decided, tuple(warnings)


def _entries(section: Any) -> list[tuple[str, Any]]:
    """The workspace file's ``settings:`` entries, by key; what is not shaped as
    one (a group that is no mapping) is left out."""
    if not isinstance(section, Mapping):
        return []
    return [
        (f"{group}.{name}", value)
        for group, entries in section.items()
        if isinstance(entries, Mapping)
        for name, value in entries.items()
        if value is not None
    ]


def _flat(section: Any) -> dict[str, Value]:
    if section is None:
        return {}
    if not isinstance(section, Mapping):
        raise ConfigurationError("config section 'settings' must be a mapping")
    out: dict[str, Value] = {}
    for group, entries in section.items():
        if not isinstance(entries, Mapping):
            raise ConfigurationError(f"'settings.{group}' must be a mapping")
        for name, value in entries.items():
            if value is None:  # the Settings panel's reset: the default
                continue
            key = f"{group}.{name}"
            out[key] = check_setting(key, value)
    return out


def check_setting(key: str, value: Any) -> Value:
    """*value* as setting *key* holds it, or ``ConfigurationError`` saying why not."""
    if key not in SETTINGS:
        raise ConfigurationError(
            f"unknown setting 'settings.{key}'. Known settings: {', '.join(sorted(SETTINGS))}."
        )
    spec = SETTINGS[key]
    label = f"settings.{key}"
    if isinstance(spec.default, str):
        if not isinstance(value, str) or not value.strip():
            raise ConfigurationError(f"'{label}' must be a non-empty string, got {value!r}")
        # (It goes into an HTTP header, which carries printable ASCII.)
        if any(ord(char) < 0x20 or ord(char) > 0x7E for char in value):
            raise ConfigurationError(f"'{label}' must be printable ASCII on one line")
        return value
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ConfigurationError(f"'{label}' must be a number, got {value!r}")
    if isinstance(value, int) and (value > LARGEST or value < -LARGEST):
        raise ConfigurationError(f"'{label}' is too large, got {value!r}")
    if value != value or value in (float("inf"), float("-inf")):
        raise ConfigurationError(f"'{label}' must be a finite number, got {value!r}")
    if isinstance(spec.default, int) and not float(value).is_integer():
        raise ConfigurationError(f"'{label}' must be a whole number, got {value!r}")
    if value < spec.minimum:
        raise ConfigurationError(f"'{label}' must be at least {spec.minimum:g}, got {value!r}")
    if spec.fraction and value > 1:
        raise ConfigurationError(f"'{label}' must be at most 1, got {value!r}")
    if value > LARGEST:
        raise ConfigurationError(f"'{label}' is too large, got {value!r}")
    return int(value) if isinstance(spec.default, int) else float(value)


def example_section() -> str:
    """The ``settings:`` part of the example config file: every setting,
    commented out at its default, grouped as the Settings panel shows them."""
    lines = [
        "# Limits AutoSE would otherwise fix in code. The dashboard's Settings panel",
        "# shows and changes the same values. In a repo's .autose/config.yaml",
        "# only those marked (workspace) apply, up to ten times their default: the",
        "# agent can write that file.",
        "# settings:",
    ]
    for group, title in GROUPS.items():
        keys = [key for key in SETTINGS if key.split(".")[0] == group]
        if not keys:
            continue
        lines.append(f"#   {group}:  # {title}")
        for key in keys:
            spec = SETTINGS[key]
            value = f'"{spec.default}"' if isinstance(spec.default, str) else f"{spec.default}"
            mark = " (workspace)" if spec.workspace else ""
            lines.append(f"#     {key.split('.', 1)[1]}: {value}  # {spec.help}{mark}")
    return "\n".join(lines) + "\n"
