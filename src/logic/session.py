"""The public entry point every Adapter drives (DR-002).

A ``Session`` is what ``src/tui/`` and ``src/gui/`` talk to, and the only thing
they talk to. It owns the parts of a run that are computation rather than
presentation: which runtime and model to use, which tier a prompt gets and how
that ratchets, which workflow implements that tier, and what bounded history
carries between prompts.

An Adapter supplies three things and renders the rest: an :class:`EventSink`
to receive what happens, an :class:`ApprovalGate` to answer DR-012's
questions, and prompts. It never constructs an agent, a tool registry, or a
chat model itself — those are all behind this surface, which is what keeps two
interfaces behaving identically.
"""

from __future__ import annotations

import threading
import time
from collections.abc import Generator, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from urllib.parse import urlsplit

from .classifier import Classification, TaskClassifier
from .common.allowances import Allowance
from .common.approval import (
    ApprovalGate,
    ApprovalPolicy,
    AutoApproveGate,
    DenyingApprovalGate,
)
from .common.cancel import CancelToken
from .common.changes import (
    CHANGED_SINCE,
    ChangeJournal,
    FileChange,
    RevertReport,
    never_restorable,
)
from .common.context import MIN_USABLE_CONTEXT_TOKENS
from .common.events import CompositeEventSink, Event, EventSink, NullEventSink
from .common.memory import SessionMemory
from .common.processes import BY_RUN, ProcessManager
from .common.trace import RunTrace, TraceRecorder
from .common.workspace import Workspace
from .config import AutoSEConfig, key_from_elsewhere
from .connections import allowed_key, missing_key_message, provider_settings
from .credentials import CredentialStore, ProviderKey, mask_key
from .errors import (
    AutoSEError,
    ConfigurationError,
    InferenceError,
    MalformedToolCallError,
)
from .inference.base import ChatModel
from .inference.catalog import LoadedWindow, LoadedWindowReader, ModelInfo
from .inference.context_advice import (
    COMFORTABLE_CONTEXT_TOKENS,
    ContextAdvice,
    advise_context,
)
from .inference.discovery import DetectedRuntime, discover_local_runtimes
from .inference.registry import (
    available_providers,
    create_chat_model,
    create_model_catalog,
    get_provider,
    local_providers,
)
from .inference.settings import DEFAULT_PROVIDER, InferenceSettings, same_address
from .inference.types import Usage
from .limits import count_limit
from .persistence import (
    NullSessionStore,
    QueuedRequest,
    SessionRecord,
    SessionStore,
    TurnRecord,
    new_session_id,
)
from .prompt_overrides import PromptOverrides, format_prompt, resolve_prompt
from .saved_allowances import AllowanceFile
from .settings import setting
from .tiers import SPARK, TIER_SPECS, normalise_tier, ratchet
from .tuning import Tuning
from .workflows import (
    TERMINAL_REVIEW_CHANGES,
    ReviewChanges,
    UnavailableTierError,
    WorkflowOutcome,
    WorkflowRequest,
    available_tiers,
    create_workflow,
    supports_tier,
)
from .workflows.review import PlanReviewGate

__all__ = [
    "Session",
    "Turn",
    "RecordedModel",
    "SessionSetup",
    "setup_from_config",
    "setup_for_provider",
]

#: Tokens allowed for one rolling-summary compression call. Small on purpose:
#: this runs when history overflows, and it is condensing, not writing.
_SUMMARY_MAX_TOKENS = 400

SUMMARY_PROMPT = """\
Condense this conversation history into at most 8 short bullet points capturing
what was asked, what was decided, and what changed. Keep file paths and names
exact. Write only the bullets.

{history}
"""


@dataclass(frozen=True)
class Turn:
    """One completed prompt/answer exchange."""

    prompt: str
    answer: str
    tier: str
    stop_reason: str = "completed"
    usage: Usage = field(default_factory=Usage)
    #: How the tier was chosen, when it was classified rather than requested.
    classification: Classification | None = None
    artifacts: Mapping[str, str] = field(default_factory=dict)
    files_changed: tuple[str, ...] = ()
    #: Every file this turn wrote, with the content either side of the change
    #: (DR-024). Carrying both halves on the turn is what makes the change
    #: reviewable as a diff and revertible after the run has finished.
    changes: tuple[FileChange, ...] = ()
    #: The requirements ledger as it stood when the turn ended (DR-038).
    requirements: tuple[dict[str, str], ...] = ()
    #: The stages it went through and every loop-back (see
    #: ``WorkflowOutcome.route``).
    route: tuple[dict[str, str], ...] = ()
    #: Changes an undo put back. Kept, not dropped, so the record still shows
    #: what the run wrote and that it was reverted; ``changes`` holds only
    #: what is still in the workspace, which is what the next undo reverts.
    undone: tuple[FileChange, ...] = ()
    #: What the turn did step by step: tool calls, notable moments, model
    #: rounds and stage times (DR-055). ``None`` for a turn stored before
    #: traces were kept.
    trace: RunTrace | None = None

    @property
    def succeeded(self) -> bool:
        return self.stop_reason == "completed"

    @property
    def changed_anything(self) -> bool:
        return bool(self.changes)


@dataclass(frozen=True)
class RecordedModel:
    """What became of the provider and model a stored session used (DR-058).

    Returned by :meth:`Session.return_to_recorded_model` when the record named
    something other than what the session was opened on.
    """

    provider: str
    model: str
    restored: bool
    #: Why the session stayed where it was, as the end of a sentence; empty
    #: when it went back.
    reason: str = ""
    #: The models the provider listed while it was checked, for a picker.
    models: tuple[ModelInfo, ...] = ()
    #: The sentence ``provider_not_restored`` carried; empty when it went back.
    notice: str = ""


@dataclass(frozen=True)
class SessionSetup:
    """The result of working out what to run against, before a session starts.

    Separated from :class:`Session` so an Adapter can *show* the outcome of
    discovery — which runtimes answered, which models each serves, what needs
    choosing — and let the user adjust it before anything is committed to.
    """

    config: AutoSEConfig
    runtimes: tuple[DetectedRuntime, ...] = ()
    inference: InferenceSettings | None = None
    model_info: ModelInfo | None = None
    #: Non-fatal things the user should know: no runtime found, a chosen model
    #: that cannot tool-call, an endpoint that answered but serves nothing.
    warnings: tuple[str, ...] = ()

    @property
    def is_ready(self) -> bool:
        return self.inference is not None and self.inference.is_ready

    @property
    def available_models(self) -> tuple[ModelInfo, ...]:
        if self.inference is None:
            return ()
        runtime = self.runtime_for(self.inference.base_url)
        return runtime.models if runtime else ()

    def runtime_for(self, base_url: str) -> DetectedRuntime | None:
        return next(
            (runtime for runtime in self.runtimes if runtime.base_url == base_url), None
        )

    def with_model(self, name: str) -> SessionSetup:
        """Select a different model, carrying its published context limit."""
        if self.inference is None:
            raise ConfigurationError("no inference endpoint has been resolved yet")
        info = next(
            (model for model in self.available_models if model.name == name), None
        )
        inference, info = adopt_context_window(
            self.inference.with_model(name),
            info,
            explicit=self.config.inference.context_limit,
        )
        return replace(
            self,
            inference=inference,
            model_info=info,
            warnings=_capability_warnings(
                info, inference.provider, floor=self.config.tuning.context.usable_floor()
            ),
        )


def _raise_it(advice: ContextAdvice) -> str:
    """The remedy as a sentence: AutoSE's own setting, or the runtime's (DR-035)."""
    if advice.level == "blocking" and advice.recommended is None and advice.maximum:
        # No window this model supports is enough (#29).
        return (
            f" The model supports at most {advice.maximum:,} tokens: pick a model "
            "with a larger window."
        )
    if not advice.remedy or advice.recommended is None:
        return ""
    if advice.adjustable:
        return (
            f" Raise it to {advice.recommended:,} from the dashboard's CTX panel, "
            f"or with `inference.context_limit: {advice.recommended}` in "
            ".autose/config.yaml."
        )
    return f" Raise it: `{advice.remedy}`."


def serves_requested_window(provider: str) -> bool:
    """Whether *provider* serves the window a request asks for (DR-035)."""
    registered = available_providers().get((provider or "").strip().lower())
    return bool(registered and registered.serves_requested_window)


def adopt_context_window(
    inference: InferenceSettings,
    info: ModelInfo | None,
    *,
    explicit: int | None,
) -> tuple[InferenceSettings, ModelInfo | None]:
    """Decide the window to budget against, and to request where that works.

    For a runtime that only serves what it was started with, that is the
    configured limit or else the window it reports (DR-010, DR-022). For one
    that serves what a request asks for (DR-035), AutoSE chooses: the
    configured limit; else the window the runtime reports, when that is at
    least comfortable; else a comfortable window, capped by the model's maximum
    — never the runtime's 4,096 default. The returned :class:`ModelInfo` then
    describes the window that will be served, not the one last observed.
    """
    if not serves_requested_window(inference.provider):
        if explicit:
            return inference.with_context_limit(explicit), info
        if info is not None and info.context_length:
            return inference.with_context_limit(info.context_length), info
        return inference, info
    maximum = info.max_context_length if info is not None else None
    comfortable = setting("inference.comfortable_context_tokens", COMFORTABLE_CONTEXT_TOKENS)
    if explicit:
        window = explicit
    elif (
        info is not None
        and info.context_length
        and info.context_length >= comfortable
    ):
        window = info.context_length
    else:
        window = comfortable
    if maximum:
        window = min(window, maximum)
    if info is None:
        return inference.with_context_limit(window), None
    observed = info.context_length_measured and info.context_length == window
    return inference.with_context_limit(window), replace(
        info,
        context_length=window,
        context_length_measured=True,
        # Measured at a different window, the GPU share says nothing about
        # this one; it is re-read after the next request loads the model.
        gpu_fraction=info.gpu_fraction if observed else None,
    )


def setup_from_config(config: AutoSEConfig, *, discover: bool = True) -> SessionSetup:
    """Resolve what to run against: explicit configuration first, then discovery.

    DR-015: a user who has already configured a model is never probed, and a
    user who has not is never asked for values AutoSE can find out.
    """
    configured = config.inference

    missing_key = _missing_key_warning(configured)
    if missing_key:
        # DR-036: a hosted provider with no key can list nothing and run
        # nothing. Say so now, rather than open a session that fails its first
        # request with a 401.
        return SessionSetup(
            config=config,
            inference=configured.with_model(""),
            warnings=(missing_key,),
        )

    if configured.is_ready:
        # Fully configured. Enumerate anyway when we cheaply can, so the model
        # picker and the real context limit are still available — but never
        # let a failed enumeration block a run that was explicitly set up.
        runtime = _enumerate(configured)
        info = runtime.model(configured.model) if runtime else None
        inference, info = adopt_context_window(
            configured, info, explicit=configured.context_limit
        )
        return SessionSetup(
            config=config,
            runtimes=(runtime,) if runtime else (),
            inference=inference,
            model_info=info,
            warnings=_capability_warnings(
                info, inference.provider, floor=config.tuning.context.usable_floor()
            ),
        )

    if not discover:
        return SessionSetup(
            config=config,
            inference=configured,
            warnings=("no model selected, and discovery was disabled",),
        )

    if _names_an_endpoint(configured):
        # DR-015: explicit configuration bypasses probing. A configured
        # provider or address with no model is asked what it serves; the
        # session never moves to some other local runtime, which would run the
        # work elsewhere and hand it the key configured for this endpoint
        # (GHSA-c5j5-hcg8-fwqh).
        return _setup_on_named_endpoint(config, configured)

    runtimes = discover_local_runtimes(timeout=configured.discovery_timeout)
    # A shared server is never picked on the user's behalf: it sends their
    # requests and files off the machine, so it is offered, and chosen once.
    usable = next(
        (r for r in runtimes if r.usable and not get_provider(r.provider).shared), None
    )
    if usable is None:
        offer = shared_offer(runtimes)
        return SessionSetup(
            config=config,
            runtimes=runtimes,
            inference=configured,
            warnings=(
                _shared_offer_message(offer) if offer else _no_runtime_message(runtimes),
            ),
        )

    inference = replace(
        usable.settings(),
        # A key is for the provider it was configured for, never another.
        api_key=configured.api_key
        if usable.provider == configured.provider.strip().lower()
        else "",
        temperature=configured.temperature,
        timeout=configured.timeout,
        discovery_timeout=configured.discovery_timeout,
    )
    info = usable.model(inference.model)
    inference, info = adopt_context_window(
        inference, info, explicit=configured.context_limit
    )
    return SessionSetup(
        config=config,
        runtimes=runtimes,
        inference=inference,
        model_info=info,
        warnings=_capability_warnings(
            info, inference.provider, floor=config.tuning.context.usable_floor()
        ),
    )


def _names_an_endpoint(configured: InferenceSettings) -> bool:
    """Whether configuration named a provider or address of its own, rather
    than leaving both at the local default discovery starts from."""
    default = InferenceSettings()
    return (configured.provider or "").strip().lower() != DEFAULT_PROVIDER or (
        configured.base_url or ""
    ).strip().rstrip("/") != default.base_url.rstrip("/")


def _setup_on_named_endpoint(
    config: AutoSEConfig, configured: InferenceSettings
) -> SessionSetup:
    """The configured endpoint and the first model it lists; if it lists
    none, the endpoint with no model and a warning saying where it looked."""
    runtime = _enumerate(configured)
    if runtime is None or not runtime.models:
        return SessionSetup(
            config=config,
            runtimes=(runtime,) if runtime is not None else (),
            inference=configured,
            warnings=(
                f"no model selected, and {configured.provider} at "
                f"{configured.base_url} listed none"
                + ("" if runtime is not None else " (nothing answered)")
                + "; set inference.model, or pick one once it answers",
            ),
        )
    chosen = configured.with_model(runtime.models[0].name)
    info = runtime.model(chosen.model)
    inference, info = adopt_context_window(chosen, info, explicit=configured.context_limit)
    return SessionSetup(
        config=config,
        runtimes=(runtime,),
        inference=inference,
        model_info=info,
        warnings=_capability_warnings(
            info, inference.provider, floor=config.tuning.context.usable_floor()
        ),
    )


def setup_for_provider(
    config: AutoSEConfig,
    provider: str,
    model: str,
    *,
    base_url: str | None = None,
    credentials: CredentialStore | None = None,
) -> SessionSetup:
    """Resolve *model* on *provider* as the start of new sessions (DR-036).

    The dashboard's "default for new sessions": the same resolution as an
    explicitly configured run, for a provider and model chosen at runtime.
    Refuses, with a :class:`ConfigurationError`, a provider that needs a key
    and has none.
    """
    inference = provider_settings(
        config.inference,
        provider,
        model,
        base_url=base_url,
        credentials=credentials,
        keyless=config.keyless_addresses(),
    )
    runtime = _enumerate(inference)
    info = runtime.model(model) if runtime else None
    inference, info = adopt_context_window(
        inference,
        info,
        # A configured window is for the configured provider; a different
        # provider starts from its own (DR-035).
        explicit=(
            config.inference.context_limit
            if inference.provider == config.inference.provider
            else None
        ),
    )
    return SessionSetup(
        config=config,
        runtimes=(runtime,) if runtime else (),
        inference=inference,
        model_info=info,
        warnings=_capability_warnings(
            info, inference.provider, floor=config.tuning.context.usable_floor()
        ),
    )


def failure_message(exc: BaseException) -> str:
    """What a turn that raised shows as its answer (#9).

    AutoSE's own errors are written for the user; anything else is a bug, where
    the type name (``KeyError: 'stage'``) is often the only useful clue.

    A reply the runtime could not use is the exception: its message is what
    the model is told, advice for the model, so its words for the person are
    shown when it has them (#123).
    """
    if isinstance(exc, MalformedToolCallError) and exc.reason.strip():
        return f"The model's reply was stopped: {exc.reason.strip()}."
    return str(exc) if isinstance(exc, AutoSEError) else f"{type(exc).__name__}: {exc}"


def failure_stop_reason(exc: BaseException) -> str:
    """The stop reason a turn that raised is recorded with (#9).

    ``inference_failed`` for a model call that kept failing (DR-082: every
    network failure is an :class:`InferenceError` by the time it gets here),
    ``error`` for anything else. Neither is a success (DR-009).
    """
    return "inference_failed" if isinstance(exc, InferenceError) else "error"


class Session:
    """One interactive session: bounded history, a tier ratchet, and dispatch."""

    def __init__(
        self,
        *,
        inference: InferenceSettings,
        workspace: Workspace,
        events: EventSink | None = None,
        approval_gate: ApprovalGate | None = None,
        model_info: ModelInfo | None = None,
        default_tier: str = SPARK,
        auto_classify: bool = True,
        tuning: Tuning | None = None,
        prompt_overrides: PromptOverrides | None = None,
        require_edit_approval: bool = False,
        store: SessionStore | None = None,
        session_id: str = "",
        credentials: CredentialStore | None = None,
        configured_window: int | None = None,
        key_elsewhere: str = "",
        key_withheld: bool = False,
        keyless: Mapping[str, str] | None = None,
    ) -> None:
        self._inference = inference.require_model()
        #: Addresses a workspace file chose, each with the only key that may
        #: go to it; an address followed from a session record that is not
        #: its provider's usual one joins them (GHSA-c5j5-hcg8-fwqh).
        self._keyless: dict[str, str] = dict(keyless or {})
        #: Where a key for a provider switched to mid-session comes from (DR-036).
        self._credentials = credentials or CredentialStore()
        #: The start-up provider's key from outside the credentials file
        #: (``AUTOSE_API_KEY``), what a removed key falls back to (DR-058).
        #: Never logged or displayed.
        self._key_elsewhere = key_elsewhere
        #: The key in use, followed as the credentials file changes (DR-058).
        self._key = ProviderKey(
            self._credentials,
            self._inference.provider,
            self._inference.api_key,
            elsewhere=key_elsewhere,
            pinned=key_withheld
            or allowed_key(self._inference.base_url, self._keyless) is not None,
        )
        self._workspace = workspace
        # DR-055: every event of a turn also reaches the turn's trace, so what
        # it did is kept with it whichever Adapter is driving.
        self._trace = TraceRecorder()
        self._events = CompositeEventSink(events or NullEventSink(), self._trace)
        # DR-012: no gate means refuse, never means run unreviewed.
        self._approval_gate = approval_gate or DenyingApprovalGate()
        # DR-024: file edits are journalled and revertible by default; a
        # workspace that would rather be asked first opts in here.
        self._approval_policy = ApprovalPolicy.resolve(
            require_edit_approval=require_edit_approval
        )
        self._model_info = model_info
        #: Asked to approve the plan before Execute (DR-045); ``None`` skips it.
        self._plan_review: PlanReviewGate | None = None
        #: How a stop says to review or revert the files it changed, in the
        #: driving Adapter's words (DR-045, #105).
        self._review_changes: ReviewChanges = TERMINAL_REVIEW_CHANGES
        #: A window the user picked this session (DR-035), kept across a
        #: model switch; ``None`` lets each model get the chosen default.
        self._chosen_window: int | None = None
        #: ``inference.context_limit`` from configuration: as much a choice as
        #: one made in the picker, so a loaded window never overrides it (DR-059).
        self._configured_window = configured_window
        #: The provider that window was configured for: the one this session
        #: starts on. Another provider switched to starts from its own window.
        self._configured_provider = inference.provider
        #: Its address: the server the key from elsewhere was given for.
        self._configured_base_url = inference.base_url
        #: Whether the window in use was matched to the one the runtime already
        #: had the model loaded with, rather than chosen (DR-059).
        self._window_matched = False
        self._model: ChatModel = create_chat_model(self._inference)
        self._turns: list[Turn] = []
        # DR-021: a repo's `.autose/config.yaml` tuning/prompts apply to every
        # component this session builds — a default `Tuning()` reproduces the
        # values that used to be hardcoded, so an unconfigured repo is unaffected.
        self._tuning = tuning or Tuning()
        self._prompt_overrides = prompt_overrides
        self._memory = SessionMemory(
            compress=self._compress_history,
            max_verbatim=self._tuning.session.max_history_exchanges,
            max_summary_chars=self._tuning.session.max_summary_chars,
            max_exchange_chars=self._tuning.session.max_exchange_chars,
        )
        self._tier: str = normalise_tier(default_tier, fallback=SPARK)
        self._usage = Usage()
        # DR-026: no store means nothing is written, which is the default. A
        # store that fails is still not an error — it records the problem and
        # the session carries on.
        self._store: SessionStore = store or NullSessionStore()
        self._id = session_id or new_session_id()
        # DR-056, DR-057: one save at a time. An Adapter saves a changed queue
        # or rule from its own thread while a turn may be saving on another,
        # and two writes of one session file at once can leave neither on disk.
        self._save_lock = threading.Lock()
        #: Requests waiting to run here, as the Adapter last handed them over
        #: (DR-056). The Adapter decides when one starts; the session only
        #: keeps them with its record, so a restart does not lose them.
        self._queued: tuple[QueuedRequest, ...] = ()
        self._classifier = TaskClassifier(
            self._model,
            context_limit=self.context_limit(),
            tuning=self._tuning.classifier,
            prompt_overrides=self._prompt_overrides,
        )
        self._created_at = time.time()
        #: A name the person gave this session, if any.
        self._name = ""
        # DR-057: the session's own "always allow" rules, saved with it, and
        # what reopening it could not restore. The adapters hold the live set
        # and hand every change here; the file that seals them is opened only
        # when there is a rule to seal or check.
        self._allowances: tuple[Allowance, ...] = ()
        self._dropped_allowances: tuple[str, ...] = ()
        self._allowance_file: AllowanceFile | None = None
        #: Whether this session has a file on disk (saved, or reopened from
        #: one): a change to its rules must then be saved at once, even when
        #: it has no turns, or reopening would bring back a rule taken back.
        self._on_disk = False
        # DR-030: one token for the session's lifetime, cleared at the start of
        # every turn. One rather than one-per-turn because an Adapter wires it
        # up once — the dashboard's Stop button holds a reference, the TUI's
        # signal handler closes over it — and a request that arrives between
        # turns must not silently kill the next one.
        self._cancel = CancelToken()
        #: When False, every prompt uses the session's current tier as-is.
        self.auto_classify = auto_classify
        # DR-062: what this session's runs started in the background. One per
        # session, telling the session's own sink, so an Adapter attributes a
        # process to the session that started it and `close` stops it.
        self._processes = ProcessManager(events=self._events)

    # -- construction ---------------------------------------------------

    @classmethod
    def from_setup(
        cls,
        setup: SessionSetup,
        *,
        events: EventSink | None = None,
        approval_gate: ApprovalGate | None = None,
        default_tier: str = SPARK,
        auto_classify: bool = True,
        store: SessionStore | None = None,
        resume: SessionRecord | None = None,
        credentials: CredentialStore | None = None,
    ) -> Session:
        if setup.inference is None or not setup.inference.is_ready:
            raise ConfigurationError(
                "cannot start a session before a runtime and model are resolved"
            )
        gate = approval_gate
        if gate is None and setup.config.auto_approve:
            gate = AutoApproveGate(
                authorized_by=setup.config.auto_approve_authorized_by
            )
        session = cls(
            inference=setup.inference,
            workspace=Workspace.at(setup.config.resolve_workspace_root()),
            events=events,
            approval_gate=gate,
            model_info=setup.model_info,
            default_tier=default_tier,
            auto_classify=auto_classify,
            tuning=setup.config.tuning,
            prompt_overrides=setup.config.prompt_overrides,
            require_edit_approval=setup.config.require_edit_approval,
            store=store,
            session_id=resume.id if resume is not None else "",
            credentials=credentials,
            configured_window=_configured_window(setup),
            key_elsewhere=key_from_elsewhere(
                setup.config, setup.inference.provider, setup.inference.base_url
            ),
            key_withheld=setup.config.key_withheld
            and setup.inference.provider == setup.config.inference.provider
            and setup.inference.base_url == setup.config.inference.base_url,
            keyless=setup.config.keyless_addresses(),
        )
        if resume is not None:
            session.restore(resume)
        return session

    # -- introspection ---------------------------------------------------

    @property
    def inference(self) -> InferenceSettings:
        return self._inference

    @property
    def workspace(self) -> Workspace:
        return self._workspace

    @property
    def model_info(self) -> ModelInfo | None:
        return self._model_info

    @property
    def tier(self) -> str:
        """The session's effective tier — the highest reached so far (DR-003)."""
        return self._tier

    @property
    def history(self) -> tuple[Turn, ...]:
        return tuple(self._turns)

    @property
    def cancel_token(self) -> CancelToken:
        """The stop signal the running turn watches (DR-030)."""
        return self._cancel

    @property
    def stop_requested(self) -> bool:
        return self._cancel.requested

    def clear_stop(self) -> None:
        """Clear the stop token now, for a turn about to start (DR-030).

        For an Adapter that installs a stop handler around the turn: it
        clears first, then installs the handler, then starts the turn with
        ``stop_armed=True``. A stop asked between the handler going in and the
        turn starting then stands, where ``stream``'s own clear would wipe it
        after the handler had already said it was stopping (#96).
        """
        self._cancel.clear()

    def request_stop(self, reason: str = "") -> bool:
        """Ask the running turn to stop at its next safe point (DR-030).

        Returns whether this was the first such request, which is how an
        Adapter decides whether to escalate: a second ctrl-c means the user
        does not want to wait for the current round to finish.

        Safe to call from another thread — that is the dashboard's only route
        — and safe to call when nothing is running, since the next turn clears
        the token before it starts.
        """
        first = self._cancel.request(reason)
        if first:
            self._emit(
                "stop_requested",
                reason or "stopping at the next safe point",
                reason=reason,
            )
        return first

    @property
    def memory(self) -> SessionMemory:
        return self._memory

    @property
    def usage(self) -> Usage:
        return self._usage

    @property
    def approval_policy(self) -> ApprovalPolicy:
        return self._approval_policy

    @property
    def session_id(self) -> str:
        return self._id

    @property
    def store(self) -> SessionStore:
        return self._store

    @property
    def processes(self) -> ProcessManager:
        """The commands this session's runs started in the background (DR-062)."""
        return self._processes

    def close(self, *, wait: bool = True) -> None:
        """Stop everything this session started in the background, and let
        nothing more start there (DR-062).

        What an Adapter calls when the session leaves it — closed on the
        dashboard, or the terminal app exiting. With *wait*, returns once
        every process has gone; without, the SIGKILL that follows a slow
        SIGTERM happens on its own thread. Safe to call more than once.
        """
        self._processes.stop_all(wait=wait)

    def snapshot(self) -> SessionRecord:
        """This session as plain data, ready to store (DR-026).

        Only what a session already promoted: the distilled `(prompt, answer)`
        pairs and the rolling summary, never a tool transcript or an
        intermediate stage artifact. DR-004's boundary applies to the durable
        copy exactly as it applies to the live one.
        """
        # Read once: the dashboard may change the rules from another thread
        # while this runs, and a seal over other rules than the ones saved
        # beside it would drop them all on reopening (DR-057).
        allowances = self._allowances
        return SessionRecord(
            id=self._id,
            workspace=str(self._workspace.root),
            updated_at=time.time(),
            created_at=self._created_at,
            provider=self._inference.provider,
            base_url=self._inference.base_url,
            model=self._inference.model,
            tier=self._tier,
            name=self._name,
            queue=self._queued,
            summary=self._memory.summary,
            verbatim=tuple(
                (exchange.prompt, exchange.answer)
                for exchange in self._memory.exchanges
            ),
            prompt_tokens=self._usage.prompt_tokens,
            completion_tokens=self._usage.completion_tokens,
            turns=tuple(
                TurnRecord(
                    prompt=turn.prompt,
                    answer=turn.answer,
                    tier=turn.tier,
                    stop_reason=turn.stop_reason,
                    prompt_tokens=turn.usage.prompt_tokens,
                    completion_tokens=turn.usage.completion_tokens,
                    files_changed=turn.files_changed,
                    changes=turn.changes,
                    requirements=turn.requirements,
                    route=turn.route,
                    undone=turn.undone,
                    trace=turn.trace,
                )
                for turn in self._turns
            ),
            allowances=tuple((item.tool, item.pattern) for item in allowances),
            allowances_seal=(
                self._allowances_file().seal(self._id, allowances) if allowances else ""
            ),
        )

    def restore(self, record: SessionRecord) -> None:
        """Adopt a stored session's history, tier and tally (DR-026).

        The tier goes through the ratchet rather than being assigned, so
        resuming a `craft` session cannot silently drop to `spark` — and a
        session already higher than the record is not pulled down (DR-003).
        """
        self._id = record.id
        self._created_at = record.created_at or self._created_at
        self._name = record.name
        self._queued = record.queue
        self._on_disk = True
        # DR-057: only rules this machine sealed, and only those today's rules
        # would still offer.
        self._allowances, self._dropped_allowances = (
            self._allowances_file().restore(
                record.id, record.allowances, record.allowances_seal
            )
            if record.allowances
            else ((), ())
        )
        self._turns = [
            Turn(
                prompt=item.prompt,
                answer=item.answer,
                tier=item.tier,
                stop_reason=item.stop_reason,
                usage=Usage(
                    prompt_tokens=item.prompt_tokens,
                    completion_tokens=item.completion_tokens,
                ),
                files_changed=item.files_changed,
                changes=item.changes,
                requirements=item.requirements,
                route=item.route,
                undone=item.undone,
                trace=item.trace,
            )
            for item in record.turns
        ]
        self._memory.restore(record.summary, record.verbatim)
        self._usage = Usage(
            prompt_tokens=record.prompt_tokens,
            completion_tokens=record.completion_tokens,
        )
        if record.tier:
            self._tier = ratchet(self._tier, record.tier)
        self._emit(
            "session_resumed",
            record.id,
            session_id=record.id,
            turns=len(self._turns),
            tier=self._tier,
        )

    @property
    def name(self) -> str:
        """The name the person gave this session; empty when none."""
        return self._name

    def rename(self, name: str) -> None:
        """Name the session (empty clears it) and save the name with it."""
        self._name = " ".join(name.split())[:80]
        self.persist()

    def persist(self) -> None:
        """Write the session out. Never raises — a failed save is not a failed run."""
        try:
            with self._save_lock:
                self._on_disk = True
                self._store.save(self.snapshot())
        except Exception as exc:  # noqa: BLE001 - see docstring
            self._emit("session_save_failed", str(exc), error=str(exc))

    @property
    def queued(self) -> tuple[QueuedRequest, ...]:
        """The requests waiting to run here, oldest first (DR-056)."""
        return self._queued

    def keep_queue(self, items: Iterable[QueuedRequest]) -> None:
        """Hold what waits to run next, and save it with the session (DR-056).

        Called by an Adapter every time its queue changes, so what is on disk
        is never behind what is on screen. Safe beside a running turn: the
        record written is the session as of its last finished turn, plus this
        queue, and the turn's own save is serialised with it. An unchanged
        queue (a clear of nothing, a resume with nothing waiting) writes
        nothing, so a fresh session is not put on disk before it has run.
        """
        queued = tuple(items)
        if queued == self._queued:
            return
        self._queued = queued
        self.persist()

    @property
    def allowances(self) -> tuple[Allowance, ...]:
        """This session's own "always allow" rules (DR-048, DR-057)."""
        return self._allowances

    @property
    def dropped_allowances(self) -> tuple[str, ...]:
        """Saved rules reopening did not restore, each with why (DR-057)."""
        return self._dropped_allowances

    def keep_allowances(self, allowances: Iterable[Allowance]) -> None:
        """Hold *allowances* as this session's rules, and save them with it.

        Saved at once when the session is already on disk, with or without
        turns (clearing the history leaves the file). One never saved is not
        saved just for this: its rules go with its first turn.
        """
        self._allowances = tuple({item.key: item for item in allowances}.values())
        if self._on_disk or self._turns or self._name:
            self.persist()

    def _allowances_file(self) -> AllowanceFile:
        if self._allowance_file is None:
            self._allowance_file = AllowanceFile.for_workspace(self._workspace.root)
        return self._allowance_file

    @property
    def last_changes(self) -> tuple[FileChange, ...]:
        """What the turn ``/undo`` would revert still holds: the most recent
        turn with a change undo could put back, else the most recent that wrote."""
        index = self._turn_to_undo()
        return self._turns[index].changes if index is not None else ()

    @property
    def undo_turn(self) -> int | None:
        """The run ``/undo`` would revert, as an index into the history (#102)."""
        return self._turn_to_undo()

    @property
    def implemented_tiers(self) -> tuple[str, ...]:
        return available_tiers()

    @property
    def context_floor(self) -> int:
        """The window a turn is refused below; ``0`` when the floor is off.

        Every verdict shown about the window is judged against it (#180).
        """
        return self._tuning.context.usable_floor()

    def context_limit(self) -> int | None:
        if self._inference.context_limit:
            return self._inference.context_limit
        return self._model_info.context_length if self._model_info else None

    def available_models(self) -> tuple[ModelInfo, ...]:
        """Re-enumerate the current endpoint. Empty if it cannot be reached."""
        try:
            return tuple(create_model_catalog(self._inference).list_models())
        except Exception:  # noqa: BLE001 - enumeration is a convenience
            return ()

    # -- mutation ---------------------------------------------------------

    def select_model(
        self,
        name: str,
        *,
        provider: str | None = None,
        base_url: str | None = None,
    ) -> None:
        """Switch models mid-session, adopting the new model's context limit.

        With *provider* (and optionally *base_url*) the switch may cross to any
        registered provider — local or hosted — for this session only (DR-036);
        see :meth:`use_provider`.
        """
        current = self._inference
        if (provider and provider.strip().lower() != current.provider.lower()) or (
            base_url and base_url.strip().rstrip("/") != current.base_url
        ):
            self.use_provider(provider or current.provider, name, base_url=base_url)
            return
        info = next(
            (model for model in self.available_models() if model.name == name), None
        )
        inference, info = adopt_context_window(
            self._inference.with_model(name),
            info,
            explicit=self._explicit_window(self._inference.provider),
        )
        self._inference = inference.require_model()
        self._model_info = info
        self._window_matched = False
        self._rebuild_model()
        self._emit(
            "model_selected",
            name,
            model=name,
            provider=self._inference.provider,
            base_url=self._inference.base_url,
        )

    def use_provider(
        self,
        provider: str,
        model: str,
        *,
        base_url: str | None = None,
        listed: Sequence[ModelInfo] | None = None,
        recorded: bool = False,
    ) -> None:
        """Run this session's next request on *model* at *provider* (DR-036).

        Rebuilds the inference settings — the address (the given one, else the
        provider's conventional one), the key from the credentials file or the
        provider's environment variable — decides the window afresh for the
        new model (DR-035), and rebuilds the chat model. Other open sessions,
        and the default for new ones, are untouched.

        Refuses with :class:`ConfigurationError`, changing nothing, when the
        provider is unknown, has no address, or needs a key and has none.
        *listed* is the provider's models when the caller has just listed them,
        so they are not asked for twice. *recorded* says *base_url* came from a
        session record: unless it is the provider's usual address, no key goes
        to it, now or later (GHSA-c5j5-hcg8-fwqh).
        """
        previous = self._inference
        keyless = dict(self._keyless)
        if recorded and base_url and not _usual_address(provider, base_url):
            keyless.setdefault(base_url.strip().rstrip("/").lower(), "")
        settings = provider_settings(
            previous,
            provider,
            model,
            base_url=base_url,
            credentials=self._credentials,
            keyless=keyless,
        ).require_model()
        if listed is None:
            try:
                listed = create_model_catalog(settings).list_models()
            except Exception:  # noqa: BLE001 - a listing is a convenience here too
                listed = ()
        info = next((entry for entry in listed if entry.name == model), None)
        inference, info = adopt_context_window(
            settings,
            info,
            # A window picked on one runtime means nothing to another that only
            # serves what it was started with (DR-022).
            explicit=self._explicit_window(settings.provider),
        )
        self._inference = inference
        self._model_info = info
        self._keyless = keyless
        pinned = allowed_key(inference.base_url, keyless) is not None
        self._key = ProviderKey(
            self._credentials,
            inference.provider,
            inference.api_key,
            # Back on the start-up provider at its address, a removed key
            # still falls back to the one from elsewhere (DR-058); at another
            # address it is not that server's (GHSA-m4wq-v2vg-x428).
            elsewhere=self._key_elsewhere
            if inference.provider.lower() == self._configured_provider.lower()
            and same_address(inference.base_url, self._configured_base_url)
            and not pinned
            else "",
            # At an address a workspace file or record chose, a key saved
            # later is not picked up either.
            pinned=pinned,
        )
        self._window_matched = False
        self._rebuild_model()
        self._emit(
            "model_selected",
            model,
            model=model,
            provider=inference.provider,
            base_url=inference.base_url,
            previous_provider=previous.provider,
        )

    def return_to_recorded_model(self, record: SessionRecord) -> RecordedModel | None:
        """Go back to the provider and model *record* was using (DR-058).

        Called on a session just opened on the default for new sessions.
        ``None`` when the record names nothing else. On the provider the
        session is already on, the current address is kept rather than the
        recorded one: the default may have moved (an SSH tunnel on another
        port), and the old address may be dead. Otherwise the switch happens
        only when the provider is registered, has a key if it needs one, and
        answers with the model among those it offers — one listing, bounded
        by the discovery timeout. If not, the session stays where it is and
        ``provider_not_restored`` says why, once.
        """
        provider = (record.provider or "").strip().lower()
        model = (record.model or "").strip()
        current = self._inference
        if not provider or not model:
            return None
        if provider == current.provider.lower() and model == current.model:
            return None
        same = provider == current.provider.lower()
        try:
            settings = provider_settings(
                current,
                provider,
                model,
                base_url=None
                if same
                else _recorded_address(
                    provider,
                    record.base_url,
                    keyed=bool(self._credentials.usable(provider)),
                ),
                credentials=self._credentials,
                keyless=self._keyless,
            )
        except ConfigurationError as exc:
            return self._stay(
                provider, model, _unusable_reason(provider, exc, self._credentials)
            )
        try:
            listed = tuple(create_model_catalog(settings).list_models())
        except Exception:  # noqa: BLE001 - an unreachable provider is a reason, not a crash
            return self._stay(provider, model, f"nothing answered at {settings.base_url}")
        if not any(entry.name == model for entry in listed):
            return self._stay(provider, model, f"{provider} does not offer {model} now")
        if same:
            self.select_model(model)
        else:
            self.use_provider(
                provider, model, base_url=settings.base_url, listed=listed, recorded=True
            )
        return RecordedModel(provider, model, restored=True, models=listed)

    def _stay(self, provider: str, model: str, reason: str) -> RecordedModel:
        current = self._inference
        notice = (
            f"This session used {provider} · {model}; it is on "
            f"{current.provider} · {current.model} now because {reason}."
        )
        self._emit(
            "provider_not_restored",
            notice,
            provider=provider,
            model=model,
            reason=reason,
            current_provider=current.provider,
            current_model=current.model,
        )
        return RecordedModel(
            provider, model, restored=False, reason=reason, notice=notice
        )

    @property
    def keyless_addresses(self) -> dict[str, str]:
        """Addresses no stored key goes to from this session, each with the
        only key that may (GHSA-c5j5-hcg8-fwqh)."""
        return dict(self._keyless)

    def refresh_api_key(self) -> bool:
        """Use the provider's current key from the next request on (DR-058).

        A key saved or removed since this session last looked — from the
        dashboard, or by editing the credentials file — replaces the one in
        its settings, and the chat model is rebuilt over it. Cheap when nothing
        changed (one ``stat``). Call it only between requests: never while a
        turn is running. Returns whether the key changed.
        """
        if not self._key.check():
            return False
        self._inference = replace(self._inference, api_key=self._key.key)
        self._rebuild_model()
        # The masked tail only: an event reaches the browser and the logs.
        self._emit(
            "api_key_changed",
            self._inference.provider,
            provider=self._inference.provider,
            masked=mask_key(self._key.key),
        )
        return True

    def _explicit_window(self, provider: str) -> int | None:
        """The window someone chose for a model on *provider*, if any.

        A window picked in this session applies only where AutoSE chooses the
        window (DR-035); anywhere else it would misstate what the runtime
        serves (DR-022). A configured window belongs to the provider it was
        configured for (DR-059), as in :func:`setup_for_provider`.
        """
        if self._chosen_window and serves_requested_window(provider):
            return self._chosen_window
        if self._configured_window and provider == self._configured_provider:
            return self._configured_window
        return None

    def _rebuild_model(self) -> None:
        """A new chat model for the current settings, and a classifier over it.

        The classifier holds the model it was built with, so it is rebuilt too:
        otherwise tier classification would keep calling the old runtime.
        """
        self._model = create_chat_model(self._inference)
        self._classifier = TaskClassifier(
            self._model,
            context_limit=self.context_limit(),
            tuning=self._tuning.classifier,
            prompt_overrides=self._prompt_overrides,
        )

    def set_context_window(self, tokens: int) -> None:
        """Serve and budget against *tokens* from the next request on (DR-035).

        Only for a runtime that honours a requested window; any other serves
        what it was started with, and claiming otherwise would make the budget
        a lie about what the model can see (DR-022).
        """
        if not serves_requested_window(self._inference.provider):
            raise ConfigurationError(
                f"{self._inference.provider} serves the window it was started "
                "with; AutoSE cannot change it from here"
            )
        floor = count_limit(self._tuning.context.min_usable_context_tokens)
        if floor is not None and tokens < floor:
            raise ConfigurationError(
                f"{tokens:,} tokens is below the {floor:,} AutoSE needs to work"
            )
        info = self._model_info
        maximum = info.max_context_length if info is not None else None
        if maximum and tokens > maximum:
            raise ConfigurationError(
                f"'{self._inference.model}' supports at most {maximum:,} tokens"
            )
        previous = self._inference.context_limit
        self._chosen_window = tokens
        self._window_matched = False
        if previous == tokens:
            # Already the window in use, now chosen rather than defaulted: a
            # loaded window no longer moves it (DR-059), and nothing reloads.
            return
        self._inference, self._model_info = adopt_context_window(
            self._inference, info, explicit=tokens
        )
        self._rebuild_model()
        self._emit(
            "context_window_changed",
            f"{previous or 0} -> {tokens}",
            previous=previous,
            tokens=tokens,
        )

    @property
    def window_matched(self) -> bool:
        """Whether the window was matched to the loaded model's (DR-059)."""
        return self._window_matched

    def match_loaded_window(self) -> bool:
        """Use the window the runtime already has the model loaded with (DR-059).

        A runtime that serves the window a request asks for (DR-035) reloads
        the model whenever a request asks for a different one: tens of seconds
        to minutes for a large model. Another client of the same server, an
        OpenAI-compatible one say, loads it at the server's default, and the
        next request from here would reload it back to the window decided when
        this session started.

        So when nobody chose the window — not in the picker, not in
        configuration — and the model is loaded at a window AutoSE can work in
        (at least the minimum usable, at most the model's maximum), that window
        is adopted instead. A model that is not loaded, a runtime that cannot
        say, or one that cannot be reached leaves the window alone. Returns
        whether it changed.
        """
        if self._explicit_window(self._inference.provider):
            return False
        if not serves_requested_window(self._inference.provider):
            return False
        loaded = self._loaded_window()
        current = self._inference.context_limit
        if loaded is None or loaded.context_length == current:
            return False
        tokens = loaded.context_length
        floor = max(
            MIN_USABLE_CONTEXT_TOKENS,
            count_limit(self._tuning.context.min_usable_context_tokens) or 0,
        )
        info = self._model_info
        maximum = info.max_context_length if info is not None else None
        if tokens < floor or (maximum and tokens > maximum):
            return False
        self._inference = self._inference.with_context_limit(tokens)
        if info is not None:
            # Observed at exactly this window, so the GPU share holds for it.
            self._model_info = replace(
                info,
                context_length=tokens,
                context_length_measured=True,
                gpu_fraction=loaded.gpu_fraction,
            )
        self._window_matched = True
        self._rebuild_model()
        self._emit(
            "context_window_changed",
            f"{current or 0} -> {tokens}",
            previous=current,
            tokens=tokens,
            reason="matched the loaded model",
        )
        return True

    def _loaded_window(self) -> LoadedWindow | None:
        """The window the runtime has the model loaded with; ``None`` if unknown."""
        try:
            catalog = create_model_catalog(self._inference)
            if not isinstance(catalog, LoadedWindowReader):
                return None
            return catalog.loaded_window(self._inference.model)
        except Exception:  # noqa: BLE001 - a check that saves a reload, never a failure
            return None

    def review_plans_with(self, gate: PlanReviewGate | None) -> None:
        """Have every later staged turn put its plan to *gate* (DR-045).

        ``None`` turns review off. Takes effect from the next turn; a turn in
        progress keeps the gate it started with.
        """
        self._plan_review = gate

    def review_changes_with(self, words: ReviewChanges) -> None:
        """Have a later stop say *words* about the files it changed (DR-045).

        A stopped run names the files it already changed and how to review or
        revert them. The default is the terminal's `/diff` and `/undo`; an
        Adapter without them (the dashboard) names its own controls, and an
        empty string says nothing past the file list (#105). *words* may be a
        function of the stopped run's recorded changes, so the dashboard names
        only the controls it shows for that run (#102).
        """
        self._review_changes = words

    @property
    def reviews_plans(self) -> bool:
        return self._plan_review is not None

    def refresh_model_info(self) -> None:
        """Re-read what the runtime reports about the current model.

        Cheap (one catalog call), and the only way to learn how much of the
        model landed on the GPU at the window it was just loaded with (DR-034,
        DR-035). A runtime that cannot be reached leaves the old facts alone.
        """
        info = self._model_info
        if info is None:
            return
        fresh = next(
            (model for model in self.available_models() if model.name == info.name),
            None,
        )
        if fresh is None or fresh.context_length != self._inference.context_limit:
            return
        self._model_info = replace(info, gpu_fraction=fresh.gpu_fraction)

    def request_tier(self, tier: str) -> str:
        """Propose a tier from classification. The ratchet may keep a higher one (DR-003)."""
        return self._set_tier(ratchet(self._tier, tier))

    def choose_tier(self, tier: str) -> str:
        """Use the tier a person chose, up or down (DR-049).

        The ratchet guards against a *classifier* reading a follow-up such as
        "yes, do that" as trivial and dropping a task's pipeline mid-flight.
        A person picking a tier is not that mistake: they have looked at the
        session and decided, so the choice stands.
        """
        return self._set_tier(normalise_tier(tier))

    def _set_tier(self, tier: str) -> str:
        previous = self._tier
        self._tier = tier
        if self._tier != previous:
            self._emit(
                "tier_changed",
                f"{previous} -> {self._tier}",
                previous=previous,
                tier=self._tier,
            )
        return self._tier

    def clear_history(self) -> None:
        self._turns.clear()
        self._memory.clear()
        self._emit("history_cleared")
        self.persist()

    def undo_last_change(self) -> RevertReport | None:
        """Put the workspace back as it was before the last turn that wrote (DR-024).

        ``None`` means there is nothing to undo. Otherwise the report names
        what was restored and — importantly — what was deliberately left
        alone because it had changed since AutoSE wrote it.

        A newer turn whose every change undo can never put back is passed
        over, and named in the report's ``passed_over`` (#102): otherwise it
        would stay "the last turn that wrote" for good, and no earlier turn
        could be undone. A file such a turn also changed is left alone, with
        a reason naming it, since putting it back would throw that change away.
        """
        index = self._turn_to_undo()
        if index is None:
            return None
        turn = self._turns[index]
        blocked = tuple(
            (change.path, reason)
            for change in reversed(turn.changes)
            if (reason := self._later_reason(index, change.path)) is not None
        )
        held = {path for path, _ in blocked}
        journal = ChangeJournal.from_changes(
            self._workspace,
            tuple(change for change in turn.changes if change.path not in held),
        )
        reverted_report = journal.revert()
        report = RevertReport(
            restored=reverted_report.restored,
            skipped=reverted_report.skipped + blocked,
            passed_over=self._passed_over(index),
            turn=index,
        )
        # The turn's record is replaced by what survives, so a second undo
        # retries only what the first one could not restore rather than
        # re-reverting files already put back.
        restored = set(report.restored)
        remaining = tuple(change for change in turn.changes if change.path not in restored)
        reverted = tuple(change for change in turn.changes if change.path in restored)
        self._turns[index] = replace(turn, changes=remaining, undone=turn.undone + reverted)
        self._emit(
            "changes_reverted",
            f"restored {len(report.restored)} file(s)",
            restored=list(report.restored),
            skipped=[list(item) for item in report.skipped],
        )
        self.persist()
        return report

    def undo_file(self, turn: int, path: str) -> RevertReport:
        """Put one file back as it was before run *turn* wrote it (DR-061).

        The run's other files stay as they are. The check is the one a
        whole-run undo makes (DR-024): the file must still say what this run
        wrote, so a later run's edit or the person's own is never overwritten.
        A later run whose record still holds a change to the file comes
        first, even if the bytes match again: the refusal names that run,
        since undoing its change first is what makes this one possible. When
        a later run's change to it can never be undone, the refusal says so
        instead, rather than ask for a step that cannot succeed (#102).

        Raises ``LookupError`` when there is no such run or it never wrote
        *path*. A file that cannot be put back — already undone, changed
        since, or not stored — comes back as a report that skipped it, with
        the reason, and nothing is written.
        """
        if not 0 <= turn < len(self._turns):
            raise LookupError(f"there is no run {turn + 1} in this session")
        record = self._turns[turn]
        change = next((item for item in record.changes if item.path == path), None)
        if change is None:
            if any(item.path == path for item in record.undone):
                return RevertReport(skipped=((path, "it has already been undone"),))
            raise LookupError(f"run {turn + 1} did not change {path}")
        # A later run that still holds a change to the file comes first, even
        # when the bytes happen to match this run's again (it wrote them back
        # after an earlier run undid them): putting the file back then would
        # throw that run's change away while its record still claimed it.
        later = self._later_reason(turn, path)
        if later is not None:
            return RevertReport(skipped=((path, later),))
        report = ChangeJournal.from_changes(self._workspace, (change,)).revert()
        if not report.restored:
            reason = report.skipped[0][1] if report.skipped else CHANGED_SINCE
            return RevertReport(skipped=((path, reason),))
        # Moved from `changes` to `undone` exactly as a whole-run undo moves
        # it, so that undo, which reverts `changes`, now passes this file by.
        self._turns[turn] = replace(
            record,
            changes=tuple(item for item in record.changes if item.path != path),
            undone=record.undone + (change,),
        )
        self._emit(
            "changes_reverted",
            f"restored {path}",
            restored=[path],
            skipped=[],
            turn=turn,
        )
        self.persist()
        return report

    def _later_change(self, turn: int, path: str) -> int | None:
        """The newest run after *turn* whose record still holds a change to *path*."""
        return next(
            (
                index
                for index in range(len(self._turns) - 1, turn, -1)
                if any(item.path == path for item in self._turns[index].changes)
            ),
            None,
        )

    def _blocker(self, turn: int, path: str) -> tuple[int, str] | None:
        """The newest run after *turn* whose change to *path* undo can never
        put back, and why; ``None`` when there is none (#102)."""
        for index in range(len(self._turns) - 1, turn, -1):
            change = next(
                (item for item in self._turns[index].changes if item.path == path), None
            )
            if change is not None and (why := never_restorable(change)) is not None:
                return index, why
        return None

    def _later_reason(self, turn: int, path: str) -> str | None:
        """Why a later run's change to *path* keeps run *turn*'s from being
        put back, or ``None`` when no later run holds one (DR-061).

        The advice to undo the later change first is given only when every
        later change to the file could be undone; otherwise the reason names
        the one that never can be (#102).
        """
        blocker = self._blocker(turn, path)
        if blocker is not None:
            number, why = blocker[0] + 1, blocker[1]
            return f"run {number} changed it afterwards, and that change cannot be undone: {why}"
        later = self._later_change(turn, path)
        if later is None:
            return None
        number = later + 1
        return f"run {number} changed it afterwards; undo run {number}'s change to it first"

    def _turn_to_undo(self) -> int | None:
        """The run ``/undo`` reverts: the newest that still holds a change undo
        could put back, passing over newer runs whose changes never can be
        (DR-024, #102). A change can be put back when its content is held and
        clean and no later run holds a change to the file that never can be.
        When no run holds such a change, the newest run that still holds any,
        so ``/undo`` says why each file stays."""
        # Files a newer run holds a change to that undo can never put back.
        stuck: set[str] = set()
        for index in range(len(self._turns) - 1, -1, -1):
            changes = self._turns[index].changes
            if any(never_restorable(c) is None and c.path not in stuck for c in changes):
                return index
            stuck.update(c.path for c in changes if never_restorable(c) is not None)
        return next(
            (index for index in range(len(self._turns) - 1, -1, -1) if self._turns[index].changes),
            None,
        )

    def _passed_over(self, turn: int) -> tuple[tuple[str, str], ...]:
        """Each file of a run after *turn* that still holds a change, with why
        undo can never put it back; the whole-run undo of *turn* passed these
        runs over (#102)."""
        return tuple(
            (
                change.path,
                f"run {index + 1}'s change to it cannot be undone: "
                + (never_restorable(change) or self._later_reason(index, change.path) or ""),
            )
            for index in range(len(self._turns) - 1, turn, -1)
            for change in self._turns[index].changes
        )

    def classify(self, prompt: str) -> Classification:
        """Pick a tier for *prompt* without running it (DR-003)."""
        return self._classifier.classify(prompt, history=self._memory.build_context())

    # -- running ------------------------------------------------------------

    def run(
        self, prompt: str, *, tier: str | None = None, stop_armed: bool = False
    ) -> Turn:
        """Run one prompt to completion."""
        stream = self.stream(prompt, tier=tier, stop_armed=stop_armed)
        for _ in stream:
            pass
        assert stream.turn is not None
        return stream.turn

    def stream(
        self, prompt: str, *, tier: str | None = None, stop_armed: bool = False
    ) -> TurnStream:
        """Run one prompt, yielding answer text as it is produced.

        With no explicit *tier*, the prompt is classified and the result fed
        through the session ratchet — so a classification lower than the tier
        the session has already reached is ignored (DR-003).

        *stop_armed* says the Adapter already cleared the stop token for this
        turn (`clear_stop`) and has since installed its stop handler: a stop
        asked since then is this turn's, and stands.
        """
        # DR-030: a stop asked for while the session was idle — a stray
        # ctrl-c, a Stop clicked as the last turn finished — must not cancel
        # the turn the user is asking for now.
        if not stop_armed:
            self._cancel.clear()
        # DR-058: a key rotated since the last turn — even by hand, in the
        # credentials file — is used from this one on, never mid-request.
        self.refresh_api_key()
        missing = _missing_key_warning(self._inference)
        if missing:
            raise ConfigurationError(missing)
        # DR-059: before the first request of the turn (classification is one),
        # so a model another client loaded at a usable window is not reloaded.
        self.match_loaded_window()
        # Started before classification, which is the first thing a run's
        # steps show (DR-055).
        self._trace.start()
        classification: Classification | None = None
        if tier:
            # Named with this request: a person's choice (DR-049).
            effective = self.choose_tier(tier)
        elif self.auto_classify:
            self._emit("classification_started", prompt)
            classification = self.classify(prompt)
            effective = self.request_tier(classification.tier)
            # Emitted *after* the ratchet so the event describes the outcome,
            # not an intermediate: an Adapter can render "spark → craft" in one
            # line instead of announcing a tier that was then overridden.
            self._emit(
                "classification_finished",
                effective,
                tier=classification.tier,
                effective_tier=effective,
                ratcheted=effective != classification.tier,
                source=classification.source,
                detail=classification.detail,
            )
        else:
            effective = self._tier
        holder: dict[str, Turn] = {}
        return TurnStream(self._run(prompt, effective, holder, classification), holder)

    # -- internals -----------------------------------------------------------

    def _run(
        self,
        prompt: str,
        tier: str,
        holder: dict[str, Turn],
        classification: Classification | None = None,
    ) -> Generator[str, None, None]:
        if not supports_tier(tier):
            raise UnavailableTierError(
                f"the '{tier}' tier ({TIER_SPECS[tier].summary}) is not implemented "
                f"yet. Implemented: {', '.join(available_tiers()) or 'none'}."
            )
        self._require_usable_context()
        workflow = create_workflow(tier)
        # One journal per turn: undo restores what *this* prompt did, not an
        # accumulation across the session (DR-024).
        journal = ChangeJournal(self._workspace)
        request = WorkflowRequest(
            prompt=prompt,
            workspace=self._workspace,
            model=self._model,
            events=self._events,
            approval_gate=self._approval_gate,
            approval_policy=self._approval_policy,
            cancel=self._cancel,
            journal=journal,
            session_context=tuple(self._memory.build_context()),
            context_limit=self.context_limit(),
            tuning=self._tuning,
            prompt_overrides=self._prompt_overrides or {},
            plan_review=self._plan_review,
            processes=self._processes,
            review_changes=self._review_changes,
        )
        self._emit("turn_started", prompt, tier=tier, prompt_text=prompt)
        # What this run sends to the background is listed as started by it,
        # with its number as the page counts runs (DR-062).
        self._processes.started_by(
            {"by": BY_RUN, "run": len(self._turns) + 1, "request": prompt}
        )
        failure: Exception | None = None
        try:
            outcome: WorkflowOutcome = yield from workflow.stream(request)
        except Exception as exc:  # noqa: BLE001 - recorded below, then raised again
            failure = exc
        finally:
            self._processes.started_by(None)
            # Ended here even when the workflow raises, so nothing after the
            # turn is recorded into it (DR-055).
            trace = self._trace.finish()
        if failure is not None:
            # DR-024/DR-009 (#9): a run that fails part-way, typically a model
            # call that keeps failing, may already have written files. Its turn
            # is recorded anyway, with what the journal holds and a stop reason
            # that is never a success, so `/undo` reaches those writes and a
            # resumed session shows the run. The error then reaches the
            # adapter as before, which reports it the way it always has.
            changes = journal.changes
            failed = Turn(
                prompt=prompt,
                answer=failure_message(failure),
                tier=tier,
                stop_reason=failure_stop_reason(failure),
                usage=Usage(),
                classification=classification,
                files_changed=tuple(change.path for change in changes),
                changes=changes,
                trace=trace,
            )
            self._record(failed)
            holder["turn"] = failed
            self._emit(
                "turn_finished",
                failed.stop_reason,
                tier=tier,
                stop_reason=failed.stop_reason,
                succeeded=False,
                total_tokens=0,
                files_changed=list(failed.files_changed),
            )
            raise failure
        turn = Turn(
            prompt=prompt,
            answer=outcome.answer,
            tier=tier,
            stop_reason=outcome.stop_reason,
            usage=outcome.usage,
            classification=classification,
            artifacts=dict(outcome.artifacts),
            files_changed=outcome.files_changed,
            changes=outcome.changes,
            requirements=outcome.requirements,
            route=outcome.route,
            trace=trace,
        )
        self._record(turn)
        holder["turn"] = turn
        self._emit(
            "turn_finished",
            outcome.stop_reason,
            tier=tier,
            stop_reason=outcome.stop_reason,
            succeeded=outcome.succeeded,
            total_tokens=turn.usage.total_tokens,
            files_changed=list(turn.files_changed),
        )

    def _require_usable_context(self) -> None:
        """Refuse a turn the served context window cannot carry (DR-022).

        Checked per turn rather than at construction on purpose: the way out
        of this is usually to pick a different model, and refusing to build
        the session would take the model picker away along with the problem.
        A session in this state stays fully usable for everything except
        running work.

        Fails closed because the alternative is worse than an error. With too
        small a window the budget evicts each round's tool results to make
        room for the next, the agent re-reads what it can no longer see, and
        the no-progress guard stops it — reporting a stalled model. The user
        then changes model, prompt and tier in turn, none of which is the
        problem.
        """
        floor = self.context_floor
        limit = self.context_limit()
        if not floor or limit is None or limit >= floor:
            return
        info = self._model_info
        if info is not None and not info.context_length_measured:
            # An assumed window, not an observed one. Ollama publishes the
            # window it is serving only for a model that is already loaded, so
            # a cold server started with a raised `OLLAMA_CONTEXT_LENGTH` still
            # looks like the 4096 default from here. Refusing on that guess
            # would lock the user out of a server that was configured
            # correctly all along. The pre-flight warning still stands, and a
            # window that really is this small announces itself the moment the
            # first turn loads the model.
            return
        capped = info is not None and info.is_context_capped
        advice = (
            advise_context(
                info,
                provider=self.inference.provider,
                min_usable=floor,
                adjustable=serves_requested_window(self.inference.provider),
            )
            if info is not None
            else None
        )
        remedy = (
            f"The model itself supports {info.max_context_length:,} tokens — the "
            f"runtime is what is serving {limit:,}."
            + (
                _raise_it(advice)
                if advice and advice.remedy
                else f" Serve it with at least {advice.recommended:,} tokens."
                if advice and advice.recommended
                else ""
            )
            if capped
            and info is not None
            and info.max_context_length
            # No window the model supports clears the floor (#29): the
            # runtime is not what to change.
            and not (advice and advice.recommended is None and advice.level == "blocking")
            else "Pick a model served in a larger window."
        )
        raise ConfigurationError(
            f"The context window is too small to work in: {limit:,} tokens, "
            f"below the {floor:,} AutoSE needs. Tool schemas, the system prompt "
            "and reserved output consume most of that before your request is "
            "counted, so each round would discard the previous round's file "
            f"reads and the run would stop as stalled. {remedy} "
            "To run anyway, set `tuning.context.min_usable_context_tokens: -1`."
        )

    def _record(self, turn: Turn) -> None:
        """Promote the final (prompt, answer) pair only (DR-004).

        Intermediate loop state — tool transcripts, per-stage artifacts, the
        requirements ledger mid-flight — never reaches session memory, which is
        what keeps a tool-call transcript structurally unable to leak into
        long-term history.

        A turn that did not complete (``cancelled``, ``round_cap``,
        ``empty_answer``, ...) is still kept in ``self._turns`` for display and
        undo, but is *not* fed into session memory: its answer is a partial
        draft, not an answer, and handing it back as prior conversation on the
        next turn reads to the model as unfinished work to resume rather than
        as closed history — which is exactly what derails a small local model
        into carrying an abandoned line of reasoning into an unrelated next
        prompt.
        """
        self._usage = Usage(
            prompt_tokens=self._usage.prompt_tokens + turn.usage.prompt_tokens,
            completion_tokens=self._usage.completion_tokens
            + turn.usage.completion_tokens,
        )
        failures = self._memory.compression_failures
        # Nothing between the append and the `finally`, so a turn in the
        # history is always saved (#129).
        self._turns.append(turn)
        try:
            if turn.succeeded:
                self._memory.record(turn.prompt, turn.answer)
        finally:
            # Also when a second ctrl-c ends the history summary request
            # (#129): `_absorb` counts that as a failed summary, so the drop
            # is reported, and the turn, already in `self._turns`, is saved.
            lost = self._memory.compression_failures - failures
            if lost:
                # DR-004 (#27): a summary that fails drops the oldest exchange
                # rather than retrying, and the drop is reported, not silent.
                error = _one_line(self._memory.last_compression_error, 200)
                self._emit(
                    "history_dropped",
                    f"Could not summarise older history ({error}); dropped "
                    f"{lost} exchange{'s' if lost != 1 else ''} from this "
                    "session's memory.",
                    exchanges=lost,
                    error=error,
                )
            # After every turn, so an interrupted session loses at most the
            # turn that was still running (DR-026).
            self.persist()

    def _compress_history(self, existing_summary: str, exchange: str) -> str:
        """Roll an overflowing exchange into the session summary (DR-004).

        A failure here is not retried: :class:`SessionMemory` drops the oldest
        exchange and records that it did, rather than looping on a summariser
        that is not working, and :meth:`_record` emits ``history_dropped``.

        A reply with no text (a reasoning model that spent the whole budget
        thinking) is a failure too: taken as the summary, it would erase the
        summary already held along with the exchange, and say nothing.
        """
        history = "\n\n".join(part for part in (existing_summary, exchange) if part)
        # Named, so a `prompts:` entry can replace it like any other (DR-021, #44).
        template = resolve_prompt(
            "session_summary", SUMMARY_PROMPT, self._prompt_overrides
        )
        result = self._model.complete(
            [{"role": "user", "content": format_prompt(template, history=history)}],
            max_output_tokens=setting("session.summary_max_tokens", _SUMMARY_MAX_TOKENS),
        )
        if not (result.content or "").strip():
            raise InferenceError("the model returned an empty summary")
        return result.content

    def _emit(self, event_type: str, message: str = "", **data) -> None:
        self._events.emit(Event(type=event_type, message=message, data=data))


class TurnStream:
    """An in-progress turn: iterate for text, then read :attr:`turn`."""

    def __init__(self, chunks: Iterator[str], holder: dict[str, Turn]) -> None:
        self._chunks = chunks
        self._holder = holder

    def __iter__(self) -> Iterator[str]:
        yield from self._chunks

    @property
    def turn(self) -> Turn | None:
        return self._holder.get("turn")


# -- helpers ------------------------------------------------------------------


def _one_line(text: str, limit: int) -> str:
    """*text* on one line, cut at a word to at most *limit* characters.

    A provider's error can be a whole response body over several lines; the
    message it goes into is one warning line (#27).
    """
    text = " ".join(text.split())
    if len(text) <= limit:
        return text
    cut = text[: limit - 1]
    space = cut.rfind(" ")
    return (cut[:space] if space > limit // 2 else cut).rstrip() + "…"


def _enumerate(settings: InferenceSettings) -> DetectedRuntime | None:
    """Best-effort enumeration of an explicitly configured endpoint."""
    try:
        models = create_model_catalog(settings).list_models()
    except Exception:  # noqa: BLE001 - never block an explicit configuration
        return None
    return DetectedRuntime(
        provider=settings.provider,
        base_url=settings.base_url,
        reachable=True,
        models=models,
    )


def _capability_warnings(
    info: ModelInfo | None, provider: str = "", *, floor: int
) -> tuple[str, ...]:
    """Pre-flight checks DR-015 wants surfaced before work starts.

    *floor* is the configured one a turn is refused below
    (`ContextTuning.usable_floor`), so the warning and the refusal agree (#180).
    """
    if info is None:
        return ()
    warnings: list[str] = []
    if info.supports_tools is False:
        warnings.append(
            f"'{info.name}' reports no tool-calling support. AutoSE needs tools to "
            "read and change files — pick a tool-capable model, or expect it to "
            "answer from the prompt alone."
        )
    # DR-022 made the gap between what the model supports and what the
    # runtime serves visible; DR-034 decides whether it is worth a standing
    # warning. A deliberate 32k cap on a 256k model is not, and a remedy that
    # repeats the value already set is worse than none.
    advice = advise_context(
        info,
        provider=provider,
        min_usable=floor,
        adjustable=serves_requested_window(provider),
    )
    if advice.level == "warning":
        warnings.append(
            f"'{info.name}': {advice.summary} {advice.detail}"
            + _raise_it(advice)
        )
    if info.context_length and info.context_length < floor:
        # Not "requests get trimmed" — with a truthful budget they fail closed
        # (DR-010), and the user deserves the number that makes that make sense.
        warnings.append(
            f"a {info.context_length:,}-token window is below the "
            f"{floor:,} AutoSE needs to work usefully. Tool "
            "schemas and the stage prompt take most of it before your request is "
            "counted, so reading even one file may exceed the budget and stop the "
            "stage rather than silently truncating it."
            + (
                f" The model supports {info.max_context_length:,}; the runtime "
                "is what caps it."
                if info.is_context_capped
                and info.max_context_length
                and advice.recommended is not None
                else ""
            )
            + _raise_it(advice)
        )
    return tuple(warnings)


def _missing_key_warning(settings: InferenceSettings) -> str:
    registered = available_providers().get((settings.provider or "").strip().lower())
    if registered is None or not registered.requires_api_key or settings.api_key:
        return ""
    # The same text a switch gives (`provider_settings`), DR-058.
    return missing_key_message(registered)


def _unusable_reason(
    provider: str, error: ConfigurationError, credentials: CredentialStore
) -> str:
    """Why a recorded provider cannot be used now, as the end of a sentence."""
    registered = available_providers().get(provider)
    if registered is None:
        return f"{provider} is not available here"
    if registered.requires_api_key and not credentials.resolve(provider):
        return f"no API key is saved for {provider}"
    return str(error)


def shared_offer(runtimes: tuple[DetectedRuntime, ...]) -> DetectedRuntime | None:
    """A shared server that is serving a model, to offer when nothing local is."""
    return next(
        (r for r in runtimes if r.usable and get_provider(r.provider).shared), None
    )


def _shared_offer_message(offer: DetectedRuntime) -> str:
    model = offer.models[0].name if offer.models else "a model"
    return (
        f"no model is running on this machine, but the {offer.provider} server at "
        f"{offer.base_url} serves {model}, with nothing to install. Choose it in the "
        "dashboard (`autose --web`) to use it; your requests and the files AutoSE "
        "reads are then sent to that server."
    )


def _no_runtime_message(runtimes: tuple[DetectedRuntime, ...]) -> str:
    reachable = [runtime for runtime in runtimes if runtime.reachable]
    if reachable:
        endpoints = ", ".join(runtime.base_url for runtime in reachable)
        return (
            f"a runtime answered at {endpoints} but is serving no models. "
            "Pull one (e.g. `ollama pull qwen3:8b`) and try again."
        )
    probed = ", ".join(
        provider.default_base_url
        for provider in local_providers()
        if provider.default_base_url
    )
    return (
        "no local model runtime found. AutoSE probed: "
        f"{probed}. Start one (e.g. `ollama serve`), or configure a different "
        "endpoint with AUTOSE_BASE_URL or a config file."
    )


def _usual_address(provider: str, url: str) -> bool:
    """Whether *url* is *provider*'s conventional address."""
    try:
        usual = get_provider(provider).default_base_url
    except ConfigurationError:
        return False
    return bool(usual) and usual.rstrip("/").lower() == url.strip().rstrip("/").lower()


def _recorded_address(
    provider: str, recorded: str | None, *, keyed: bool = False
) -> str | None:
    """The address in a session record, when it is safe to follow (DR-058).

    Session files live in the workspace, so a repository can plant one. Its
    address is followed only when it is http(s) and, for a provider that needs
    a key or has a stored one (*keyed*), only when it is that provider's usual
    address: otherwise the stored key would go wherever the file says
    (GHSA-c5j5-hcg8-fwqh: `openai-compatible` needs no key, has no usual
    address, and still sends a stored one). ``None`` means the usual address,
    which for a provider with none means the session stays where it is.
    """
    url = (recorded or "").strip()
    if not url or urlsplit(url).scheme not in ("http", "https"):
        return None
    try:
        registered = get_provider(provider)
    except ConfigurationError:
        return None
    if (registered.requires_api_key or keyed) and url.rstrip("/") != (
        registered.default_base_url.rstrip("/")
    ):
        return None
    return url


def _configured_window(setup: SessionSetup) -> int | None:
    """The window configuration chose for *setup*'s provider, if any (DR-059).

    A configured window belongs to the configured provider, as in
    :func:`setup_for_provider`; a default on another provider started from
    its own.
    """
    inference = setup.inference
    configured = setup.config.inference
    if inference is None or inference.provider != configured.provider:
        return None
    return configured.context_limit
