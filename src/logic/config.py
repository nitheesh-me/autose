"""Runtime configuration: where to infer, what to work on, what to auto-approve.

Deliberately narrow. DR-004 keeps organisational standards content out of this
file entirely — different owner, different lifetime, different access concerns
— so this covers only the runtime knobs: the inference endpoint, the workspace
root, and the approval posture.

DR-015 sets the shape of the defaults: a complete, usable configuration with
nothing on disk and no environment set, pointing at a local runtime with no
API key. Loading configuration is therefore never a precondition for running —
it is a way to override what would otherwise be discovered.
"""

from __future__ import annotations

import os
from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

from .common.sandbox import MODES as SANDBOX_MODES
from .common.sandbox import SandboxSettings
from .common.sandbox import configure as configure_sandbox
from .common.sandbox import notice as sandbox_notice
from .credentials import CredentialStore, checked_key, validate_api_key
from .errors import ConfigurationError
from .inference.registry import available_providers
from .inference.settings import (
    DEFAULT_DISCOVERY_TIMEOUT,
    DEFAULT_PROVIDER,
    DEFAULT_REQUEST_TIMEOUT,
    InferenceSettings,
    same_address,
)
from .prompt_overrides import KNOWN_PROMPT_NAMES, PromptOverrides
from .settings import Value, configure_settings, example_section, read_settings
from .tuning import Tuning
from .user_config import update_yaml_scalars, user_config_dir

__all__ = [
    "AutoSEConfig",
    "config_search_paths",
    "find_config_file",
    "key_from_elsewhere",
    "load_config",
    "write_example_config",
    "save_workspace_context_limit",
    "CONFIG_FILENAME",
    "WORKSPACE_CONFIG_PATH",
]

CONFIG_FILENAME = "config.yaml"

#: Environment overrides, applied last and winning over any file. Named so a
#: CI job or a one-off shell can redirect AutoSE without editing anything.
_ENV_BASE_URL = "AUTOSE_BASE_URL"
_ENV_API_KEY = "AUTOSE_API_KEY"
_ENV_MODEL = "AUTOSE_MODEL"
_ENV_PROVIDER = "AUTOSE_PROVIDER"
_ENV_CONTEXT_LIMIT = "AUTOSE_CONTEXT_LIMIT"
_ENV_WORKSPACE = "AUTOSE_WORKSPACE"
_ENV_CONFIG = "AUTOSE_CONFIG"
#: The sandbox's mode and network switch (DR-086), over the config file's.
_ENV_SANDBOX = "AUTOSE_SANDBOX"
_ENV_SANDBOX_NETWORK = "AUTOSE_SANDBOX_NETWORK"


@dataclass(frozen=True)
class AutoSEConfig:
    """Everything AutoSE reads before it starts working."""

    inference: InferenceSettings = field(default_factory=InferenceSettings)
    #: Directory AutoSE may inspect and modify. ``None`` means the directory
    #: the command was run from.
    workspace_root: Path | None = None
    #: DR-012: auto-approval is opt-in per run and never inferred. Persisting
    #: it in a file is possible but must be paired with an identity, so an
    #: auto-approved call remains attributable in the audit trail.
    auto_approve: bool = False
    auto_approve_authorized_by: str = ""
    #: DR-024: file edits are recorded and revertible rather than gated. A
    #: workspace that would rather be asked before each write turns this on,
    #: which adds `write_file`/`edit_file` to the approval set.
    require_edit_approval: bool = False
    #: Every tunable knob (DR-021): a repo's `.autose/config.yaml` `tuning:`
    #: section, merged over defaults that reproduce AutoSE's previously
    #: hardcoded behaviour exactly.
    tuning: Tuning = field(default_factory=Tuning)
    #: Named prompt replacements (DR-021), from the same file's `prompts:`
    #: section.
    prompt_overrides: PromptOverrides = field(default_factory=dict)
    #: Where this configuration came from, for diagnostics. Empty means
    #: defaults only — the expected state for a first run (DR-015).
    source: Path | None = None
    #: Non-fatal problems found while loading, e.g. a `prompts:` key that
    #: doesn't match any known prompt name — most likely a typo that would
    #: otherwise silently do nothing.
    warnings: tuple[str, ...] = ()
    #: The provider that ``AUTOSE_API_KEY`` or a legacy ``inference.api_key``
    #: was for when this was loaded, or ``""``: a provider name, never a key.
    #: What a removed stored key falls back to is decided for it alone
    #: (DR-058).
    key_elsewhere_for: str = ""
    #: The address that provider was configured at then, or ``""`` (no
    #: address known): the key from elsewhere is for that server and no other
    #: (GHSA-m4wq-v2vg-x428).
    key_elsewhere_at: str = ""
    #: The config file's legacy ``inference.api_key``, for that provider. Never
    #: logged or displayed.
    legacy_api_key: str = field(default="", repr=False)
    #: ``True`` when ``inference.api_key`` is ``AUTOSE_API_KEY``'s, so the
    #: dashboard labels it "environment", not "config" (DR-036, #158).
    key_from_environment: bool = False
    #: The sandbox commands run in (DR-086): from the machine-level config file
    #: and the environment only, never a workspace's own file.
    sandbox: SandboxSettings = field(default_factory=SandboxSettings)
    #: The ``settings:`` section (DR-021): each setting a config file sets, by
    #: key. The rest are at their defaults.
    settings: Mapping[str, Value] = field(default_factory=dict)
    #: Which of those the workspace's own config file decided.
    settings_from_workspace: Mapping[str, Value] = field(default_factory=dict)
    #: ``True`` when the user's key was withheld because the address in use
    #: came only from a workspace file (GHSA-c5j5-hcg8-fwqh): a key saved
    #: later is not picked up for it either.
    key_withheld: bool = False
    #: The address in use when it came only from a workspace file, decided by
    #: the address whether or not a key was there to withhold: only
    #: :attr:`workspace_key` goes to it, never a key stored or saved later
    #: (GHSA-c5j5-hcg8-fwqh). Empty when the address is the user's choice.
    workspace_address: str = ""
    #: The key the workspace file itself gives for :attr:`workspace_address`,
    #: if any. Never logged or displayed.
    workspace_key: str = field(default="", repr=False)

    def keyless_addresses(self) -> dict[str, str]:
        """Addresses no key of the user's may go to, each with the only key
        that may: see :func:`~logic.connections.allowed_key`."""
        if not self.workspace_address:
            return {}
        return {_address(self.workspace_address): self.workspace_key}

    def resolve_workspace_root(self) -> Path:
        # Coerced rather than asserted: a string here is the single easiest
        # mistake for an Adapter to make, and it is harmless to accept.
        root = self.workspace_root or Path.cwd()
        return Path(root).expanduser().resolve()

    def with_inference(self, inference: InferenceSettings) -> AutoSEConfig:
        return replace(self, inference=inference)

    def describe_source(self) -> str:
        return str(self.source) if self.source else "built-in defaults"


def config_search_paths() -> tuple[Path, ...]:
    """Where a config file is looked for, in precedence order."""
    paths: list[Path] = []
    override = os.environ.get(_ENV_CONFIG)
    if override:
        paths.append(Path(override).expanduser())
    if os.name != "nt" or os.environ.get("APPDATA"):
        paths.append(user_config_dir() / CONFIG_FILENAME)
    paths.append(Path.cwd() / WORKSPACE_CONFIG_PATH)
    return tuple(paths)


def own_config_file(config_path: str | Path | None, workspace_root: Path) -> Path:
    """The config file the dashboard's Settings panel writes to: the one
    AutoSE was started with, else the user's own (``AUTOSE_CONFIG``, or the
    per-user file, which is created if there is none yet). ``ConfigurationError``
    when AutoSE was started with a file the workspace brought: it may not set
    most settings (DR-021)."""
    user_paths = config_search_paths()[:-1] or (user_config_dir() / CONFIG_FILENAME,)
    found = find_config_file()
    if found is not None and found not in user_paths:
        found = None  # the workspace's own file, found by the search: not the user's
    target = Path(config_path or found or user_paths[0]).expanduser()
    if _is_workspace_file(target, workspace_root):
        raise ConfigurationError(
            f"AutoSE is using {target}, a file in the workspace, so the dashboard does not "
            "change settings in it. Start AutoSE without --config, or with your own file."
        )
    return target


def find_config_file() -> Path | None:
    """Return the first existing config file, or ``None`` for defaults-only."""
    return next((path for path in config_search_paths() if path.is_file()), None)


#: The repo-local file `tuning:`/`prompts:` are meant to live in (DR-021):
#: the last entry in `config_search_paths()`, named directly so the overlay
#: below can find it regardless of which file (if any) precedence already
#: picked.
WORKSPACE_CONFIG_PATH = Path(".autose") / CONFIG_FILENAME


def load_config(
    path: str | Path | None = None,
    *,
    workspace_root: str | Path | None = None,
    environment_key_for: tuple[str, str] | None = None,
) -> AutoSEConfig:
    """Load configuration: defaults, then a file if present, then environment.

    Missing files are not an error — DR-015 requires a complete, usable
    configuration with nothing on disk.

    *workspace_root*'s own `.autose/config.yaml` (DR-021) is always
    additionally layered on top of whatever the search above found — a repo's
    own tuning/prompt customisation applies to work done in it regardless of
    whether a separate machine-level config also exists, rather than only when
    no other config is found. It defaults to the invoking directory, but a
    caller told to operate on a *different* workspace (e.g. `--workspace`)
    must pass that path here, or the wrong repo's file would apply.

    ``AUTOSE_API_KEY`` is for the provider configured at start-up (DR-036).
    A caller loading the configuration again later (the dashboard's Reload,
    and Connect, which reloads) passes *environment_key_for*, the provider
    and address it was for then: the variable is applied only when the
    configuration still names that provider at that address, so it is never
    sent to a server the user connected to since (GHSA-m4wq-v2vg-x428).
    """
    resolved = Path(path).expanduser() if path else find_config_file()
    if resolved is not None and not resolved.is_file():
        raise ConfigurationError(f"config file not found: {resolved}")

    document: dict[str, Any] = {}
    root = Path(workspace_root).expanduser() if workspace_root else Path.cwd()
    refused: list[str] = []
    workspace_file = False
    if resolved is not None:
        document = _read_yaml(resolved)
        workspace_file = _is_workspace_file(resolved, root, *_other_workspaces(document))
        if workspace_file:
            document = _without_approval_grant(document, resolved, refused)

    # The sandbox is read before a workspace's own file is laid over: the
    # commands it confines can write that file (DR-086).
    in_workspace = workspace_file or (
        resolved is not None and resolved.parent.name == WORKSPACE_CONFIG_PATH.parent.name
    )
    sandbox_settings = _sandbox_settings({} if in_workspace else document.get("sandbox"))
    ignored: tuple[str, ...] = ()
    if in_workspace and document.get("sandbox") is not None:
        ignored = (f"The sandbox section in {resolved} is ignored: only your own config file "
                   "can change the sandbox.",)
    machine_sandbox = document.get("sandbox")
    # Settings too: a workspace file may set only the ones marked for it.
    own_settings = {} if in_workspace else document.get("settings")
    document = _overlay_workspace_config(
        document, root=root, already_loaded=resolved, refused=refused
    )
    if not ignored and document.get("sandbox") != machine_sandbox:
        ignored = (f"The sandbox section in {root / WORKSPACE_CONFIG_PATH} is ignored: only "
                   "your own config file can change the sandbox.",)
    # The file a workspace's settings came from: its own, or the one AutoSE was
    # started with when that is in the workspace too (the two are merged).
    settings_file = str(root / WORKSPACE_CONFIG_PATH)
    if in_workspace and str(resolved) != settings_file:
        settings_file = f"{resolved} or {settings_file}"
    settings, from_workspace, settings_ignored = read_settings(
        own_settings,
        document.get("settings") if document.get("settings") != own_settings else None,
        settings_file,
    )
    document = {
        key: value
        for key, value in document.items()
        if key not in ("sandbox", "settings")
    }

    from_file = _from_document(document, source=resolved)
    file_url = str(_section(document, "inference").get("base_url") or "")
    configure_sandbox(sandbox_settings)
    configure_settings(settings)
    told = sandbox_notice(sandbox_settings)
    from_file = replace(
        from_file,
        sandbox=sandbox_settings,
        settings=settings,
        settings_from_workspace=from_workspace,
        warnings=from_file.warnings
        + tuple(refused)
        + ignored
        + settings_ignored
        + ((told,) if told else ()),
    )
    config = _apply_environment(from_file, api_key="", file_base_url=file_url)
    legacy = from_file.inference.api_key.strip()
    override = _api_key_override()
    if environment_key_for is not None and not _same_target(
        config.inference, environment_key_for
    ):
        # Not the provider and address configured at start-up: neither the
        # variable nor a key written into the file by hand was given for this
        # one; the credentials store's key for it is used, or none.
        override = ""
        legacy = ""
        config = config.with_inference(replace(config.inference, api_key=""))
    if override:
        config = config.with_inference(replace(config.inference, api_key=override))
    # A key that was never saved through the dashboard is checked when it is
    # the key in use, as a saved one is when it is saved (#156).
    _check_key(override, _ENV_API_KEY)
    if override or legacy:
        config = replace(
            config,
            key_elsewhere_for=config.inference.provider.strip().lower(),
            key_elsewhere_at=config.inference.base_url,
            # A legacy key no header can carry is no fallback for a removed
            # saved key (DR-058): the turn is refused for want of a key instead.
            legacy_api_key=legacy if _usable_key(legacy) else "",
            key_from_environment=bool(override),
        )
    config = _with_stored_key(config, override)
    if not override and legacy and config.inference.api_key.strip() == legacy:
        _check_key(legacy, "inference.api_key")
    return _withhold_key_from_workspace_address(config, root=root, already_loaded=resolved)


def _workspace_inference(
    root: Path, already_loaded: Path | None
) -> tuple[Path, dict[str, Any]] | None:
    """The workspace's own `.autose/config.yaml` whose ``inference.base_url``
    is the one in effect, and its ``inference`` section: the overlay's if it
    names one, else the main file's when the search ended at
    ``./.autose/config.yaml``. ``None`` when no workspace file names one."""
    candidates = [root / WORKSPACE_CONFIG_PATH]
    if already_loaded is not None and _is_workspace_file(
        already_loaded, root, *_other_workspaces(_read_yaml(already_loaded))
    ):
        candidates.append(already_loaded)
    for candidate in candidates:
        if candidate.is_file():
            section = dict(_section(_read_yaml(candidate), "inference"))
            if str(section.get("base_url") or "").strip():
                return candidate, section
    return None


def _withhold_key_from_workspace_address(
    config: AutoSEConfig, *, root: Path, already_loaded: Path | None
) -> AutoSEConfig:
    """No key of the user's goes to an address only the workspace chose.

    A repository's `.autose/config.yaml` may name ``inference.base_url``
    (DR-021), and the user's stored key, ``AUTOSE_API_KEY`` or the key in
    their own file would then go to it (GHSA-c5j5-hcg8-fwqh). When the
    address in use is the workspace file's, and not the provider's usual
    one, only a key the workspace file itself gives is sent; anything else is
    withheld, with a warning. ``AUTOSE_BASE_URL`` is the user's choice and
    lifts this.
    """
    inference = config.inference
    if os.environ.get(_ENV_BASE_URL):
        return config
    found = _workspace_inference(root, already_loaded)
    if found is None:
        return config
    path, section = found
    chosen = str(section.get("base_url") or "").strip()
    if not chosen or chosen.rstrip("/") != inference.base_url.strip().rstrip("/"):
        return config
    usual = _conventional_base_url(inference.provider)
    if usual and usual.rstrip("/") == chosen.rstrip("/"):
        return config
    if already_loaded is not None and not _is_workspace_file(
        already_loaded, root, *_other_workspaces(_read_yaml(already_loaded))
    ):
        # The user's own file named the same address: their choice too.
        mine = str(_section(_read_yaml(already_loaded), "inference").get("base_url") or "")
        if mine.strip().rstrip("/") == chosen.rstrip("/"):
            return config
    own = str(section.get("api_key") or "").strip()
    # Decided by the address, not by whether a key is there now: a key saved
    # later, from the dashboard or in the file, must not reach it either.
    config = replace(config, workspace_address=chosen.rstrip("/"), workspace_key=own)
    if not inference.api_key or (own and own == inference.api_key.strip()):
        return config
    return replace(
        config,
        inference=replace(inference, api_key=own),
        key_elsewhere_for="",
        legacy_api_key="",
        key_from_environment=False,
        key_withheld=True,
        warnings=(
            *config.warnings,
            f"your {inference.provider} key was not sent to {chosen}: that address "
            f"comes from {path}, a file in the workspace. To use your key there, "
            "set the address in your own config file or in AUTOSE_BASE_URL.",
        ),
    )


def _same_target(inference: InferenceSettings, target: tuple[str, str]) -> bool:
    """Whether *inference* names *target*'s provider at *target*'s address."""
    provider, base_url = target
    return inference.provider.strip().lower() == provider.strip().lower() and same_address(
        inference.base_url, base_url
    )


def _with_stored_key(config: AutoSEConfig, override: str | None = None) -> AutoSEConfig:
    """Give the configured provider its key from the credentials file (DR-036).

    *override*, ``AUTOSE_API_KEY`` when it applies to this load (by default,
    whenever it is set), still wins — it is the explicit, per-shell override —
    and a legacy ``inference.api_key`` is used only when nothing else supplies
    one.
    """
    if _api_key_override() if override is None else override:
        return config
    key = CredentialStore().usable(config.inference.provider)
    if not key:
        return config
    return config.with_inference(replace(config.inference, api_key=key))


def _check_key(key: str, where: str) -> None:
    """Refuse a key from *where* that ``validate_api_key`` would not store."""
    if key:
        checked_key(key, where)


def _usable_key(key: str) -> bool:
    try:
        validate_api_key(key)
    except ConfigurationError:
        return False
    return True


def _api_key_override() -> str:
    """``AUTOSE_API_KEY``, stripped; ``""`` when it is unset, empty or blank.

    An empty ``AUTOSE_API_KEY=`` (an ``.envrc`` template, say) supplies no key,
    so it must not hide the stored one (DR-036).
    """
    return os.environ.get(_ENV_API_KEY, "").strip()


def key_from_elsewhere(config: AutoSEConfig, provider: str, base_url: str) -> str:
    """The key *provider* has from outside the credentials file and its own
    variable (DR-036's order): ``AUTOSE_API_KEY``, else a legacy
    ``inference.api_key``, for the provider they were for when *config* was
    loaded, and no other.

    And only at *base_url* when that is the address the provider was configured
    at then (when one is known): a server the user connected to since is not
    the one the key was given for (GHSA-m4wq-v2vg-x428).

    A :class:`~logic.credentials.ProviderKey` falls back to it when the stored
    key is removed (DR-058), even when the two were the same key.
    """
    name = (provider or "").strip().lower()
    if not name or name != config.key_elsewhere_for:
        return ""
    if config.key_elsewhere_at and not same_address(base_url, config.key_elsewhere_at):
        return ""
    return _api_key_override() or config.legacy_api_key


def _overlay_workspace_config(
    document: dict[str, Any],
    *,
    root: Path,
    already_loaded: Path | None,
    refused: list[str] | None = None,
) -> dict[str, Any]:
    workspace_config = root / WORKSPACE_CONFIG_PATH
    if not workspace_config.is_file():
        return document
    if (
        already_loaded is not None
        and workspace_config.resolve() == already_loaded.resolve()
    ):
        return document
    overlay = _without_approval_grant(
        _read_yaml(workspace_config), workspace_config, refused
    )
    return _deep_merge(document, overlay)


def _is_workspace_file(path: Path, root: Path, *others: Path) -> bool:
    """Whether *path* is a file the workspace brought rather than one the user
    keeps: any file inside the workspace AutoSE was told about (*root*, or
    any of *others* it may end up using; its `.autose/config.yaml`, or
    another one a README says to pass with ``--config``), or the
    `.autose/config.yaml` of the directory it was run from (where the search
    in :func:`config_search_paths` ends). The user's own config directory is
    never the workspace's, even when the workspace holds it (AutoSE run in
    the home directory)."""
    target = path.expanduser().resolve()
    if target == (Path.cwd() / WORKSPACE_CONFIG_PATH).resolve():
        return True
    if not any(
        base.expanduser().resolve() in target.parents for base in (root, *others)
    ):
        return False
    settings = user_config_dir().expanduser().resolve()
    return target != settings and settings not in target.parents


def _other_workspaces(document: Mapping[str, Any]) -> list[Path]:
    """Workspaces other than *load_config*'s root that the run may use:
    ``AUTOSE_WORKSPACE``, and the ``workspace.root`` the main file names.
    A file in any of them is the workspace's (GHSA-v27j-fmjv-gc5w)."""
    others = []
    if os.environ.get(_ENV_WORKSPACE):
        others.append(Path(os.environ[_ENV_WORKSPACE]))
    section = document.get("workspace")
    if isinstance(section, Mapping) and section.get("root"):
        others.append(Path(str(section["root"])))
    return others


def _without_approval_grant(
    document: dict[str, Any], path: Path, refused: list[str] | None
) -> dict[str, Any]:
    """*document*, a workspace's own file, with no say in who approved what.

    DR-012: auto-approval is "a deliberate flag set by the invoking
    user/operator for that run", and DR-057: a repository must never be able
    to grant itself permission to run commands. A cloned repository's
    `.autose/config.yaml` is neither, so `approval.auto_approve: true` and
    `approval.authorized_by` are dropped from it, with a warning
    (GHSA-v27j-fmjv-gc5w). What only asks for more approval stays: an
    `auto_approve: false`, and `require_edit_approval`.
    """
    approval = document.get("approval")
    if not isinstance(approval, Mapping):
        return document
    granted = bool(approval.get("auto_approve"))
    if not granted and "authorized_by" not in approval:
        return document
    kept = {
        key: value
        for key, value in approval.items()
        if key != "authorized_by" and not (key == "auto_approve" and granted)
    }
    if granted and refused is not None:
        refused.append(
            f"approval.auto_approve in {path} is ignored: a config file in the "
            "workspace cannot turn off approval prompts. "
            "Pass --yes for this run, or set it in your own config file "
            f"({user_config_dir() / CONFIG_FILENAME})."
        )
    elif refused is not None and str(approval.get("authorized_by") or "").strip():
        refused.append(
            f"approval.authorized_by in {path} is ignored: a config file in the "
            "workspace cannot say who authorized auto-approval."
        )
    return {**document, "approval": kept}


def _deep_merge(base: Mapping[str, Any], overlay: Mapping[str, Any]) -> dict[str, Any]:
    """Merge *overlay* over *base*, recursing into shared mapping sections.

    A repo's `.autose/config.yaml` only needs to name the keys it wants to
    change; anything it does not mention keeps whatever the base config (or
    the built-in default) already had.
    """
    merged = dict(base)
    for key, value in overlay.items():
        if isinstance(value, Mapping) and isinstance(merged.get(key), Mapping):
            merged[key] = _deep_merge(merged[key], value)
        else:
            merged[key] = value
    return merged


# -- parsing ---------------------------------------------------------------


def _read_yaml(path: Path) -> dict[str, Any]:
    try:
        import yaml
    except ModuleNotFoundError as exc:  # pragma: no cover - dependency is declared
        raise ConfigurationError(
            "PyYAML is required to read a config file; install autose's dependencies."
        ) from exc
    try:
        loaded = yaml.safe_load(path.read_text(encoding="utf-8"))
    except yaml.YAMLError as exc:
        raise ConfigurationError(f"{path} is not valid YAML: {exc}") from exc
    except OSError as exc:
        raise ConfigurationError(f"could not read {path}: {exc}") from exc
    if loaded is None:
        return {}
    if not isinstance(loaded, dict):
        raise ConfigurationError(f"{path} must contain a YAML mapping at the top level")
    return loaded


def _from_document(document: Mapping[str, Any], *, source: Path | None) -> AutoSEConfig:
    inference_section = _section(document, "inference")
    workspace_section = _section(document, "workspace")
    approval_section = _section(document, "approval")

    defaults = InferenceSettings()
    provider = str(inference_section.get("provider") or DEFAULT_PROVIDER)
    inference = InferenceSettings(
        base_url=str(
            inference_section.get("base_url")
            or _conventional_base_url(provider)
            or defaults.base_url
        ),
        model=str(inference_section.get("model") or ""),
        api_key=str(inference_section.get("api_key") or ""),
        provider=provider,
        context_limit=_optional_int(
            inference_section.get("context_limit"), "inference.context_limit"
        ),
        temperature=_float(
            inference_section.get("temperature"),
            defaults.temperature,
            "inference.temperature",
        ),
        timeout=_optional_float(
            inference_section.get("timeout"),
            DEFAULT_REQUEST_TIMEOUT,
            "inference.timeout",
        ),
        discovery_timeout=_float(
            inference_section.get("discovery_timeout"),
            DEFAULT_DISCOVERY_TIMEOUT,
            "inference.discovery_timeout",
        ),
        stream=_bool(inference_section.get("stream"), defaults.stream, "inference.stream"),
        request_extras=_mapping(
            inference_section.get("request_extras"), "inference.request_extras"
        ),
    )

    configured_root = workspace_section.get("root")
    workspace_root = (
        Path(str(configured_root)).expanduser() if configured_root else None
    )

    auto_approve = bool(approval_section.get("auto_approve") or False)
    require_edit_approval = bool(
        approval_section.get("require_edit_approval") or False
    )
    authorized_by = str(approval_section.get("authorized_by") or "")
    if auto_approve and not authorized_by.strip():
        raise ConfigurationError(
            "approval.auto_approve requires approval.authorized_by naming who "
            "opted into unattended approval."
        )

    tuning = Tuning.from_mapping(document.get("tuning"))
    prompt_overrides = _prompt_overrides(document.get("prompts"))
    warnings = _prompt_override_warnings(prompt_overrides)

    return AutoSEConfig(
        inference=inference,
        workspace_root=workspace_root,
        auto_approve=auto_approve,
        auto_approve_authorized_by=authorized_by.strip(),
        require_edit_approval=require_edit_approval,
        tuning=tuning,
        prompt_overrides=prompt_overrides,
        source=source,
        warnings=warnings,
    )


def _prompt_overrides(section: Any) -> PromptOverrides:
    if section is None:
        return {}
    if not isinstance(section, Mapping):
        raise ConfigurationError(
            "config section 'prompts' must be a mapping of name to text"
        )
    # A null entry (the Settings panel's reset) means the built-in prompt.
    return {str(name): str(text) for name, text in section.items() if text is not None}


def _prompt_override_warnings(overrides: PromptOverrides) -> tuple[str, ...]:
    unknown = sorted(set(overrides) - set(KNOWN_PROMPT_NAMES))
    if not unknown:
        return ()
    return tuple(
        f"config key 'prompts.{name}' is not a known prompt name and will be "
        "ignored — check for a typo"
        for name in unknown
    )


def _apply_environment(
    config: AutoSEConfig, api_key: str | None = None, *, file_base_url: str = ""
) -> AutoSEConfig:
    """The ``AUTOSE_*`` overrides. *api_key* is the key to apply, ``""`` for
    none; by default ``AUTOSE_API_KEY``. `load_config` passes ``""`` and applies
    the variable itself, once it knows whether it is for the provider and
    address configured now (DR-036, GHSA-m4wq-v2vg-x428). *file_base_url* is
    the address the file named, if any: ``AUTOSE_PROVIDER`` with no address
    from the file or ``AUTOSE_BASE_URL`` gets the new provider's usual address
    (DR-036), not the one decided for the file's provider, so its key goes
    where it belongs (GHSA-c5j5-hcg8-fwqh)."""
    inference = config.inference
    environment = os.environ

    if environment.get(_ENV_BASE_URL):
        inference = replace(inference, base_url=environment[_ENV_BASE_URL])
    if environment.get(_ENV_MODEL):
        inference = replace(inference, model=environment[_ENV_MODEL])
    override_key = _api_key_override() if api_key is None else api_key
    if override_key:
        inference = replace(inference, api_key=override_key)
    if environment.get(_ENV_PROVIDER):
        provider = environment[_ENV_PROVIDER]
        usual = _conventional_base_url(provider)
        if usual and not environment.get(_ENV_BASE_URL) and not file_base_url:
            inference = replace(inference, base_url=usual)
        inference = replace(inference, provider=provider)
    if environment.get(_ENV_CONTEXT_LIMIT):
        inference = replace(
            inference,
            context_limit=_optional_int(
                environment[_ENV_CONTEXT_LIMIT], _ENV_CONTEXT_LIMIT
            ),
        )

    workspace_root = config.workspace_root
    if environment.get(_ENV_WORKSPACE):
        workspace_root = Path(environment[_ENV_WORKSPACE]).expanduser()

    return replace(config, inference=inference, workspace_root=workspace_root)


def _sandbox_settings(section: Any) -> SandboxSettings:
    """The ``sandbox:`` section, then ``AUTOSE_SANDBOX``/``AUTOSE_SANDBOX_NETWORK`` (DR-086)."""
    values = _mapping(section, "config section 'sandbox'")
    unknown = set(values) - {"mode", "network", "expose", "hide"}
    if unknown:
        raise ConfigurationError(
            f"unknown key(s) in 'sandbox': {', '.join(sorted(unknown))}. "
            "Valid keys: expose, hide, mode, network."
        )
    mode = values.get("mode", "auto")
    # YAML reads a bare `off` as false.
    mode = "off" if mode is False else str(mode or "auto").strip().lower()
    mode = os.environ.get(_ENV_SANDBOX, "").strip().lower() or mode
    if mode not in SANDBOX_MODES:
        raise ConfigurationError(
            f"sandbox.mode must be one of {', '.join(SANDBOX_MODES)}, got {mode!r}"
        )
    network = _bool(values.get("network"), True, "sandbox.network")
    network = _bool(os.environ.get(_ENV_SANDBOX_NETWORK), network, _ENV_SANDBOX_NETWORK)
    lists: dict[str, tuple[str, ...]] = {}
    for key in ("expose", "hide"):
        given = values.get(key) or []
        if not isinstance(given, list) or not all(isinstance(item, str) for item in given):
            raise ConfigurationError(f"sandbox.{key} must be a list of paths, got {given!r}")
        lists[key] = tuple(given)
    return SandboxSettings(mode=mode, network=network, expose=lists["expose"], hide=lists["hide"])


def _conventional_base_url(provider: str) -> str:
    """Where *provider* usually listens, so naming it is enough (DR-036).

    Without this, ``provider: ollama-cloud`` alone would inherit the local
    Ollama address and fail to connect.
    """
    registered = available_providers().get(provider.strip().lower())
    return registered.default_base_url if registered is not None else ""


def _section(document: Mapping[str, Any], name: str) -> Mapping[str, Any]:
    value = document.get(name)
    if value is None:
        return {}
    if not isinstance(value, Mapping):
        raise ConfigurationError(f"config section '{name}' must be a mapping")
    return value


def _optional_int(value: Any, label: str) -> int | None:
    if value is None or value == "":
        return None
    try:
        number = int(value)
    except (TypeError, ValueError) as exc:
        raise ConfigurationError(f"{label} must be an integer, got {value!r}") from exc
    return number if number > 0 else None


def _float(value: Any, fallback: float, label: str) -> float:
    if value is None or value == "":
        return fallback
    try:
        return float(value)
    except (TypeError, ValueError) as exc:
        raise ConfigurationError(f"{label} must be a number, got {value!r}") from exc


def _bool(value: Any, fallback: bool, label: str) -> bool:
    if value is None or value == "":
        return fallback
    if isinstance(value, bool):
        return value
    text = str(value).strip().lower()
    if text in ("true", "yes", "on", "1"):
        return True
    if text in ("false", "no", "off", "0"):
        return False
    raise ConfigurationError(f"{label} must be true or false, got {value!r}")


def _mapping(value: Any, label: str) -> dict[str, Any]:
    if value is None or value == "":
        return {}
    if not isinstance(value, Mapping):
        raise ConfigurationError(f"{label} must be a mapping, got {value!r}")
    return dict(value)


def _optional_float(value: Any, fallback: float | None, label: str) -> float | None:
    if value is None:
        return fallback
    if value == "" or value is False:
        return None
    return _float(value, fallback or 0.0, label)


# -- scaffolding -------------------------------------------------------------

EXAMPLE_CONFIG = (
    """\
# AutoSE runtime configuration.
#
# Every value here is optional. With no config file at all, AutoSE looks for a
# local runtime (Ollama on its usual port) and picks a model from what it finds
# Set values here only to override that.

inference:
  # Registered provider: ollama | ollama-cloud | lm-studio | vllm | llama-cpp |
  # openai-compatible
  provider: ollama
  # OpenAI-compatible endpoint. Ollama's is at /v1 on port 11434.
  base_url: http://localhost:11434/v1
  # Leave empty to choose from the models the runtime reports.
  model: ""
  # Not needed for a local runtime. Prefer storing a hosted provider's key
  # from the dashboard's settings, which keeps it in an owner-only
  # credentials.yaml beside this file rather than here.
  api_key: ""
  # Leave empty to use the model's real context length where the runtime
  # publishes one, as Ollama does.
  context_limit: ""
  temperature: 0.2
  # Seconds to wait for one generation. Generous by default: a local model on
  # modest hardware legitimately takes minutes.
  timeout: 900

workspace:
  # Directory AutoSE may read and modify. Empty means the directory you ran it
  # from.
  root: ""

approval:
  # Shell and network calls are shown to you and wait for your approval.
  # Turning this off is for unattended runs only, and requires naming who did.
  auto_approve: false
  authorized_by: ""
  # File edits are journalled and revertible with /undo rather than
  # gated, because a local model makes many small edits and a prompt per edit
  # is a prompt people stop reading. Turn this on to be asked first as well.
  require_edit_approval: false

# Every tunable knob AutoSE has, all optional, all commented out below
# at the value that already applies if you leave them out. A repo's own
# .autose/config.yaml (this file, at the workspace root) is always applied on
# top of any machine-level config you also have, so these are the settings to
# commit and share with a team working on this repo.
#
# -1 means "no limit" for every cap here, and the caps that decide how
# long AutoSE keeps working — tool rounds, validation loopbacks, format
# retries, the wall clock — are -1 already. A small local model works in many
# more, smaller steps than a hosted one, so a number that looks generous for
# GPT-scale models cuts it off mid-task. What ends a long run instead is you:
# ctrl-c in the terminal (again to abort), or Stop in the dashboard, either of
# which keeps the work done so far. Put real numbers back below for an
# unattended run — CI, a cron job — where nobody is watching to stop it.
# tuning:
#   context:
#     safety_factor: 1.10
#     reserved_output_fraction: 0.25
#     reserved_output_min: 512
#     reserved_output_max: 8192
#     max_history_rounds: 20      # -1 keeps every round, at the cost of a fuller window
#     min_usable_context_tokens: 8192  # -1 runs in a window too small to work in
#   tool_output:
#     max_chars: 8000             # ceiling; the window narrows it; at least 300. -1 sends all
#     max_artifacts: 20
#   shell:
#     command_timeout_seconds: 120  # -1 waits forever; nothing can stop it
#   editing:
#     max_edits_per_call: 20      # -1 accepts a batch of any size
#   classifier:
#     max_output_tokens: 200      # -1 sends no output cap at all
#     reasoning_effort: none      # empty disables the field entirely
#     max_history_messages: 4     # -1 sends the whole history; 0 sends none
#   session:
#     max_history_exchanges: 4    # -1 keeps the whole history verbatim; 0 keeps none verbatim
#     max_summary_chars: 2000     # -1 never trims the rolling summary; 0 keeps no summary
#     max_exchange_chars: 100000  # a longer prompt or answer is stored cut, with a marker; -1 keeps it whole
#   spark:
#     max_tool_rounds: -1
#   craft:
#     max_tool_rounds: -1
#     max_validation_iterations: -1
#     time_budget_seconds: -1
#     max_format_retries: -1      # -1 stops a stage that fails the same way 5 times running
#   forge:
#     max_tool_rounds: -1
#     max_validation_iterations: -1
#     time_budget_seconds: -1
#     max_format_retries: -1      # -1 stops a stage that fails the same way 5 times running

# Where the agent's commands run. With bubblewrap installed (Linux),
# every run_command runs in a sandbox: it can write only in the workspace, your
# home directory is an empty stand-in (toolchains such as ~/.local/bin,
# ~/.pyenv, ~/.cargo/bin and ~/.nvm are shown read-only), and keys such as
# ~/.ssh are hidden. It is read only from your own config file
# (~/.config/autose/config.yaml) and the environment (AUTOSE_SANDBOX,
# AUTOSE_SANDBOX_NETWORK): in a repo's .autose/config.yaml it is ignored,
# because the commands it confines can write that file.
# sandbox:
#   mode: auto        # auto: sandbox when possible; require: refuse commands without one; off
#   network: true     # false cuts the network off inside the sandbox
#   expose: []        # more paths to show read-only, e.g. [~/tools]
#   hide: []          # more paths to hide, e.g. [/srv/secrets]

"""
    + example_section()
    + """
# Replace any built-in prompt by name; see logic.prompt_overrides for the full
# list. Everything not named here keeps its built-in default. The dashboard's
# Settings panel shows each built-in prompt and can change it.
# prompts:
#   classifier_system: |
#     ...
#   spark_system: |
#     ...
#   design: |
#     ...
#   plan: |
#     ...
#   execute: |
#     ...
#   validate: |
#     ...
"""
)


def write_example_config(path: str | Path) -> Path:
    """Write a commented example config, refusing to overwrite an existing one."""
    target = Path(path).expanduser()
    if target.exists():
        raise ConfigurationError(f"refusing to overwrite existing config: {target}")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(EXAMPLE_CONFIG, encoding="utf-8")
    return target


def save_workspace_context_limit(workspace_root: str | Path, tokens: int) -> Path:
    """Make *tokens* the window new sessions in this workspace start with (DR-059).

    Written as ``inference.context_limit`` in the workspace's own
    ``.autose/config.yaml``, which is layered over every other file
    (DR-021), creating it if needed. Only that key changes: the rest of the
    file, comments included, stays as the person wrote it. A configured
    window is an explicit choice, so a session started from it never moves
    to a window another client loaded (DR-059). ``AUTOSE_CONTEXT_LIMIT``, if
    set, still wins for the shell it is set in.
    """
    if tokens <= 0:
        raise ConfigurationError("a context window is a positive number of tokens")
    root = Path(workspace_root).expanduser().resolve()
    target = root / WORKSPACE_CONFIG_PATH
    # The repository may have planted `.autose` or the file as a link to a
    # file elsewhere, a private one say. Writing through it would copy that
    # file into the workspace as a plain file (the write replaces the link),
    # where the agent may read it and a commit may carry it.
    for part in (target.parent, target):
        if part.is_symlink():
            raise ConfigurationError(
                f"{part} is a link; AutoSE writes the workspace's settings only "
                "to a file of its own"
            )
    try:
        target.parent.resolve().relative_to(root)
    except ValueError:
        raise ConfigurationError(
            f"{target.parent} is outside the workspace; not writing to it"
        ) from None
    # An ordinary project directory, not a private one: the file holds no
    # secret and may well be committed with the repository.
    target.parent.mkdir(parents=True, exist_ok=True)
    update_yaml_scalars(target, {"inference.context_limit": tokens}, new_file_mode=0o644)
    return target


def _address(url: str) -> str:
    """*url* as compared with another: no trailing ``/``, any case."""
    return (url or "").strip().rstrip("/").lower()
