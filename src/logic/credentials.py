"""API keys, kept in their own owner-only file (DR-036).

A hosted provider needs a key; a local one does not (DR-015). Keys are stored
apart from ``config.yaml`` on purpose: that file is meant to be read, copied,
pasted into an issue and — for the repository's ``.autose/config.yaml`` —
committed. A secret in it is one ``git add`` from being published.

So keys live in ``credentials.yaml`` beside the user's config file
(``~/.config/autose`` or ``%APPDATA%/AutoSE``), written atomically and owner-only
(0600, in a 0700 directory when AutoSE creates it). Nothing outside this module
reads the file, and nothing it hands an adapter for display contains a key:
:meth:`CredentialStore.view` returns whether one exists and its last four
characters, never the value.

Where a key comes from, for a provider:

1. the credentials file;
2. the provider's conventional environment variable, when it has one
   (``OLLAMA_API_KEY`` for Ollama Cloud), declared on its
   :class:`~logic.inference.registry.Provider` rather than listed here.

``AUTOSE_API_KEY`` and a legacy ``inference.api_key`` keep working for the
provider in the config file; :mod:`logic.config` applies them.
"""

from __future__ import annotations

import os
import threading
import unicodedata
from dataclasses import dataclass
from pathlib import Path

from .errors import ConfigurationError
from .inference.registry import available_providers
from .user_config import atomic_write_text, read_yaml_mapping, user_config_dir

__all__ = [
    "CREDENTIALS_FILENAME",
    "checked_key",
    "CredentialStore",
    "KeyView",
    "ProviderKey",
    "mask_key",
    "validate_api_key",
]

CREDENTIALS_FILENAME = "credentials.yaml"

#: Longer than any real key, short enough that a pasted file is refused.
_MAX_KEY_LENGTH = 4096

_HEADER = """\
# AutoSE API keys. Written by AutoSE; readable by you alone (0600).
# Never commit or share this file. Delete a key from the dashboard's settings,
# or remove its entry here.
"""


@dataclass(frozen=True)
class KeyView:
    """What may be shown about a key: that it exists, and a recognisable tail."""

    has_key: bool
    #: e.g. ``"••••3f9a"``; empty when there is no key.
    masked: str = ""
    #: ``"stored"``, ``"environment"``, ``"config"``, or ``""`` for none.
    source: str = ""
    #: The masked tail of a key saved in the credentials file that is not the
    #: one shown (``AUTOSE_API_KEY`` overrides it), so it can still be removed;
    #: ``""`` when there is none (#183).
    saved: str = ""
    #: Whether that saved key is the very key shown (``AUTOSE_API_KEY`` holds
    #: the same key); a fact about the two, never either key.
    saved_is_shown: bool = False


def mask_key(key: str) -> str:
    """The last four characters behind a fixed-width mask.

    A short key shows the mask alone: four characters of an eight-character
    secret is half of it.
    """
    if not key:
        return ""
    return "••••" + (key[-4:] if len(key) >= 12 else "")


def validate_api_key(key: str) -> str:
    """Return *key* stripped, or refuse a value that cannot be a header."""
    value = (key or "").strip()
    if not value:
        raise ConfigurationError("the API key is empty")
    if len(value) > _MAX_KEY_LENGTH:
        raise ConfigurationError("that is too long to be an API key")
    if any(char.isspace() or unicodedata.category(char) == "Cc" for char in value):
        # Whitespace or a control character inside a key is a paste error at
        # best, and a header-injection attempt at worst. Every Unicode space
        # (a no-break space, U+3000) and every control character (C0, DEL and
        # C1, such as NEL) counts, not only the ASCII ones.
        raise ConfigurationError("an API key cannot contain spaces or control characters")
    if any(ord(char) > 0xFF for char in value):
        # The key goes into `Authorization: Bearer <key>`, which http.client
        # encodes as Latin-1: a zero-width space or a non-Latin letter would
        # make every request fail with UnicodeEncodeError instead.
        raise ConfigurationError(
            "an API key cannot contain invisible or non-Latin characters "
            "(such as a zero-width space), which cannot be sent in a request header"
        )
    return value


def checked_key(key: str, where: str) -> str:
    """*key* as :func:`validate_api_key` returns it, or a refusal naming *where*
    it came from (a variable, a file), never the key itself (#156)."""
    try:
        return validate_api_key(key)
    except ConfigurationError as exc:
        raise ConfigurationError(f"{where} is not a usable API key: {exc}") from None


class CredentialStore:
    """Load, save and delete one key per provider name."""

    def __init__(self, path: Path | None = None) -> None:
        self._path = path
        self._lock = threading.Lock()

    @property
    def path(self) -> Path:
        # Resolved late, so a test (or a user) that moves the config directory
        # after this object was built still gets the right file.
        return self._path or user_config_dir() / CREDENTIALS_FILENAME

    # -- reading -----------------------------------------------------------

    def _keys(self) -> dict[str, str]:
        document = read_yaml_mapping(self.path)
        section = document.get("providers")
        if not isinstance(section, dict):
            return {}
        keys: dict[str, str] = {}
        for name, entry in section.items():
            value = entry.get("api_key") if isinstance(entry, dict) else None
            if isinstance(value, str) and value.strip():
                keys[str(name).strip().lower()] = value.strip()
        return keys

    def stored(self, provider: str) -> str:
        """The key saved for *provider*, or ``""``. Never logged, never displayed."""
        try:
            return self._keys().get(_name(provider), "")
        except ConfigurationError:
            # A corrupt file must not take the dashboard down with it; it reads
            # as "no key", and saving a key rewrites the file.
            return ""

    def environment(self, provider: str) -> str:
        """The key in *provider*'s conventional environment variable, if any."""
        variable = _variable(provider)
        return os.environ.get(variable, "").strip() if variable else ""

    def resolve(self, provider: str) -> str:
        """The key to use for *provider*: stored first, then its env variable."""
        return self.stored(provider) or self.environment(provider)

    def usable(self, provider: str) -> str:
        """:meth:`resolve`, checked as a key typed into the dashboard is.

        Neither a hand-edited file nor the provider's variable went through
        :meth:`save`, so one holding a character no request header can carry
        is refused here, naming where it came from, never the key (#156).
        Called where the key is about to be used, so a bad variable that
        another key overrides (``AUTOSE_API_KEY``) stops nothing.
        """
        stored = self.stored(provider)
        if stored:
            return checked_key(stored, f"the key saved for {_name(provider)} in {self.path}")
        environment = self.environment(provider)
        if environment:
            return checked_key(environment, _variable(provider))
        return ""

    def view(
        self, provider: str, *, configured: str = "", configured_source: str = "config"
    ) -> KeyView:
        """What a settings page may show. *configured* is the key the
        configured provider uses now, if any, from config or env, and
        *configured_source* says which (``"config"`` or ``"environment"``).

        The key shown is the one in use (#183): a configured key from
        ``AUTOSE_API_KEY``, or one that differs from the saved key, is shown in
        its place, with the saved key's tail in :attr:`KeyView.saved`.
        """
        stored = self.stored(provider)
        if configured and (
            configured_source == "environment" or (stored and stored != configured)
        ):
            return KeyView(
                True, mask_key(configured), configured_source, mask_key(stored),
                bool(stored) and stored == configured,
            )
        if stored:
            return KeyView(True, mask_key(stored), "stored")
        environment = self.environment(provider)
        if environment:
            return KeyView(True, mask_key(environment), "environment")
        if configured:
            return KeyView(True, mask_key(configured), configured_source)
        return KeyView(False)

    def stamp(self) -> tuple[int, int, int] | None:
        """What changes whenever the file does: inode, size and mtime (DR-058).

        A ``stat``, not a read, so it is cheap enough to ask before every turn.
        Every save replaces the file with a new one (a new inode), so a save is
        seen even within the filesystem's timestamp resolution; an edit made by
        hand changes the size or the time. ``None`` when there is no file.
        """
        try:
            info = os.stat(self.path)
        except OSError:
            return None
        return (info.st_ino, info.st_size, info.st_mtime_ns)

    def providers(self) -> tuple[str, ...]:
        """Names with a stored key."""
        try:
            return tuple(sorted(self._keys()))
        except ConfigurationError:
            return ()

    # -- writing -----------------------------------------------------------

    def save(self, provider: str, key: str) -> None:
        """Store *key* for *provider*, replacing any previous one."""
        name = _name(provider)
        if not name:
            raise ConfigurationError("which provider is this key for?")
        value = validate_api_key(key)
        with self._lock:
            keys = self._keys_or_empty()
            keys[name] = value
            self._write(keys)

    def delete(self, provider: str) -> bool:
        """Forget *provider*'s key. Returns whether there was one."""
        name = _name(provider)
        with self._lock:
            keys = self._keys_or_empty()
            if name not in keys:
                return False
            del keys[name]
            self._write(keys)
        return True

    def _keys_or_empty(self) -> dict[str, str]:
        try:
            return self._keys()
        except ConfigurationError:
            # Unreadable: start over rather than refuse to save forever. The
            # broken file is replaced atomically, not appended to.
            return {}

    def _write(self, keys: dict[str, str]) -> None:
        import yaml

        document = {
            "providers": {name: {"api_key": keys[name]} for name in sorted(keys)}
        }
        atomic_write_text(
            self.path,
            _HEADER + yaml.safe_dump(document, sort_keys=False),
            mode=0o600,
        )


class ProviderKey:
    """One provider's key in use, kept in step with the credentials file (DR-058).

    Whoever holds a key for a while — an open session, the dashboard's default
    for new ones — asks :meth:`check` before it next uses it. When the file
    has not changed that is one ``stat``. When it has, and the key resolved
    for this provider differs from the one seen last, the holder moves to the
    new one; a key that was removed falls back to the key that came from
    elsewhere (``AUTOSE_API_KEY``, a legacy config entry), if there was one.

    A change to *another* provider's key leaves this one alone, so a key given
    on the command line is not displaced by an unrelated save.
    """

    def __init__(
        self,
        store: CredentialStore,
        provider: str,
        key: str,
        *,
        elsewhere: str = "",
        pinned: bool = False,
    ) -> None:
        """*elsewhere* is the key this provider has from outside the file and
        its variable (``AUTOSE_API_KEY``), given by whoever knows where *key*
        came from: it may equal the stored key, so it cannot be told apart by
        comparison. A *key* that differs from what resolves came from
        elsewhere too (a legacy config entry, say)."""
        self._store = store
        self.provider = _name(provider)
        #: The key the holder uses now. Never logged or displayed.
        self.key = key
        self._stamp = store.stamp()
        self._seen = store.resolve(self.provider)
        #: A key that did not come from the file or the provider's variable.
        self._elsewhere = elsewhere or (key if key != self._seen else "")
        #: The key stays as given whatever the file says: it was withheld
        #: from an address the user did not choose (GHSA-c5j5-hcg8-fwqh).
        self._pinned = pinned

    def check(self) -> bool:
        """Whether the key changed since the last check; :attr:`key` is the new one."""
        if self._pinned:
            return False
        stamp = self._store.stamp()
        if stamp == self._stamp:
            return False
        fresh = self._store.resolve(self.provider)
        key = fresh or self._elsewhere
        if fresh and fresh != self._seen and key != self.key:
            # About to be sent: refused if no header can carry it (#156),
            # before anything is recorded, so every turn says so until fixed.
            self._store.usable(self.provider)
        self._stamp = stamp
        if fresh == self._seen:
            return False
        self._seen = fresh
        if key == self.key:
            return False
        self.key = key
        return True


def _name(provider: str) -> str:
    return (provider or "").strip().lower()


def _variable(provider: str) -> str:
    """*provider*'s conventional key variable (``OLLAMA_API_KEY``), or ``""``."""
    registered = available_providers().get(_name(provider))
    return registered.api_key_env if registered is not None else ""
