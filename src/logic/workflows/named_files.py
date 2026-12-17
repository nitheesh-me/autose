"""The files a plan names, read fresh from disk for the execute stage (DR-069).

Execute starts with a clean memory (DR-004): it gets the plan, not the files.
On qwen3:8b it then edited before reading anything, in every run measured:
paths it guessed (`src/calc.py` for `calc.py`) and text it invented, followed
by four to eight turns of listing, failing and re-reading before its first
real edit. The plan already says which files it means. Their current contents
are a fact on disk, not the plan's opinion of them, so handing them over keeps
each stage's memory clean while removing the guessing.
"""

from __future__ import annotations

import re

from ..common.tools.filesystem import read_file
from ..common.workspace import Workspace
from ..errors import WorkspaceEscapeError
from ..settings import setting

__all__ = ["named_files", "named_files_section"]

#: At most this many files are included, in the order the plan names them.
MAX_FILES = 4

#: At most this many characters of file views in all. A file that would go
#: over it is left out whole, not cut, and Execute reads it itself.
MAX_CHARS = 12_000

#: Files known by a name with no extension. A bare word is not taken as a
#: path, or every plan that says "run" or "build" would hand over a script of
#: that name; these names are never ordinary words.
_KNOWN_NAMES = (
    "Makefile", "makefile", "GNUmakefile", "Dockerfile", "Containerfile",
    "Justfile", "justfile", "Procfile", "Gemfile", "Rakefile", "Jenkinsfile",
    "Vagrantfile", "Pipfile",
)

#: A path-like token, with no spaces, ending in a letter, digit or `_`, and one of:
#: a path with a directory whose last part does not start with a dot
#: (`scripts/deploy`, `src/app/main.ts`), a name with an extension (`calc.py`),
#: or one of the names above (`Makefile`), only as a whole token, so
#: `MyMakefile` is not caught. Dotfiles are left out (`.env`, `config/.env`);
#: one with an extension (`.env.local`) is caught as before. The directory
#: part takes the token up to its last `/`, and never stops at an earlier one.
#: Anything it catches that is not a file is ignored.
_PATH_LIKE = re.compile(
    r"(?:[\w.-]*/)+(?![\w.-]*/)(?=[\w-])[\w.-]*\w"
    r"|[\w./-]*\w\.\w+"
    r"|(?<![\w./-])(?:" + "|".join(_KNOWN_NAMES) + r")(?![\w/-])"
)

#: A run of path characters. Every match of `_PATH_LIKE` lies within one.
_RUN = re.compile(r"[\w./-]+")

_HEADING = "# Current contents of the files the plan names"
_NOTE = (
    "Read from disk as this stage started. These are the real paths and the "
    "real text: edit against them."
)


def path_tokens(text: str) -> list[str]:
    """`_PATH_LIKE.findall(text)`, scanning each run of path characters once.

    Within a run there is at most one match, and it starts at the run's first
    character. Whether the directory part matches depends only on what follows
    the run's last `/`, so if it fails at the start it fails at every later
    start, and when it matches it runs to the run's last `\\w`. The extension
    part runs to the run's last `\\w.\\w`, so once it has matched or failed at
    the start, no other match of it starts later. A known name needs the start
    of a run. So each run is matched once from its start, not again from every
    position in it.
    """
    found: list[str] = []
    for run in _RUN.finditer(text):
        match = _PATH_LIKE.match(run.group())
        if match:
            found.append(match.group())
    return found


def named_files(text: str, workspace: Workspace) -> list[str]:
    """Workspace files that *text* names, in the order it first names them."""
    found: list[str] = []
    for token in path_tokens(text):
        try:
            target = workspace.resolve(token)
            # A name too long for the file system raises here, not in resolve.
            if not target.is_file():
                continue
        except (WorkspaceEscapeError, OSError, ValueError):
            continue
        shown = workspace.display(target)
        if shown not in found:
            found.append(shown)
    return found


def named_files_section(text: str, workspace: Workspace) -> str:
    """The current contents of the files *text* names, or ``""`` if none."""
    views: list[str] = []
    used = 0
    for path in named_files(text, workspace):
        if len(views) == setting("workflow.named_files", MAX_FILES):
            break
        view = read_file(path, workspace=workspace)
        if view.startswith("Error") or used + len(view) > setting(
            "workflow.named_file_chars", MAX_CHARS
        ):
            continue
        views.append(view)
        used += len(view)
    if not views:
        return ""
    return "\n\n".join([_HEADING, _NOTE, *views])
