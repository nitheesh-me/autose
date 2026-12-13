# DR-051: A Read-Only Files View in the Dashboard

- **Status:** Accepted
- **Date:** 2026-10-18
- **Decision owners:** AutoSE maintainers
- **Scope:** new `src/logic/common/browse.py` (`list_workspace`, `read_workspace_file`); `Bridge.files` and `Bridge.file_text` in `src/gui/bridge.py`; `GET /api/files` and `GET /api/file?path=`; new `src/gui/static/files.js` and the file links it puts on commands, steps and Needs you. Amended for `list_files` and `search_files` in `src/logic/common/tools/filesystem.py` (GHSA-3pfj-322f-pvrm).

## Context

A run reads and writes files the person cannot see from the dashboard: a
command waiting for approval names `requirements.txt`, a step says "Writing
app.py", and checking either meant leaving for an editor. People asked to
browse the workspace and to open a named file in place, and to follow a file
while a run writes it.

## Decision

- The dashboard gets a **Files** view: the workspace as a tree, files opened
  in tabs with line numbers and light colouring, and **Watch**, which re-reads
  the open file every three seconds and marks the lines that changed.
- It is **read-only**. Nothing in it writes, renames or deletes.
- Reads go through `Workspace.resolve`, the boundary every tool uses: a path
  outside the root, or a symlink whose target is outside it, is refused (403).
  The folders the tools never walk (`.git`, `.venv`, `node_modules`, caches,
  `.autose`) are neither listed nor read. A file is shown up to 1 MB; a binary
  file is reported, not shown. A listing stops at 5,000 files.
- A file name that exists in the workspace becomes a link wherever the page
  shows a command or a step, and opens in the view.

**Amended (2026-12-12, GHSA-3pfj-322f-pvrm):** Two of the model's tools reached past that boundary: `list_files` passed its `pattern` to `glob` unchecked, so `../*` listed the workspace's parent and `link/*` a folder a symlink points to, and `search_files` read every file its walk listed, a symlink to `~/.aws/credentials` included. `list_files` now refuses a `pattern` that is absolute (`/…`, `\…`) or holds a `..` part, and lists an entry only when the folder it is in lands inside the workspace; `search_files` does not read a symlinked file whose target is outside it. A link is still listed by name, and a `..` part is refused even where it would land inside again. The Validate stage's kept check scripts (`_keep_checks`) skip a link for the same reason.

## Consequences

### Positive

- What a run touches can be read where the run is watched.

### Negative

- Anything in the workspace is readable by whoever holds the dashboard's
  token, `.env` files included. That was already true of the model's tools,
  and the dashboard serves only localhost; it is still a wider reader.
- Watch compares line by line, so an inserted line marks every line after it.

## Alternatives considered

None were recorded: the record describes the view it adds and names no other design it weighed.
The GHSA-3pfj-322f-pvrm amendment closes gaps in two of the model's tools and replaces none of this
record's choices.
