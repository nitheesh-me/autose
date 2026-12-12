# DR-086: Commands Run in a Sandbox

- **Status:** Proposed
- **Date:** 2026-12-12
- **Decision owners:** AutoSE maintainers
- **Scope:** the new `src/logic/common/sandbox.py` (`mount_table`, `resolve_mount`, `table_for`, `wrap`, `shell`, `status`, `refusal`, `notice`); `run_command` (`src/logic/common/tools/shell.py`) in the foreground and, through `start_in_background` (`background.py`) and `ProcessManager.start` (`processes.py`), in the background; a watcher's command (`run_watch_command`, `src/logic/automation.py`); AutoSE's own git calls (`run_git`, `src/logic/common/repository.py`); the `sandbox:` section of the config file and `AUTOSE_SANDBOX`/`AUTOSE_SANDBOX_NETWORK` (`src/logic/config.py`). Refines DR-062 and DR-084; leaves DR-012, DR-030 and DR-085's read-only list as they are.

## Context

`refuse_escaping_command` (DR-084) reads a command's text and refuses the shapes it knows reach outside the workspace. Review after review found shapes it did not know: a path inside a quoted argument, `cd ~/`, a here-document fed to `sh`, a here-document marker inside quotes, a glob that matches `..`, an option value glued to its letter (`file -f/etc/hostname`, `sort -o/abs/x`). Each fix added a rule and the next review found another shape. A reader of command text cannot be complete: the shell, and every program it starts, decides what a command touches, not the text. The code already said so ("These checks are not a sandbox … Anything stronger needs OS-level confinement").

Approval (DR-012) is the gate that decides whether a command runs at all. Under a standing allowance (DR-057) or auto-approval, nobody reads the command, and the shell check was the only thing between the model and the machine.

## Options

Startup cost is the median wall time to run `true` through each, 30 runs (5 for Docker and qemu), measured on the development machine (Linux 7.0, Ubuntu, bubblewrap 0.11.1, Docker 29.6, QEMU 10.2.1 with KVM). A plain `sh -c true` takes 1.4 ms.

| Backend | Startup per command | Isolation | Availability | What breaks |
|---|---|---|---|---|
| **bubblewrap** (`bwrap`, unprivileged user namespaces, no daemon) | 10.7 ms for a minimal sandbox, 15.3 ms with `--unshare-net`; 21.7 ms with this DR's whole table (43 mounts on that machine, cache overlays included), 25.8 ms with the network off as well | Mount, PID, IPC and UTS namespaces; any file can be shown read-only, read-write or hidden; same kernel | Linux only. A package on every major distribution. Ubuntu restricts unprivileged user namespaces through AppArmor and ships a profile for `bwrap`; a kernel or policy without user namespaces has none | Nothing outside the workspace can be written for good; the home directory is a stand-in, so a toolchain not on the list is not found |
| **Container** (Docker or Podman, workspace bind-mounted) | 308 ms for `docker run --rm busybox true`; 102 ms for `docker exec` into a running container | Namespaces and cgroups; a full image of its own | Needs a daemon (Docker) or Podman, and an image; Docker's socket is itself root-equivalent | The image is not the person's machine: their toolchains, virtualenvs and caches are not in it unless the image is built for the project |
| **qemu microvm** | 2,040 ms to boot a kernel (Docker Desktop's 6.12 LinuxKit kernel, busybox root) to a shell and power off | A separate kernel: kernel bugs no longer escape | Needs KVM, a guest kernel and a root image | Everything has to be in the guest image; per command it is two orders of magnitude slower than bubblewrap |
| **Landlock** | 25.7 ms through a Python helper that applies it and runs the command, of which 17.4 ms is starting Python | Restricts which paths a process may write or read; no namespaces | Linux 5.13 and later | It only allows: it cannot hide `~/.ssh` under a readable home without listing every other directory there, and it gives no fresh `/tmp`, PID namespace or network switch |

The numbers confirm the expectation the maintainers started from. bubblewrap with the whole table costs about 20 ms more than no sandbox per command, which no command a model runs will notice. Building the table takes about half a millisecond. A container costs 5 to 15 times as much per command, and qemu about 100 times; qemu belongs only to a later, long-lived VM that commands are sent into. Landlock is a possible second layer, for example for abstract Unix sockets, not a replacement.

## Decision

1. **Every command AutoSE runs for the agent runs in a bubblewrap sandbox where one is available.** That is `run_command` in the foreground and in the background, a watcher's command (it runs what the agent wrote), and AutoSE's own git calls (a repository's config can name a program git runs, `core.fsmonitor`, and the workspace's `.git` is writable by the sandbox). A command started by the person from the Terminals panel (DR-064) does not.
2. **The sandbox is a mount table, in this order.** A later entry covers an earlier one on its own path and below, so what a path is, is decided by the last entry at it or above it (`resolve_mount`).
   1. `/` read-only.
   2. The home directory replaced by an empty directory in memory. That is `$HOME` and, when `HOME` names another directory, the account's own home directory too, where its keys are.
   3. Toolchains under it shown again read-only, when they exist: `~/.local/bin`, `~/.local/lib`, `~/.local/share/uv`, `~/.local/share/pnpm`, `~/.local/share/mise`, `~/.pyenv`, `~/.rbenv`, `~/.nvm`, `~/.volta`, `~/.bun`, `~/.deno`, `~/.elan`, `~/.ghcup`, `~/.opam`, `~/.juliaup`, `~/.dotnet`, `~/.cargo/bin`, `~/.rustup`, `~/.sdkman`, `~/.asdf`, `~/go/bin`, `~/.nix-profile`, `~/miniconda3`, `~/anaconda3`, `~/miniforge3`, `~/.gitconfig` and `~/.config/git`.
   4. Package caches under it shown with a throwaway layer on top: `~/.cache/uv`, `~/.cache/pip`, `~/.cache/pypoetry`, `~/.cache/pre-commit`, `~/.cache/yarn`, `~/.cache/go-build`, `~/.npm/_cacache`, `~/.cargo/registry`, `~/.cargo/git`, `~/go/pkg/mod`, `~/.m2/repository` and `~/.gradle/caches`. An install reads what was downloaded before; what it adds is gone when the command ends.
   5. `/run` replaced by an empty directory, with `/run/systemd/resolve` shown again read-only so names resolve. That hides the session bus, the SSH and GPG agents, and the Docker socket.
   6. A fresh `/tmp` and `/var/tmp`, a minimal `/dev`, and the sandbox's own `/proc`.
   7. Read-only, over the entries above: a repository the workspace sits in, when its working tree is above the workspace, so git finds it (not when it holds the home directory); when the workspace is a linked worktree or a submodule, the `.git` directory its `.git` file names; and the paths the config's `sandbox.expose` names.
   8. The workspace read-write. It is the only read-write entry.
   9. The workspace's `.git`, when it is a directory, mounted again read-write at its own place, then its `config` and `hooks` read-only, when they exist: a program named there runs the next time anyone runs git in the workspace, outside the sandbox. Each is a mount point, which a command can neither rename nor remove, so `mv .git x && mkdir .git` cannot leave them behind and make writable ones. When the workspace is a linked worktree or a submodule, its `.git` is a file naming its git directory, and that file is read-only instead.
   10. Secrets hidden, wherever they are and last, so no entry above can show them again: `~/.ssh`, `~/.gnupg`, `~/.aws`, `~/.azure`, `~/.config/gcloud`, `~/.kube`, `~/.docker`, `~/.netrc`, `~/.git-credentials`, `~/.npmrc`, `~/.pypirc`, `~/.cargo/credentials`, `~/.cargo/credentials.toml`, `~/.config/gh`, `~/.config/hub`, `~/.password-store`, `~/.local/share/keyrings`, `~/.vault-token`, `~/.config/autose`, AutoSE's own config directory, and the paths `sandbox.hide` names. A secret that holds the workspace is not hidden: the person chose that workspace.
3. **The home directory is an empty stand-in, not read-only.** Read-only would leave every key on the machine readable, and the network is on: a command could read `~/.aws/credentials` and send it anywhere. The list of where secrets live is the same kind of list as the shell check's, and as incomplete; an empty home hides what nobody listed. What it costs is the toolchains not on the list, which the person can add with `sandbox.expose`, and caches that are not on the list, which start empty in each command.
4. **Each command gets its own PID, IPC and UTS namespaces, and dies with AutoSE** (`--die-with-parent`): it sees and can signal only its own processes, and a crashed AutoSE takes its commands with it. A background command goes without `--die-with-parent`, because DR-062 lets what it started outlive it (`./start.sh` that starts a server and exits) until it is stopped; closing the session, `atexit` and the SIGTERM/SIGHUP handling stop it, as before.
5. **The environment is the one every child gets today** (DR-073): AutoSE's own `AUTOSE_*` settings removed, nothing else.
6. **The network is kept by default:** tests download fixtures, installs fetch packages, and a model checks a server it started. `sandbox: {network: false}` in the person's config, or `AUTOSE_SANDBOX_NETWORK=0`, cuts it off (`--unshare-net`).
7. **The settings are the person's.** They come from their own config file (`~/.config/autose/config.yaml`, or the file `AUTOSE_CONFIG` names) and the environment, never from a workspace's `.autose/config.yaml`: the commands being confined can write that file. A `sandbox:` section there is ignored, and the start-up warnings say so.
8. **Without a backend** (macOS, Windows, a kernel or policy without unprivileged user namespaces, bubblewrap not installed), commands run as before, under the shell check alone. The start-up warnings say so once, with the reason. Plan and Design keep their read-only allowlist (DR-085, #59) either way. `sandbox: {mode: require}` refuses every command instead, saying why; `mode: off` turns the sandbox off.
9. **The shell check stays.** It runs first, as before, and refuses what it recognises with the message a model can act on. Where there is a sandbox it is a second layer, and the sandbox is the confinement.
10. **Approval is unchanged.** The sandbox does not replace the approval prompt, a standing allowance or auto-approval (DR-012, DR-057): a command is approved, then checked, then run in the sandbox. An allowance still lets a command run without anyone reading it; what that command can then reach is the sandbox's question, not the allowance's.
11. **Timeouts are unchanged** (DR-021, DR-030, DR-085). A foreground command that times out has bubblewrap killed, and the sandbox and everything in it go with it. A background command is still stopped by SIGTERM, then SIGKILL after two seconds (DR-062); in the sandbox the SIGTERM goes to the command's own processes rather than to bubblewrap, which would end the sandbox at once.

## What still escapes

- **Reads of world-readable files outside the workspace and the home directory.** `/etc/hostname`, `/etc/passwd`, `/usr`, `/opt`, other users' world-readable files, and mounted disks are read-only, not hidden. Hiding them would break every program. Secrets outside the home directory need `sandbox.hide`.
- **Secrets in the environment.** The environment is DR-073's: each provider's own key variable (`OPENAI_API_KEY` and the like), a `GITHUB_TOKEN` exported in the shell, are still there for a command to read. Only AutoSE's own `AUTOSE_*` settings are removed.
- **The network.** With the network on, a command can send what it can read to anywhere, and reach services on this machine: anything listening on localhost, and abstract Unix sockets in the host's network namespace. An X server's needs its cookie, which is hidden; but a session bus that listens on an abstract socket (some desktops; on the machine this was measured on it is a file under the hidden `/run/user`) can start programs outside the sandbox. `network: false` closes all of these. Landlock's scoping of abstract sockets (Linux 6.12) could close them with the network on; that is left for later.
- **The workspace itself.** It is read-write, so a command can change any file in it, including code the person runs later outside the sandbox. Under `.git` it can still add files git reads, such as `.git/commondir` (which points git at another directory's config), a `.git` that did not exist when the command started is not protected at all, and neither is a nested repository's or submodule's `.git` below the workspace root. The sandbox confines where a command writes, not what the person later runs.
- **Kernel bugs.** The sandbox shares the kernel; an exploit for it escapes. qemu would close that, at the cost above. A nested user namespace (where the distribution allows one; Ubuntu's AppArmor policy refuses it inside the sandbox) cannot undo the mounts either: the kernel locks a mount table handed to a less privileged namespace, so a hidden path cannot be unmounted to show what is under it, and a read-only one cannot be made writable.
- **Before bubblewrap sets `--die-with-parent`**, a few milliseconds after start, an AutoSE killed outright leaves that command running.
- **Commands the person starts** from the Terminals panel are not sandboxed.

## What breaks

- What a foreground command leaves running ends when it exits (the sandbox ends with bubblewrap); before, it held the output open until the two-minute timeout.
- A toolchain or cache under the home directory that is not on the lists is not found. `sandbox.expose` adds it.
- A command cannot write outside the workspace for good: `pip install --user`, `npm install -g` into the home directory, `git config --global`, writing `~/.bashrc` all fail or vanish with the sandbox.
- In the workspace, `git config` (it writes `.git/config`) and adding a hook fail; `git add`, `git commit` and `git stash` work. A linked worktree's commits fail, because its objects are in the main repository's `.git`, which is shown read-only.
- Each command takes about 20 ms longer to start.

## Consequences

- The shapes the shell check missed have no effect outside the workspace any more where the sandbox runs: a read of a secret finds an empty stand-in, a write outside the workspace fails or vanishes with the command.
- The shell check is no longer the only confinement, so a gap in it is a usability matter (a refusal a model can act on) on machines with bubblewrap, and still a security one without.
- Plan and Design's allowlist is still needed: the sandbox lets a command write the workspace, and those stages must not.
