/-
The dashboard as a systemd user service (`src/gui/service.py`): `_quote`, `render_unit` and
`unit_path`. The text of the unit file is modelled exactly; paths are the text `str(Path)` gives
(the differential test draws normalised absolute paths), and `$XDG_CONFIG_HOME` and the home
directory are inputs.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Service

def unitName : String := "autose-dashboard.service"

/-- `str.replace("%", "%%")`. -/
def doublePercent (s : String) : String := String.ofList (s.toList.flatMap fun c =>
  if c == '%' then ['%', '%'] else [c])

/-- `_quote`: `%` doubled; quoted, with `\` and `"` escaped, when empty or holding a space, tab,
quote, backslash, `'`, `$` or `;`. -/
@[py_mirror "gui.service._quote"]
def quote (arg : String) : String :=
  let text := doublePercent arg
  if text != "" && !text.toList.any (fun c => " \t\"\\'$;".toList.contains c) then text
  else "\"" ++ String.ofList (text.toList.flatMap fun c =>
    if c == '\\' then ['\\', '\\'] else if c == '"' then ['\\', '"'] else [c]) ++ "\""

/-- `render_unit(python=, workspace=, port=, host=, pythonpath=)`. -/
@[py_mirror "gui.service.render_unit"]
def renderUnit (python workspace : String) (port : Nat) (host pythonpath : String) : String :=
  let command := " ".intercalate ([python, "-m", "gui", "--service", "--workspace", workspace,
    "--host", host, "--port", toString port].map quote)
  let environment := ["Environment=PYTHONUNBUFFERED=1"] ++
    (if pythonpath != "" then ["Environment=" ++ quote ("PYTHONPATH=" ++ pythonpath)] else [])
  "\n".intercalate ([
    "# Written by `autose --install-service`. Edit freely; run it again to",
    "# regenerate. Enable with: systemctl --user enable --now autose-dashboard",
    "[Unit]",
    "Description=AutoSE dashboard for " ++ doublePercent workspace,
    "After=network.target",
    "",
    "[Service]",
    "Type=simple",
    "WorkingDirectory=" ++ doublePercent workspace,
    "ExecStart=" ++ command] ++ environment ++ [
    "Restart=on-failure",
    "RestartSec=5",
    "",
    "[Install]",
    "WantedBy=default.target",
    ""])

/-- `unit_path()`: under `$XDG_CONFIG_HOME` when it is set and not empty, else `~/.config`. -/
@[py_mirror "gui.service.unit_path"]
def unitPath (xdg : Option String) (home : String) : String :=
  let base := match xdg with
    | some x => if x == "" then home ++ "/.config" else x
    | none => home ++ "/.config"
  base ++ "/systemd/user/" ++ unitName

end AutoSE.Dashboard.Service
