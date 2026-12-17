"""`python3 scripts/report.py`: read the inputs, assemble the model, write the pages."""

from __future__ import annotations

import argparse
import ast
import json
import re
import shutil
import subprocess
import sys
import time
import webbrowser
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

from . import assemble, astcov, covdata, explorer, extraction, grammar_coverage, inputs
from .models import Models
from .render import Site

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        prog="scripts/report.py",
        description="Generate the verified-SE report (coverage, correspondence, correlation) "
                    "as static HTML.")
    p.add_argument("--out", type=Path, default=Path("build/report"),
                   help="output folder (default build/report; git-ignored)")
    p.add_argument("--cache", type=Path, default=Path("build/report-cache"),
                   help="GitHub, model, coverage and history caches (default build/report-cache)")
    p.add_argument("--root", type=Path, default=ROOT, help="repository root")
    p.add_argument("--coverage-data", type=Path,
                   help="a .coverage file from the differential tests (default: the cache's "
                        ".coverage, if any)")
    p.add_argument("--run-coverage", action="store_true",
                   help="run tests/model/test_differential*.py under coverage.py first, into "
                        "the cache (slow: run it through the heavy-command runner)")
    p.add_argument("--models", dest="models", action="store_true",
                   help="call the local Ollama models for suggestions (answers are cached)")
    p.add_argument("--no-models", dest="models", action="store_false",
                   help="never call a model; cached answers are still used (the default)")
    p.add_argument("--offline", action="store_true", help="never call gh; use the cache")
    p.add_argument("--refresh-github", action="store_true", help="fetch issues and PRs anew")
    p.add_argument("--no-history", action="store_true", help="do not record this run")
    p.add_argument("--open", action="store_true", help="open index.html when done")
    p.add_argument("--quiet", action="store_true")
    p.set_defaults(models=False)
    return p.parse_args(argv)


def gather(args: argparse.Namespace) -> assemble.Inputs:
    root: Path = args.root.resolve()
    cache = (root / args.cache) if not args.cache.is_absolute() else args.cache
    spec = root / "spec"
    present: dict[str, bool] = {}

    def note(name: str, value: Any) -> Any:
        present[name] = value is not None and value != {} and value != []
        return value

    cov_json = note("spec/coverage.json", inputs.read_json(spec / "coverage.json"))
    corr_json = note("spec/correspondence.json", inputs.read_json(spec / "correspondence.json"))
    note("spec/COVERAGE.md", (spec / "COVERAGE.md").exists() or None)
    note("spec/CORRESPONDENCE.md", (spec / "CORRESPONDENCE.md").exists() or None)
    note("spec/CORRESPONDENCE-PLAN.md", (spec / "CORRESPONDENCE-PLAN.md").exists() or None)
    claim_files = note("spec/claims/*.toml", inputs.load_claim_files(root))
    drs = note("docs/DecisionRecords/*.md", inputs.load_decision_records(
        root, {k: v.get("file", "") for k, v in claim_files.items()}))
    lean = inputs.LeanSources.load(root)
    note("spec/AutoSEModel/**/*.lean", lean.files or None)
    scope_md = note("spec/SCOPE.md", inputs.read_text(spec / "SCOPE.md"))
    scope_fns = note("spec/scope/functions.toml",
                     inputs.load_scope_functions(spec / "scope" / "functions.toml"))

    # every module in src/, and the sources of the mirrored ones
    all_modules: dict[str, str] = {}
    for path in sorted((root / "src").rglob("*.py")):
        rel = str(path.relative_to(root))
        mod = rel[4:-3].replace("/", ".")
        if mod.endswith(".__init__"):
            mod = mod[:-9]
        all_modules[mod] = rel
    python: dict[str, inputs.PySource] = {}
    for m in (corr_json or {}).get("part2", {}).get("modules", []):
        src = inputs.load_python(root, m["file"])
        if src is not None:
            python[m["file"]] = src
    tests = inputs.scan_tests(root)
    note("tests/**", tests or None)

    github = inputs.load_github(cache / "github.json", args.refresh_github, args.offline)
    present["GitHub cache"] = bool(github.get("issues") or github.get("prs"))
    commit = inputs.head_commit(root) or (corr_json or {}).get("commit", "")

    # coverage.py data
    data_file = args.coverage_data or (cache / ".coverage")
    if args.run_coverage:
        corr_mod = inputs.load_correspondence(root)
        if corr_mod is None:
            sys.exit("--run-coverage needs scripts/correspondence.py")
        data_file = (cache / ".coverage").resolve()
        data_file.parent.mkdir(parents=True, exist_ok=True)
        if data_file.exists():
            data_file.unlink()
        corr_mod.run_coverage(data_file)
    filecov = None
    source = ""
    if data_file.exists():
        try:
            filecov = covdata.load(data_file, root, cache)
            stamp = datetime.fromtimestamp(data_file.stat().st_mtime, UTC)
            source = f"{data_file} ({stamp:%Y-%m-%d %H:%M} UTC)"
        except Exception as exc:  # noqa: BLE001 - a broken data file must not stop the report
            print(f"report: cannot read {data_file}: {exc}", file=sys.stderr)
    present["coverage.py data"] = filecov is not None

    history_path = cache / "history.json"
    history = inputs.read_json(history_path) or []
    if not history:
        history = seed_history(root)

    return assemble.Inputs(
        commit=commit, generated=datetime.now(UTC).strftime("%Y-%m-%d %H:%M UTC"),
        coverage_json=cov_json, correspondence=corr_json, claim_files=claim_files,
        decision_records=drs, lean=lean, python=python, all_modules=all_modules,
        tests=tests, github=github, git_prs=inputs.merged_prs_from_git(root),
        git_issue_commits=inputs.issue_mentions_in_git(root),
        scope_groups=inputs.load_scope_md(scope_md), scope_functions=scope_fns or {},
        filecov=filecov, history=history, docs_present=present, coverage_source=source,
        dead_code_fallback=pragma_lines(python, filecov))


def pragma_lines(python: dict[str, inputs.PySource],
                 filecov: dict[str, covdata.FileCoverage] | None) -> list[dict[str, Any]]:
    """`# pragma: no cover` lines inside functions of the mirrored modules: the fallback
    list of dead-code candidates until the strict gate's own list is in correspondence.json."""
    out = []
    pragma = re.compile(covdata.EXCLUDE)
    for rel, src in python.items():
        module = rel[4:-3].replace("/", ".")
        try:
            tree = ast.parse("\n".join(src.lines))
        except SyntaxError:
            continue
        owners = [(node.lineno, node.end_lineno or node.lineno, qual)
                  for qual, node in inputs.function_nodes(tree.body)]
        for i, line in enumerate(src.lines, 1):
            if not pragma.search(line):
                continue
            inside = [o for o in owners if o[0] < i <= o[1]]
            if inside:
                owner = max(inside, key=lambda o: o[0])
                out.append({"module": module, "function": owner[2], "line": i,
                            "why": "marked `# pragma: no cover`", "source": "pragma"})
    _ = filecov
    return out


def seed_history(root: Path, limit: int = 12) -> list[dict[str, Any]]:
    """Earlier points for the trend lines, from the committed spec/coverage.json (claims) and
    spec/correspondence.json (functions, branches, state) of recent commits."""
    log = inputs.git(root, "log", f"-{limit}", "--format=%H %cI", "--",
                     "spec/coverage.json", "spec/correspondence.json").split("\n")
    out = []
    for line in reversed([x for x in log if x.strip()]):
        sha, when = line.split(" ", 1)
        stats: dict[str, float | None] = {}
        try:
            cov = json.loads(inputs.git(root, "show", f"{sha}:spec/coverage.json") or "null")
        except ValueError:
            cov = None
        if cov:
            by = cov.get("summary", {}).get("by_status", {})
            stats.update(proved=by.get("proved", 0), refuted=by.get("refuted", 0),
                         unmodelled=by.get("unmodelled", 0),
                         out_of_scope=by.get("out-of-scope", 0))
        try:
            corr = json.loads(inputs.git(root, "show", f"{sha}:spec/correspondence.json")
                              or "null")
        except ValueError:
            corr = None
        if corr:
            t = corr.get("part2", {}).get("totals", {})
            b = t.get("branches") or {}
            stats.update(functions_mirrored=t.get("functions_mirrored"),
                         mirrors_diff_tested=t.get("mirrors_diff_tested"),
                         branch_pct=round(100 * b["hit"] / b["total"], 1)
                         if b.get("total") else None,
                         state_fields=t.get("state_fields_modelled"))
        if stats:
            out.append(assemble.history_entry(sha, when[:16].replace("T", " "), stats))
    return out


THEME_BLOCK = re.compile(r'^:root(?:\[data-theme="dark"\])? \{\n(?:.*\n)*?\}', re.M)


def theme_tokens(root: Path) -> str:
    """The theme's custom-property blocks (light `:root` and dark), taken from the dashboard's
    own stylesheet so the report follows it; a snapshot is the fallback."""
    css = inputs.read_text(root / "src" / "gui" / "static" / "app.css") or ""
    blocks = [b for b in THEME_BLOCK.findall(css) if "--paper" in b]
    if len(blocks) >= 2:
        return "/* theme tokens from src/gui/static/app.css */\n" + "\n\n".join(blocks[:2]) + "\n"
    return (HERE / "static" / "tokens-fallback.css").read_text(encoding="utf-8")


def copy_assets(root: Path, out: Path) -> None:
    assets = out / "assets"
    assets.mkdir(parents=True, exist_ok=True)
    css = (HERE / "static" / "report.css").read_text(encoding="utf-8")
    (assets / "report.css").write_text(theme_tokens(root) + "\n" + css, encoding="utf-8")
    for name in ("report.js", "graph.js"):
        shutil.copy2(HERE / "static" / name, assets / name)
    favicon = root / "src" / "gui" / "static" / "favicon.svg"
    if favicon.exists():
        shutil.copy2(favicon, assets / "favicon.svg")
    else:
        (assets / "favicon.svg").write_text(
            '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"/>', encoding="utf-8")
    vendor = assets / "vendor"
    vendor.mkdir(exist_ok=True)
    for path in (HERE / "vendor").iterdir():
        target = vendor / (path.name + (".txt" if path.name == "NOTICE" else ""))
        shutil.copy2(path, target)
    fonts = assets / "fonts"
    fonts.mkdir(exist_ok=True)
    for path in (root / "src" / "gui" / "static" / "fonts").glob("*"):
        if path.suffix in (".woff2", ".txt"):
            shutil.copy2(path, fonts / path.name)


LINK = re.compile(r'(?:href|src)="([^"#?:]+\.(?:html|js|css|svg|txt|woff2|json))(#[^"]*)?"')
ID = re.compile(r'\bid="([^"]+)"')


def check_links(out: Path) -> list[str]:
    """Every relative href/src in the output resolves to a file, and every `#anchor` on a
    page of the report to an id on that page."""
    problems = []
    ids: dict[Path, set[str]] = {}
    pages = sorted(out.rglob("*.html"))
    for p in pages:
        ids[p] = set(ID.findall(p.read_text(encoding="utf-8")))
    for p in pages:
        text = p.read_text(encoding="utf-8")
        for m in LINK.finditer(text):
            target = (p.parent / m.group(1)).resolve()
            if not target.exists():
                problems.append(f"{p.relative_to(out)}: {m.group(1)} does not exist")
                continue
            frag = (m.group(2) or "")[1:]
            if frag and target.suffix == ".html" and frag not in ids.get(target, set()) \
                    and not frag.startswith("L"):
                problems.append(f"{p.relative_to(out)}: {m.group(1)}#{frag} has no such id")
        for m in re.finditer(r'href="#([^"]+)"', text):
            if m.group(1) not in ids[p] and m.group(1) != "main":
                problems.append(f"{p.relative_to(out)}: #{m.group(1)} has no such id")
    return problems


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    t0 = time.time()
    root = args.root.resolve()
    out = args.out if args.out.is_absolute() else Path.cwd() / args.out
    cache = (root / args.cache) if not args.cache.is_absolute() else args.cache
    inp = gather(args)
    t1 = time.time()
    models = Models(cache / "models.json", args.models)
    model = assemble.build(inp, models)
    model["extraction"] = extraction.load(root, model["meta"]["commit"], model["meta"]["repo"])
    man_path = root / "spec" / "PyExtracted" / "manifest.json"
    man = json.loads(man_path.read_text(encoding="utf-8")) if man_path.exists() else None
    try:
        model["grammar"] = grammar_coverage.compute(root, man, inp.filecov, cache)
    except Exception as exc:  # noqa: BLE001 - the report still renders without this tab
        print(f"report: grammar coverage skipped: {type(exc).__name__}: {exc}", file=sys.stderr)
        model["grammar"] = None
    try:
        model["astcov"] = astcov.compute(
            root, inp.filecov, man, cache, inp.coverage_source)
    except Exception as exc:  # noqa: BLE001 - the report still renders without this tab
        print(f"report: AST coverage skipped: {type(exc).__name__}: {exc}", file=sys.stderr)
        model["astcov"] = None
    try:
        model["explorer"] = explorer.compute(root, man, model, inp.lean)
    except Exception as exc:  # noqa: BLE001 - the report still renders without this tab
        print(f"report: code explorer skipped: {type(exc).__name__}: {exc}", file=sys.stderr)
        model["explorer"] = None
    models.save()
    t2 = time.time()
    if out.exists():
        for child in out.iterdir():
            if child.is_dir():
                shutil.rmtree(child)
            else:
                child.unlink()
    out.mkdir(parents=True, exist_ok=True)
    copy_assets(root, out)
    site = Site(model, out)
    site.all()
    t3 = time.time()
    if not args.no_history:
        cache.mkdir(parents=True, exist_ok=True)
        (cache / "history.json").write_text(json.dumps(model["history"], indent=1) + "\n",
                                            encoding="utf-8")
    problems = check_links(out)
    if not args.quiet:
        tiles = {t["key"]: t["value"] for t in model["summary"]["tiles"]}
        print(f"report: {site.written} files in {out} "
              f"(read {t1 - t0:.1f}s, assemble {t2 - t1:.1f}s, render {t3 - t2:.1f}s); "
              f"proved {tiles['proved']}, mirrored {tiles['functions_mirrored']}, "
              f"branches {tiles['branch_pct']}%")
        if models.calls or models.failed:
            print(f"report: models: {models.calls} calls"
                  + (f", failed: {models.failed}" if models.failed else ""))
    for p in problems[:20]:
        print(f"report: broken link: {p}", file=sys.stderr)
    if args.open:
        index = out / "index.html"
        if shutil.which("xdg-open"):
            subprocess.Popen(["xdg-open", str(index)],  # noqa: S603,S607
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        else:
            webbrowser.open(index.as_uri())
    return 1 if problems else 0
