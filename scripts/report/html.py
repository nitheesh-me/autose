"""HTML building blocks shared by every page: the layout, chips, bars and tables."""

from __future__ import annotations

import html as _html
from typing import Any

CUR = ' aria-current="page"'

NAV = [("index.html", "Overview", "overview"), ("dr/index.html", "Decision Records", "drs"),
       ("corr/index.html", "Correspondence", "corr"), ("explore/index.html", "Code explorer", "explore"), ("extract/index.html", "Extraction", "extract"),
       ("grammar/index.html", "Python grammar", "grammar"), ("astcov/index.html", "AST coverage", "astcov"),
       ("links/index.html", "Correlation", "links"), ("scope.html", "Scope", "scope")]

STATUS = {  # status -> (icon, label)
    "proved": ("✓", "proved"), "refuted": ("✗", "refuted"),
    "unmodelled": ("○", "unmodelled"), "out-of-scope": ("⊘", "out of scope"),
}


def e(text: Any) -> str:
    return _html.escape("" if text is None else str(text))


def chip(status: str, label: str | None = None) -> str:
    icon, text = STATUS.get(status, ("•", status))
    return (f'<span class="chip st-{e(status)}"><span class="ico" aria-hidden="true">{icon}'
            f'</span>{e(label or text)}</span>')


def tag(text: str, cls: str = "") -> str:
    return f'<span class="tag {cls}">{e(text)}</span>'


def flag_chip(ok: bool | None, yes: str, no: str, na: str = "n/a", quiet: bool = False) -> str:
    """A yes/no chip. *quiet* draws "no" in pencil rather than red, for a column where no
    is the common case and not a failure."""
    if ok is None:
        return f'<span class="chip st-na"><span class="ico" aria-hidden="true">–</span>{e(na)}</span>'
    if ok:
        return f'<span class="chip st-proved"><span class="ico" aria-hidden="true">✓</span>{e(yes)}</span>'
    cls = "st-na" if quiet else "st-missing"
    return f'<span class="chip {cls}"><span class="ico" aria-hidden="true">\u2717</span>{e(no)}</span>'


def pct(hit: int, total: int) -> str:
    return f"{100 * hit / total:.0f}%" if total else "n/a"


def ratio_bar(hit: int, total: int, label: str = "") -> str:
    """A small meter: hit of total, with the numbers as text beside it."""
    if not total:
        return '<span class="meter-na">–</span>'
    w = 100 * hit / total
    cls = "lo" if w < 40 else "mid" if w < 80 else "hi"
    return (f'<span class="meter {cls}" role="img" aria-label="{e(label)} {hit} of {total}">'
            f'<span style="width:{w:.1f}%"></span></span>'
            f'<span class="num">{hit}/{total}</span>')


def settled_bar(counts: dict[str, int]) -> str:
    total = sum(counts.values())
    if not total:
        return ""
    parts = []
    desc = []
    for key in ("proved", "refuted", "unmodelled", "out-of-scope"):
        n = counts.get(key, 0)
        if n:
            parts.append(f'<span class="seg seg-{key}" style="flex:{n}" title="{n} {STATUS[key][1]}"></span>')
            desc.append(f"{n} {STATUS[key][1]}")
    return (f'<span class="settled" role="img" aria-label="{e(", ".join(desc))}">'
            + "".join(parts) + "</span>")


def sparkline(series: list[float], label: str) -> str:
    if len(series) < 2:
        return ""
    lo, hi = min(series), max(series)
    span = (hi - lo) or 1
    pts = " ".join(f"{100 * i / (len(series) - 1):.1f},{22 - 20 * (v - lo) / span:.1f}"
                   for i, v in enumerate(series))
    return (f'<svg class="spark" viewBox="0 0 100 24" preserveAspectRatio="none" role="img" '
            f'aria-label="{e(label)} over the last {len(series)} runs">'
            f'<polyline points="{pts}" fill="none" vector-effect="non-scaling-stroke"/></svg>')


def delta_badge(delta: float | None, good: str, unit: str = "") -> str:
    if delta is None:
        return '<span class="delta d-none" title="no earlier run to compare with">first run</span>'
    if delta == 0:
        return '<span class="delta d-flat">— no change</span>'
    up = delta > 0
    better = (up and good == "up") or (not up and good == "down")
    cls = "d-flat" if good == "flat" else ("d-good" if better else "d-bad")
    arrow = "▲" if up else "▼"
    num = f"{delta:+g}{unit}"
    word = "" if good == "flat" else (" better" if better else " worse")
    return (f'<span class="delta {cls}"><span aria-hidden="true">{arrow}</span> {e(num)}'
            f'<span class="sr-only">{word} since the previous run</span></span>')


def page(root: str, title: str, section: str, body: str, crumbs: list[tuple[str, str]],
         meta: dict[str, Any], scripts: list[str] | None = None, wide: bool = False) -> str:
    nav = "".join(
        f'<a href="{root}{href}"{CUR if key == section else ""}>{e(label)}</a>'
        for href, label, key in NAV)
    crumb = ""
    if crumbs:
        crumb = '<nav class="crumbs" aria-label="Breadcrumb"><ol>' + "".join(
            f'<li><a href="{root}{h}">{e(t)}</a></li>' if h else f'<li aria-current="page">{e(t)}</li>'
            for t, h in crumbs) + "</ol></nav>"
    extra = "".join(f'<script src="{root}{s}"></script>' for s in scripts or [])
    commit = meta.get("commit", "")
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(title)} · verified-SE report</title>
<link rel="icon" href="{root}assets/favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="{root}assets/report.css">
<script>try{{var t=localStorage.getItem("vse-theme");if(t)document.documentElement.dataset.theme=t;}}catch(_){{}}</script>
</head>
<body data-root="{root}">
<a class="skip" href="#main">Skip to content</a>
<header class="top">
  <a class="brand" href="{root}index.html" aria-label="verified-SE report: overview">
    <svg viewBox="0 0 32 32" aria-hidden="true"><rect x="3" y="3" width="26" height="26" rx="3" fill="none" stroke="currentColor" stroke-width="2"/><path d="M9 17l5 5 9-12" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg>
    <span><b>AutoSE</b> <span class="hand">verified-SE</span></span>
  </a>
  <nav class="main-nav" aria-label="Report sections">{nav}</nav>
  <div class="search" role="search">
    <label class="sr-only" for="q">Search claims, functions and theorems</label>
    <input id="q" type="search" placeholder="Search  /" autocomplete="off" aria-controls="q-results" aria-expanded="false" aria-autocomplete="list" role="combobox">
    <ul id="q-results" role="listbox" hidden></ul>
  </div>
  <button class="theme" type="button" aria-label="Switch between light and dark" title="Light / dark">
    <svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="5" fill="none" stroke="currentColor" stroke-width="2"/><path d="M12 7a5 5 0 0 1 0 10z" fill="currentColor"/></svg>
  </button>
</header>
<main id="main" class="{'wide' if wide else ''}" tabindex="-1">
{crumb}
{body}
</main>
<footer class="foot">
  <span class="lbl">Report at</span> <a href="{e(meta.get("repo", ""))}/commit/{e(commit)}"><code>{e(commit[:12])}</code></a>
  <span class="sep">·</span> <span class="lbl">generated</span> {e(meta.get("generated", ""))}
  <span class="sep">·</span> <a href="{root}about.html">About this report</a>
</footer>
{extra}<script src="{root}assets/report.js"></script>
</body>
</html>
"""


def table(head: list[tuple[str, str]], rows: list[list[str]], cls: str = "",
          sortable: bool = True, caption: str = "", row_attrs: list[str] | None = None) -> str:
    """*head* is [(label, kind)], kind in "", "num", "text"; cells are HTML already. On
    narrow screens a `stack` table shows each row as a card, labelled from the head."""
    ths = "".join(
        f'<th scope="col" class="{k}"' + (f' aria-sort="none"><button type="button">{e(h)}</button></th>'
                                          if sortable and h else f">{e(h)}</th>")
        for h, k in head)
    labels = [h for h, _ in head]
    body = []
    for i, r in enumerate(rows):
        attrs = row_attrs[i] if row_attrs else ""
        cells = "".join(f'<td data-label="{e(labels[j])}" class="{head[j][1]}">{c}</td>'
                        for j, c in enumerate(r))
        body.append(f"<tr{attrs}>{cells}</tr>")
    cap = f"<caption>{e(caption)}</caption>" if caption else ""
    sort = " sortable" if sortable else ""
    return (f'<div class="table-wrap"><table class="grid stack{sort} {cls}">{cap}<thead><tr>{ths}'
            f'</tr></thead><tbody>{"".join(body)}</tbody></table></div>')
