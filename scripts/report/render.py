"""The pages. Each function takes the assembled model and returns HTML; `write_all` writes
every page and the client-side data files under the output folder."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path
from typing import Any

from .assemble import dr_page, function_page, module_page, slug
from .highlight import lean_lines, python_lines
from .html import (
    STATUS,
    chip,
    delta_badge,
    e,
    flag_chip,
    page,
    pct,
    ratio_bar,
    settled_bar,
    sparkline,
    table,
    tag,
)

HYP = "hypothesis"
CUR = ' aria-current="page"'
DOT = " \u00b7 "
MARKS_NOTE = " \u00b7 marks from the coverage data file, totals from correspondence.json"
NO_MARKS = "no coverage data file: lines are not marked"
NONE_NAMED = '<li class="muted">none named</li>'
NONE_LINKED = '<li class="muted">none linked</li>'
NONE = '<span class="muted">none</span>'
CHECK, CROSS = "\u2713", "\u2717"


class Site:
    def __init__(self, model: dict[str, Any], out: Path) -> None:
        self.m = model
        self.out = out
        self.meta = model["meta"]
        self.written = 0
        self._py_cache: dict[str, list[str]] = {}

    # -- helpers --------------------------------------------------------------------------

    def write(self, rel: str, html: str) -> None:
        path = self.out / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(html, encoding="utf-8")
        self.written += 1

    def page(self, rel: str, title: str, section: str, body: str,
             crumbs: list[tuple[str, str]], **kw: Any) -> None:
        root = "../" * rel.count("/")
        self.write(rel, page(root, title, section, body, crumbs, self.meta, **kw))

    def claim_link(self, cid: str, root: str) -> str:
        c = self.m["claims"].get(cid)
        if not c:
            return f"<code>{e(cid)}</code>"
        return (f'<a class="claim-ref" href="{root}{dr_page(c["dr"])}#{slug(cid)}">'
                f'<code>{e(cid)}</code></a>')

    def fn_link(self, name: str, root: str, short: bool = False) -> str:
        f = self.m["functions"].get(name)
        label = (f["qualname"] if f and short else name)
        if f:
            return f'<a href="{root}{function_page(name)}"><code>{e(label)}</code></a>'
        return f"<code>{e(label)}</code>"

    def py_ref(self, p: dict[str, Any], root: str) -> str:
        if p.get("href"):
            return f'<a href="{root}{p["href"]}"><code>{e(p["name"])}</code></a>' + (
                f' <span class="muted small">({e(p["kind"])})</span>'
                if p["kind"] not in ("function",) else "")
        if p.get("url"):
            return (f'<a href="{e(p["url"])}"><code>{e(p["name"])}</code></a> <span class="muted '
                    f'small">(module not mirrored)</span>')
        return f'<code>{e(p["name"])}</code> <span class="muted small">(not found)</span>'

    def test_link(self, tid: str) -> str:
        if tid == HYP:
            return ('<span class="muted" title="coverage.py records Hypothesis\' runner, not '
                    'the test">a Hypothesis property test</span>')
        t = self.m["tests"].get(tid)
        file, _, func = tid.rpartition("::")
        stem = file.rsplit("/", 1)[-1].removesuffix(".py").removeprefix("test_")
        label = f'<code>{e(func or tid)}</code> <span class="muted small">{e(stem)}</span>'
        if not t:
            return label
        x = ' <span class="tag t-xfail" title="expected to fail: a known finding">xfail</span>' \
            if t["xfail"] else ""
        return f'<a href="{e(t["url"])}" title="{e(tid)}">{label}</a>{x}'

    def issue_link(self, n: int) -> str:
        i = self.m["issues"].get(str(n)) or self.m["prs"].get(str(n))
        if not i:
            return f'<a href="{e(self.meta["repo"])}/issues/{n}">#{n}</a>'
        state = (i.get("state") or "").lower()
        kind = "PR" if i.get("kind") == "pr" else "issue"
        icon = {"open": "○", "closed": "✓", "merged": "✓"}.get(state, "•")
        return (f'<a class="gh gh-{e(state)}" href="{e(i.get("url"))}" title="{e(kind)} '
                f'{e(state)}: {e(i.get("title"))}"><span aria-hidden="true">{icon}</span> '
                f'{"PR " if kind == "PR" else ""}#{n}<span class="sr-only"> ({e(state)})</span></a>')

    def lean_pre(self, block: dict[str, Any], highlight_line: int | None = None) -> str:
        lines = lean_lines(block["lines"])
        rows = []
        for i, code in enumerate(lines):
            n = block["start"] + i
            cls = ' class="here"' if n == highlight_line else ""
            rows.append(f'<tr{cls}><td class="ln">{n}</td><td class="code">{code or " "}</td></tr>')
        return f'<table class="src lean"><tbody>{"".join(rows)}</tbody></table>'

    # -- overview -------------------------------------------------------------------------

    def overview(self) -> None:
        s = self.m["summary"]
        tiles = []
        for t in s["tiles"]:
            v = t["value"]
            value = "n/a" if v is None else f"{v:g}{t['unit']}"
            total = f'<span class="of">/ {t["total"]}</span>' if t.get("total") else ""
            tiles.append(f"""<a class="tile" href="{e(t['href'])}">
  <span class="lbl">{e(t['label'])}</span>
  <span class="big">{e(value)}{total}</span>
  {delta_badge(t['delta'], t['good'], t['unit'])}
  {sparkline(t['series'], t['label'])}
  {f'<span class="small muted">{e(t["detail"])}</span>' if t.get('detail') else ''}
</a>""")
        w = self.m["weakest"]
        weak_mods = "".join(
            f'<li><a href="{module_page(x["module"])}"><code>{e(x["module"])}</code></a>'
            f'<br><span class="small muted">branches {e(x.get("branches"))} \u00b7 functions '
            f'mirrored {e(x.get("functions"))} \u00b7 state {e(x.get("state"))}</span></li>'
            for x in w["modules"])
        weak_mods = f'<ol class="plain">{weak_mods}</ol>'
        weak_drs = "".join(
            f'<li><a href="{d["href"]}">{e(d["id"])}</a> {settled_bar(d["counts"])} '
            f'<span class="num">{d["settled_pct"]}%</span> <span class="muted">{e(d["title"])}</span></li>'
            for d in w["drs"]) or "<li>Every DR with in-scope claims is fully settled.</li>"
        unmod = "".join(
            f'<li>{self.claim_link(c, "")} {chip("unmodelled")} '
            f'<span class="quote-inline">{e(clip(self.m["claims"][c]["quote"], 150))}</span></li>'
            for c in w["unmodelled"]) or "<li>None.</li>"
        untested = "".join(
            f'<li>{self.fn_link(n, "")} <span class="muted small">'
            f'{self.m["functions"][n]["coverage"]["branches"]["total"]} branches, no differential test</span></li>'
            for n in w["untested_mirrors"]) or "<li>None.</li>"
        flags = s["flags"]
        nt = len(flags.get("no_theorem", []))
        model_note = ""
        mm = self.meta["models"]
        if mm["enabled"] or mm["cached"]:
            model_note = (f'<p class="small muted">Local models: {mm["calls"]} calls this run, '
                          f'{mm["cached"]} answers from the cache. Anything they produced is '
                          'marked <span class="tag t-suggest">suggestion</span>.</p>')
        body = f"""
<section class="hero">
  <p class="eyebrow">Verified-SE report</p>
  <h1>How much of AutoSE the Lean model proves, mirrors and tests</h1>
  <p class="lede">{s['claims']} Decision Record claims, {s['in_scope']} in scope. Each tile links to the detail; the arrow is the change since the previous run.</p>
</section>
<section class="tiles" aria-label="Headline numbers">{''.join(tiles)}</section>
<section class="cols">
  <div class="panel">
    <h2>Weakest modules</h2>
    <p class="small muted">Ranked by branches the differential tests never take, weighted up where few functions are mirrored, plus unmodelled state.</p>
    {weak_mods}
  </div>
  <div class="panel">
    <h2>Least settled Decision Records</h2>
    <ul class="plain">{weak_drs}</ul>
    <h3>In scope, no theorem yet ({nt})</h3>
    <ul class="plain">{unmod}</ul>
  </div>
  <div class="panel">
    <h2>Biggest mirrors without a differential test</h2>
    <ul class="plain">{untested}</ul>
    <h3>Where next</h3>
    <ul class="plain">
      <li><a href="links/missing.html">Missing links</a>: {len(self.m['missing']['semantic'])} suggested claim-to-function links, {self.m['missing']['unclaimed_total']} functions no claim names.</li>
      <li><a href="links/matrix.html">DR × module matrix</a>: which DRs constrain which modules.</li>
      <li><a href="links/index.html">Graph</a> of DRs, claims, theorems, mirrors, tests, issues and PRs.</li>
    </ul>
    {model_note}
  </div>
</section>"""
        self.page("index.html", "Overview", "overview", body, [])

    # -- Decision Records -----------------------------------------------------------------

    def dr_index(self) -> None:
        rows = []
        for d in self.m["drs"]:
            c = d["counts"]
            sp = "n/a" if d["settled_pct"] is None else f'{d["settled_pct"]:g}%'
            flags = f'<span class="tag t-flag">{len(d["flags"])} flag{"s" if len(d["flags"]) != 1 else ""}</span>' \
                if d["flags"] else ""
            rows.append([
                f'<a href="{slug(d["id"])}.html"><b>{e(d["id"])}</b></a>',
                e(d["title"]),
                f'<span data-sort="{sum(c.values())}">{sum(c.values())}</span>',
                settled_bar(c) + ' <span class="small muted nowrap">' + DOT.join(
                    f"{c[k]} {STATUS[k][0]}" for k in STATUS if c.get(k)) + "</span>",
                f'<span data-sort="{d["settled_pct"] if d["settled_pct"] is not None else -1}">{sp}</span>',
                flags])
        legend = "".join(f'<span class="legend-item"><span class="seg seg-{k}"></span>{chip(k)}</span>'
                         for k in STATUS)
        refuted = [c for c in self.m["claim_order"] if self.m["claims"][c]["status"] == "refuted"]
        unmod = [c for c in self.m["claim_order"] if self.m["claims"][c]["status"] == "unmodelled"]
        body = f"""
<h1>Decision Records</h1>
<p class="lede">Every DR, its claims, and how many of the in-scope ones a Lean theorem settles (proves or refutes).</p>
<div class="toolbar"><label class="filter">Filter <input type="search" data-filter="dr-table" placeholder="DR, title"></label><span class="legend">{legend}</span></div>
<div id="dr-table">{table([("DR", ""), ("Title", "text"), ("Claims", "num"), ("Status of claims", "bar"), ("Settled", "num"), ("Flags", "")], rows)}</div>
<section class="cols two">
  <div class="panel" id="refuted"><h2>Refuted claims ({len(refuted)})</h2>
    <ul class="plain">{''.join(f'<li>{self.claim_link(c, "../")} {e(clip(self.m["claims"][c]["quote"], 170))}</li>' for c in refuted) or '<li>None: no claim is refuted at this commit.</li>'}</ul></div>
  <div class="panel" id="unmodelled"><h2>Unmodelled claims ({len(unmod)})</h2>
    <ul class="plain">{''.join(f'<li>{self.claim_link(c, "../")} {e(clip(self.m["claims"][c]["quote"], 170))}</li>' for c in unmod) or '<li>None.</li>'}</ul></div>
</section>"""
        self.page("dr/index.html", "Decision Records", "drs", body,
                  [("Overview", "index.html"), ("Decision Records", "")])

    def dr_detail(self, d: dict[str, Any]) -> None:
        root = "../"
        cards = []
        for cid in d["claims"]:
            c = self.m["claims"][cid]
            ths = []
            for t in c["theorems"]:
                stmt = ""
                if t.get("statement"):
                    lines = lean_lines(t["statement"].splitlines())
                    stmt = '<pre class="lean-stmt"><code>' + "\n".join(lines) + "</code></pre>"
                where = (f'<a href="{e(t["url"])}"><code>{e(t["file"])}:{t["line"]}</code></a>'
                         if t.get("url") else '<span class="muted">location not found</span>')
                ax = [a for a in t.get("axioms", []) if a not in ("propext", "Quot.sound", "Classical.choice")]
                axn = f' <span class="tag t-flag">axioms: {e(", ".join(ax))}</span>' if ax else ""
                role = "refuted by" if t["role"] == "refutes" else "proved by"
                ths.append(f'<div class="thm"><div class="thm-head"><span class="lbl">{role}</span> '
                           f'<code class="decl">{e(t["decl"])}</code> {where}{axn}</div>{stmt}</div>')
            py = "".join(f"<li>{self.py_ref(p, root)}</li>" for p in c["python"])
            tests = "".join(f"<li>{self.test_link(t)}</li>" for t in c["tests"])
            gh = " ".join(self.issue_link(n) for n in c["issues"] + c["prs"])
            rel = c["suggestions"].get("related", [])
            related = ""
            if rel:
                related = ('<div class="suggest"><span class="tag t-suggest">suggestion</span> '
                           'Reads like: ' + ", ".join(
                               f'{self.claim_link(r["claim"], root)} <span class="muted small">'
                               f'({r["score"]:.2f})</span>' for r in rel) + "</div>")
            reason = f'<p class="reason"><span class="lbl">Reason</span> {e(c["reason"])}</p>' \
                if c["reason"] else ""
            group = f' <a class="tag" href="../scope.html#{slug(c["scope_group"])}">{e(c["scope_group"])}</a>' \
                if c.get("scope_group") else ""
            dl = []
            if ths:
                dl.append(f'<div class="cell wide"><span class="lbl">Lean</span>{"".join(ths)}</div>')
            dl.append(f'<div class="cell"><span class="lbl">Python</span><ul class="plain">{py or NONE_NAMED}</ul></div>')
            dl.append(f'<div class="cell"><span class="lbl">Tests</span><ul class="plain">{tests or NONE_LINKED}</ul></div>')
            dl.append(f'<div class="cell"><span class="lbl">Issues and PRs</span><p>{gh or NONE}</p></div>')
            cards.append(f"""<article class="claim card" id="{slug(cid)}" data-status="{e(c['status'])}">
  <header><a class="anchor" href="#{slug(cid)}"><code>{e(cid)}</code></a> {chip(c['status'])} {tag(c['kind'], 'kind')}{group}</header>
  <blockquote>{e(c['quote'])}</blockquote>
  {reason}
  <div class="cells">{''.join(dl)}</div>
  {related}
</article>""")
        flags = ""
        if d["flags"]:
            flags = ('<div class="callout warn" role="note"><h2>Flags</h2><ul>' + "".join(
                f'<li>{self.claim_link(f["claim"], root)}: {e(f["flag"])}</li>' for f in d["flags"])
                + "</ul></div>")
        issues = " ".join(self.issue_link(n) for n in d["issues"])
        filt = "".join(
            f'<button type="button" class="pill" data-status-filter="{k}" aria-pressed="false">{chip(k)} {d["counts"][k]}</button>'
            for k in STATUS if d["counts"].get(k))
        sp = "n/a" if d["settled_pct"] is None else f'{d["settled_pct"]:g}%'
        links = [f'<a href="{e(d["url"])}">Decision Record on GitHub</a>'] if d.get("url") else []
        links.append(f'<a href="{e(d["claims_url"])}">claim file</a>')
        body = f"""
<header class="page-head">
  <p class="eyebrow">{e(d['id'])} · {e(d['status'])}{(' · ' + e(d['date'])) if d['date'] else ''}</p>
  <h1>{e(d['title'])}</h1>
  <p class="meta-line">{settled_bar(d['counts'])} <b>{sp}</b> of in-scope claims settled · {' · '.join(links)}{(' · ' + str(d['amendments']) + ' amendments') if d['amendments'] else ''}</p>
  {f'<p class="meta-line"><span class="lbl">Issues and PRs it mentions</span> {issues}</p>' if issues else ''}
</header>
{flags}
<div class="toolbar" role="group" aria-label="Show claims by status"><span class="lbl">Show</span> <button type="button" class="pill" data-status-filter="" aria-pressed="true">all {len(d['claims'])}</button>{filt}</div>
<div class="claims">{''.join(cards)}</div>"""
        self.page(dr_page(d["id"]), f"{d['id']} {d['title']}", "drs", body,
                  [("Overview", "index.html"), ("Decision Records", "dr/index.html"),
                   (d["id"], "")])

    # -- Correspondence -------------------------------------------------------------------

    def corr_index(self) -> None:
        t = self.m["summary"]["totals2"]
        tiles = []
        for m in sorted(self.m["modules"], key=lambda m: m["module"]):
            b = m["totals"].get("branches") or {"hit": 0, "total": 0}
            p = b["hit"] / b["total"] if b["total"] else None
            heat = "none" if p is None else str(min(int(p * 5), 4))
            fm = f'{m["totals"].get("functions_mirrored", 0)}/{m["totals"].get("functions", 0)}'
            tiles.append(
                f'<a class="heat h{heat}" href="../{m["href"]}" title="{e(m["module"])}: branches {b["hit"]}/{b["total"]}">'
                f'<span class="mod">{e(m["module"])}</span>'
                f'<span class="pct">{pct(b["hit"], b["total"])}</span>'
                f'<span class="small">fns {fm} · arcs {b["hit"]}/{b["total"]}</span></a>')
        b, bm, ln = t.get("branches", {}), t.get("branches_in_mirrored", {}), t.get("lines", {})
        r, x = t.get("raises", {}), t.get("excepts", {})
        summary = table([("Measure", ""), ("Value", "num")], [
            ["Functions mirrored", ratio_bar(t.get("functions_mirrored", 0), t.get("functions", 0))],
            ["Mirrors with a differential test", ratio_bar(t.get("mirrors_diff_tested", 0), t.get("functions_mirrored", 0))],
            ["Branches, mirrored modules", ratio_bar(b.get("hit", 0), b.get("total", 0))],
            ["Branches, mirrored functions", ratio_bar(bm.get("hit", 0), bm.get("total", 0))],
            ["Lines", ratio_bar(ln.get("hit", 0), ln.get("total", 0))],
            ["<code>raise</code> taken", ratio_bar(r.get("taken", 0), r.get("total", 0))],
            ["<code>except</code> arms taken", ratio_bar(x.get("taken", 0), x.get("total", 0))],
            ["State fields modelled", ratio_bar(t.get("state_fields_modelled", 0), t.get("state_fields", 0))],
            ["Lean fields with no Python counterpart", e(t.get("lean_only_fields"))],
        ], sortable=False)
        um = self.m["unmirrored_modules"]
        unm = table([("Module", ""), ("Lines", "num"), ("Functions", "num"), ("Classes", "num")],
                    [[f'<code>{e(u["module"])}</code>', e(u.get("loc")), e(u.get("functions")),
                      e(u.get("classes"))] for u in um])
        dead = self.m["dead_code"]
        dead_rows = []
        for dc in dead[:300]:
            name = f'{dc.get("module")}.{dc.get("function")}' if dc.get("function") else dc.get("module", "")
            dead_rows.append([self.fn_link(name, "../"), e(dc.get("line")),
                              e(dc.get("why") or dc.get("arc") or "")])
        src = "the strict gate's static pass" if self.meta["dead_code_source"] == "strict" \
            else "<code># pragma: no cover</code> lines inside functions (the strict gate's own list replaces this once it lands)"
        legend = ('<span class="legend">' + "".join(
            f'<span class="legend-item"><span class="heat-key h{i}"></span>{lab}</span>'
            for i, lab in (("none", "no branches"), ("0", "&lt;20%"), ("1", "20–39%"),
                           ("2", "40–59%"), ("3", "60–79%"), ("4", "≥80%")))
            + "</span>")
        body = f"""
<h1>Python ↔ Lean correspondence</h1>
<p class="lede">Every module with at least one <code>@[py_mirror]</code>: how much of it the Lean model mirrors, and how much the differential tests (<code>tests/model/test_differential*.py</code>) exercise. Coverage from {e(self.meta['coverage_source'] or 'correspondence.json')}.</p>
<section class="cols two"><div class="panel">{summary}</div>
<div class="panel"><h2>Weakest spots</h2>{self._weak_list()}</div></section>
{self._strict_summary()}
<h2 id="grid">Modules by branch coverage</h2>
<div class="toolbar"><label class="filter">Filter <input type="search" data-filter="heat-grid" placeholder="module"></label>{legend}</div>
<div class="heatmap" id="heat-grid">{''.join(tiles)}</div>
<h2 id="state">State</h2>
<p>{t.get('state_fields_modelled', 0)} of {t.get('state_fields', 0)} attributes of {t.get('classes_mirrored', 0)} mirrored classes map to a Lean field; the module pages list each class.</p>
<h2 id="dead">Dead-code candidates ({len(dead)})</h2>
<p class="small muted">From {src}. Candidates only: nothing here has been checked by hand.</p>
{table([("Function", ""), ("Line", "num"), ("Why", "text")], dead_rows) if dead_rows else '<p>None.</p>'}
<h2 id="unmirrored">Modules with no mirror ({len(um)})</h2>
{unm}"""
        self.page("corr/index.html", "Correspondence", "corr", body,
                  [("Overview", "index.html"), ("Correspondence", "")])

    def _strict_summary(self) -> str:
        st = self.m.get("strict") or {}
        fns = st.get("functions")
        if not fns:
            return ""
        order = [("complete", "complete", "every line, branch and exception arm taken"),
                 ("paths", "paths missing", "mirrored and tested, some paths not taken"),
                 ("untested", "untested", "mirrored, no differential test"),
                 ("unmirrored", "unmirrored", "no Lean mirror"),
                 ("out-of-scope", "out of scope", "listed in spec/scope/functions.toml")]
        total = sum(fns.values()) or 1
        segs = "".join(f'<span class="seg sg-{k}" style="flex:{fns.get(k, 0)}" title="{fns.get(k, 0)} {lab}"></span>'
                       for k, lab, _ in order if fns.get(k))
        rows = "".join(f'<li><span class="seg-key sg-{k}"></span><b>{fns.get(k, 0)}</b> {lab} '
                       f'<span class="muted small">({100 * fns.get(k, 0) / total:.0f}%, {why})</span></li>'
                       for k, lab, why in order)
        gaps = st.get("totals", {})
        gap_txt = " \u00b7 ".join(f'{e(d)} {v.get("total", 0)}' for d, v in sorted(gaps.items()))
        ok = st.get("ok")
        verdict = chip("proved", "strict gate passes") if ok else chip("refuted", "strict gate fails")
        return (f'<section class="panel strict" id="strict"><h2>The strict gate {verdict}</h2>'
                f'<p class="small muted">Every function in <code>src/</code> under '
                f'<code>trace.py --correspondence --strict</code>: out of scope, or mirrored with '
                f'a differential test that takes every path.</p>'
                f'<span class="strictbar" role="img" aria-label="{e(", ".join(f"{fns.get(k, 0)} {lab}" for k, lab, _ in order))}">{segs}</span>'
                f'<ul class="plain cols-list">{rows}</ul><p class="small">Gaps: {gap_txt}</p></section>')

    def _weak_list(self) -> str:
        items = []
        for x in self.m["weakest"]["modules"]:
            items.append(f'<li><a href="../{module_page(x["module"])}"><code>{e(x["module"])}</code></a> '
                         f'<span class="small muted">branches {e(x.get("branches"))}, functions '
                         f'{e(x.get("functions"))}, state {e(x.get("state"))}</span></li>')
        return f'<ol class="plain">{"".join(items)}</ol>'

    def module(self, m: dict[str, Any]) -> None:
        root = "../"
        rows = []
        for name in m["functions"]:
            f = self.m["functions"][name]
            cov = f["coverage"]
            b = cov.get("branches") or {}
            ln = cov.get("lines") or {}
            rs = cov.get("raises") or []
            ex = cov.get("excepts") or []
            mir = ", ".join(f'<a href="{e(x["url"])}"><code>{e(x["decl"].rsplit(".", 1)[-1])}</code></a>'
                            for x in f["mirrored_by"])
            status = flag_chip(bool(f["mirrored_by"]), "mirrored", "no mirror", quiet=True) \
                if not f["out_of_scope"] else chip("out-of-scope")
            tested = flag_chip(bool(f["differential_tests"]), str(len(f["differential_tests"])), "none") \
                if f["mirrored_by"] else '<span class="muted">–</span>'
            claims = " ".join(self.claim_link(c, root) for c in f["claims"])
            if f["claims_via_class"] and not f["claims"]:
                claims = f'<span class="muted small">via class: {len(f["claims_via_class"])}</span>'
            rows.append([
                f'<a href="{root}{f["href"]}"><code>{e(f["qualname"])}</code></a>',
                f'<span data-sort="{f["line"]}">{f["line"]}</span>',
                status + (f" {mir}" if mir else ""), tested,
                f'<span data-sort="{b.get("total", 0) - b.get("hit", 0)}">' + ratio_bar(b.get("hit", 0), b.get("total", 0), "branches") + "</span>",
                ratio_bar(ln.get("hit", 0), ln.get("total", 0), "lines"),
                _taken(rs), _taken(ex), claims or '<span class="muted">–</span>'])
        ftable = table([("Function", ""), ("Line", "num"), ("Mirror", ""), ("Diff. tests", ""),
                        ("Branches", "num"), ("Lines", "num"), ("raise", "num"), ("except", "num"),
                        ("Claims", "")], rows, cls="fns")
        crow = []
        for c in m["class_state"]:
            structs = ", ".join(f'<a href="{e(s["url"])}"><code>{e(s["lean"])}</code></a> <span class="muted small">{e(s.get("how", ""))}</span>'
                                for s in c["structures"]) or '<span class="muted">none</span>'
            modelled = ", ".join(f'<code>{e(x["python"])}</code>→<code>{e(x["lean"].rsplit(".", 1)[-1])}</code>'
                                 for x in c["modelled"]) or "–"
            abstracted = ", ".join(
                f'<code>{e(x["python"])}</code>' + (' <span class="tag" title="declared abstracted">declared</span>' if x.get("declared") else "")
                + (f' <span class="muted small">{e(x["reason"])}</span>' if x.get("reason") else "")
                for x in c["abstracted"]) or "–"
            lean_only = ", ".join(f"<code>{e(x)}</code>" for x in c["lean_only"]) or "–"
            crow.append([f'<code id="{slug(c["python"])}">{e(c["python"].rsplit(".", 1)[-1])}</code>',
                         flag_chip(bool(c["mirrored"]), "mirrored", "no", quiet=True), structs,
                         f'<span data-sort="{len(c["modelled"])}">{len(c["modelled"])}/{len(c["fields"])}</span>',
                         modelled, abstracted, lean_only])
        ctable = table([("Class", ""), ("Mirrored", ""), ("Lean structures", ""), ("Fields", "num"),
                        ("Modelled", "text"), ("Abstracted", "text"), ("Lean only", "text")], crow,
                       cls="state") if crow else "<p>No classes.</p>"
        orphan = []
        orphan.append(_details(f"Functions no claim names ({len(m['unclaimed'])})",
                               ", ".join(self.fn_link(n, root, True) for n in m["unclaimed"])))
        orphan.append(_details(f"Functions with no mirror ({len(m['unmirrored'])})",
                               ", ".join(self.fn_link(n, root, True) for n in m["unmirrored"])))
        orphan.append(_details(f"Mirrors with no differential test ({len(m['mirrored_untested'])})",
                               ", ".join(self.fn_link(n, root, True) for n in m["mirrored_untested"])))
        orphan.append(_details(f"Lean fields with no Python attribute ({len(m['lean_only'])})",
                               ", ".join(f"<code>{e(x)}</code>" for x in m["lean_only"])))
        gaps = ""
        if m.get("gaps"):
            items = []
            for where, gs in m["gaps"].items():
                for g in gs if isinstance(gs, list) else [gs]:
                    detail = g.get("detail", "") if isinstance(g, dict) else str(g)
                    kind = g.get("kind", "") if isinstance(g, dict) else ""
                    items.append(f"<li><code>{e(where)}</code> {tag(kind)} {e(detail)}</li>")
            gaps = f'<h2 id="gaps">Strict-gate gaps</h2><ul class="plain">{"".join(items)}</ul>'
        t = m["totals"]
        b = t.get("branches") or {}
        drs = " ".join(f'<a href="{root}{dr_page(d)}">{e(d)}</a>' for d in m["drs"])
        oos = f'<div class="callout" role="note">{chip("out-of-scope")} {e((m["out_of_scope"] or {}).get("reason"))}</div>' \
            if m.get("out_of_scope") else ""
        body = f"""
<header class="page-head">
  <p class="eyebrow">module · <a href="{e(self.meta['repo'])}/blob/{e(self.meta['commit'])}/{e(m['file'])}"><code>{e(m['file'])}</code></a> · {m.get('loc')} lines</p>
  <h1><code>{e(m['module'])}</code></h1>
  <p class="meta-line"><span class="lbl">mirrored</span> {ratio_bar(t.get('functions_mirrored', 0), t.get('functions', 0))}
  <span class="lbl">tested</span> {ratio_bar(t.get('mirrors_diff_tested', 0), t.get('functions_mirrored', 0))}
  <span class="lbl">branches</span> {ratio_bar(b.get('hit', 0), b.get('total', 0))}
  <span class="lbl">state</span> {ratio_bar(t.get('state_fields_modelled', 0), t.get('state_fields', 0))}</p>
  {f'<p class="meta-line"><span class="lbl">DRs that constrain it</span> {drs}</p>' if drs else ''}
</header>
{oos}
<h2>Functions</h2>
<div class="toolbar"><label class="filter">Filter <input type="search" data-filter="fn-table" placeholder="function"></label></div>
<div id="fn-table">{ftable}</div>
<h2 id="state">State: classes against Lean structures</h2>
{ctable}
<h2 id="orphans">Orphans</h2>
{''.join(orphan)}
{gaps}"""
        self.page(module_page(m["module"]), m["module"], "corr", body,
                  [("Overview", "index.html"), ("Correspondence", "corr/index.html"),
                   (m["module"], "")])

    def function(self, name: str) -> None:
        root = "../"
        f = self.m["functions"][name]
        src = self.m["sources"].get(f["file"])
        if f["file"] not in self._py_cache and src is not None:
            self._py_cache[f["file"]] = python_lines(src)
        hl = self._py_cache.get(f["file"], [])
        rows = []
        mark_text = {"hit": "✓", "partial": "◐", "missed": "✗", "excluded": "∅",
                     "oos": "⊘", "inner": "", "": ""}
        mark_title = {"hit": "run, every branch taken", "partial": "run, a branch never taken",
                      "missed": "never run", "excluded": "excluded (pragma: no cover)",
                      "oos": "out of scope", "inner": "nested function, reported on its own"}
        for mk in f.get("marks", []):
            n = mk["n"]
            code = hl[n - 1] if 0 < n <= len(hl) else ""
            note = ""
            if mk["missed"]:
                note = '<span class="arcs">never → ' + ", ".join(e(x) for x in mk["missed"]) + "</span>"
            if mk.get("pragma"):
                note += ('<span class="arcs" title="the strict gate ignores the pragma and lists '
                         'the line as a dead-code candidate">pragma: no cover</span>')
            cls = f"m-{mk['mark']}" if mk["mark"] else ""
            title = f' title="{mark_title[mk["mark"]]}"' if mk["mark"] else ""
            rows.append(f'<tr class="{cls}" id="L{n}"><td class="ln"><a href="#L{n}">{n}</a></td>'
                        f'<td class="mk"{title}><span aria-hidden="true">{mark_text.get(mk["mark"], "")}</span>'
                        f'<span class="sr-only">{mark_title.get(mk["mark"], "")}</span></td>'
                        f'<td class="code">{code or " "}{note}</td></tr>')
        py_src = f'<table class="src py"><tbody>{"".join(rows)}</tbody></table>' if rows \
            else '<p class="muted">Source not found.</p>'
        leans = []
        for mb in f["mirrored_by"]:
            block = self.m["lean_blocks"].get(mb["decl"])
            if not block or not block["lines"]:
                continue
            leans.append(f'<div class="lean-block"><div class="pane-head"><code>{e(mb["decl"])}</code> '
                         f'<a href="{e(block["url"])}"><code>{e(block["file"])}:{block["line"]}</code></a></div>'
                         f'{self.lean_pre(block, block["line"])}</div>')
        lean_html = "".join(leans) or (
            '<p class="muted">No Lean mirror.</p>' if not f["out_of_scope"]
            else f'<p>{chip("out-of-scope")} {e(f["out_of_scope"].get("reason"))}</p>')
        cov = f["coverage"]
        b, ln = cov.get("branches") or {}, cov.get("lines") or {}
        counts = f.get("mark_counts", {})
        claims = " ".join(self.claim_link(c, root) for c in f["claims"]) or '<span class="muted">none</span>'
        via = ""
        if f["claims_via_class"]:
            via = f' <span class="muted small">and {len(f["claims_via_class"])} naming its class:</span> ' + " ".join(
                self.claim_link(c, root) for c in f["claims_via_class"][:12])
        diff = " ".join(self.test_link(t) for t in f["differential_tests"]) or '<span class="muted">none</span>'
        ex = [t for t in f["exercised_by"] if t not in f["differential_tests"]]
        exercised = " ".join(self.test_link(t) for t in ex[:20]) or '<span class="muted">none beyond the above</span>'
        raises = ", ".join(f'<a href="#L{r["line"]}">L{r["line"]}</a> {"✓" if r["taken"] else "✗"}' for r in cov.get("raises") or [])
        excepts = ", ".join(f'<a href="#L{r["line"]}">L{r["line"]}</a> <code>{e(r.get("type"))}</code> {"✓" if r["taken"] else "✗"}' for r in cov.get("excepts") or [])
        legend = "".join(f'<span class="legend-item m-{k}"><span class="mk-key" aria-hidden="true">{mark_text[k]}</span>{e(v)}</span>'
                         for k, v in mark_title.items() if k in ("hit", "partial", "missed", "oos"))
        doc = f'<p class="doc">{e(f["doc"].split(chr(10) + chr(10))[0])}</p>' if f.get("doc") else ""
        state = ""
        if f.get("state_reads"):
            state = ('<p class="meta-line"><span class="lbl">reads state</span> '
                     + ", ".join(f'<code class="{"ok" if s in f["state_modelled"] else "abs"}">{e(s)}</code>'
                                 for s in f["state_reads"])
                     + f' <span class="muted small">({len(f["state_modelled"])} modelled)</span></p>')
        body = f"""
<header class="page-head">
  <p class="eyebrow"><a href="../{module_page(f['module'])}"><code>{e(f['module'])}</code></a> · <a href="{e(self.meta['repo'])}/blob/{e(self.meta['commit'])}/{e(f['file'])}#L{f['line']}"><code>{e(f['file'])}:{f['line']}</code></a></p>
  <h1><code>{e(f['qualname'])}</code></h1>
  {doc}
  <p class="meta-line">{flag_chip(bool(f['mirrored_by']), 'mirrored', 'no mirror') if not f['out_of_scope'] else chip('out-of-scope')}
   {flag_chip(bool(f['differential_tests']), 'differential test', 'no differential test')}
   {self.extraction_chip(name)}
   <span class="lbl">branches</span> {ratio_bar(b.get('hit', 0), b.get('total', 0))}
   <span class="lbl">lines</span> {ratio_bar(ln.get('hit', 0), ln.get('total', 0))}</p>
  <dl class="facts">
    <dt>Claims naming it</dt><dd>{claims}{via}</dd>
    <dt>Differential tests</dt><dd>{diff}</dd>
    <dt>Also run by</dt><dd>{exercised}</dd>
    {f'<dt><code>raise</code></dt><dd>{raises}</dd>' if raises else ''}
    {f'<dt><code>except</code></dt><dd>{excepts}</dd>' if excepts else ''}
  </dl>
  {state}
</header>
<div class="legend marks" aria-label="Line marks">{legend} <span class="small muted">{', '.join(f'{v} {k}' for k, v in sorted(counts.items()) if k != 'inner')}{MARKS_NOTE if counts else NO_MARKS}</span></div>
<div class="side">
  <section class="pane" aria-label="Python source"><div class="pane-head"><span class="lbl">Python</span></div>{py_src}</section>
  <section class="pane" aria-label="Lean mirror"><div class="pane-head"><span class="lbl">Lean mirror</span></div>{lean_html}</section>
</div>"""
        self.page(function_page(name), f["qualname"], "corr", body,
                  [("Overview", "index.html"), ("Correspondence", "corr/index.html"),
                   (f["module"], module_page(f["module"])), (f["qualname"], "")], wide=True)

    # -- Correlation ----------------------------------------------------------------------

    def links_nav(self, here: str) -> str:
        items = [("index.html", "Graph"), ("matrix.html", "DR × module matrix"),
                 ("missing.html", "Missing links")]
        return '<nav class="subnav" aria-label="Correlation">' + "".join(
            f'<a href="{h}"{CUR if h == here else ""}>{t}</a>' for h, t in items) + "</nav>"

    def graph(self) -> None:
        g = self.m["graph"]
        counts = Counter(n[1] for n in g["nodes"])
        types = [("dr", "Decision Record"), ("claim", "Claim"), ("theorem", "Theorem"),
                 ("function", "Python function"), ("mirror", "Lean mirror"),
                 ("test", "Differential test"), ("issue", "Issue"), ("pr", "Pull request")]
        boxes = "".join(
            f'<label class="type-toggle t-{k}"><input type="checkbox" value="{k}" checked> '
            f'<span class="dot" aria-hidden="true"></span>{e(lab)} <span class="muted small">{counts.get(k, 0)}</span></label>'
            for k, lab in types)
        body = f"""
<h1>Correlation</h1>
{self.links_nav('index.html')}
<p class="lede">How DRs, claims, Lean theorems, Python functions, their Lean mirrors, differential tests, issues and PRs link. Pick a starting point; the graph shows everything within the chosen number of steps.</p>
<div class="graph-ui">
  <form class="graph-controls" id="graph-form">
    <label>Start from <input id="g-focus" list="g-names" placeholder="DR-024, a claim, a function…" autocomplete="off"></label>
    <datalist id="g-names"></datalist>
    <label>Steps <select id="g-depth"><option>1</option><option selected>2</option><option>3</option></select></label>
    <label>Layout <select id="g-layout"><option value="lanes" selected>Lanes</option><option value="web">Web</option></select></label>
    <button type="submit">Show</button>
    <button type="button" id="g-all-drs">Issues and PRs</button>
    <fieldset class="types"><legend class="lbl">Show</legend>{boxes}</fieldset>
  </form>
  <div class="graph-wrap">
    <div id="cy" role="img" aria-label="Graph of the links around the chosen node; the list beside it has the same links as text"></div>
    <aside id="g-side" aria-live="polite"><p class="muted">Select a node to see its links.</p></aside>
  </div>
  <noscript><p>The graph needs JavaScript. The DR pages and the missing-links page carry the same links as text.</p></noscript>
</div>"""
        self.page("links/index.html", "Correlation graph", "links", body,
                  [("Overview", "index.html"), ("Correlation", "")],
                  scripts=["assets/vendor/cytoscape-3.35.1.min.js", "data/graph.js",
                           "assets/graph.js"], wide=True)

    def matrix(self) -> None:
        mx = self.m["matrix"]
        cols = mx["cols"]
        head = "".join(f'<th scope="col" class="rot"><div><a href="../{module_page(c)}" title="{e(c)}">{e(c.replace("logic.", "").replace("common.", ""))}</a></div></th>'
                       for c in cols)
        drs = {d["id"]: d for d in self.m["drs"]}
        body_rows = []
        for r in mx["rows"]:
            cells = []
            row = mx["cells"].get(r, {})
            for c in cols:
                cell = row.get(c)
                if not cell:
                    cells.append('<td class="mx-empty"></td>')
                    continue
                n = len(cell["claims"])
                unsettled = n - cell["settled"]
                cov = cell["b_hit"] / cell["b_total"] if cell["b_total"] else None
                level = "none" if cov is None else str(min(int(cov * 5), 4))
                mark = "!" if unsettled else ""
                title = (f'{r} × {c}: {n} claim{"s" if n != 1 else ""}, {cell["settled"]} settled; '
                         f'branches {cell["b_hit"]}/{cell["b_total"]} in {cell["functions"]} functions')
                cells.append(f'<td class="mx h{level}{" open" if unsettled else ""}" title="{e(title)}">'
                             f'<a href="../{dr_page(r)}">{n}{mark}<span class="sr-only"> {e(title)}</span></a></td>')
            body_rows.append(f'<tr><th scope="row"><a href="../{dr_page(r)}" title="{e(drs[r]["title"])}">{e(r)}</a></th>{"".join(cells)}</tr>')
        legend = ('<span class="legend">' + "".join(
            f'<span class="legend-item"><span class="heat-key h{i}"></span>{lab}</span>'
            for i, lab in (("none", "no branches"), ("0", "&lt;20%"), ("1", "20–39%"),
                           ("2", "40–59%"), ("3", "60–79%"), ("4", "≥80%")))
            + '<span class="legend-item"><b>3!</b> = 3 claims, one or more not settled</span></span>')
        body = f"""
<h1>DR × module</h1>
{self.links_nav('matrix.html')}
<p class="lede">A cell is a DR whose claims name functions or classes of a module. The number is how many claims; the shade is the branch coverage the differential tests give the functions those claims name; <b>!</b> marks a cell with a claim not yet settled.</p>
<div class="toolbar">{legend}</div>
<div class="matrix-wrap" tabindex="0" role="region" aria-label="DR by module matrix, scrolls both ways"><table class="matrix"><thead><tr><th scope="col" class="corner">DR \\ module</th>{head}</tr></thead><tbody>{''.join(body_rows)}</tbody></table></div>"""
        self.page("links/matrix.html", "DR × module matrix", "links", body,
                  [("Overview", "index.html"), ("Correlation", "links/index.html"),
                   ("Matrix", "")], wide=True)

    def missing(self) -> None:
        root = "../"
        ms = self.m["missing"]
        sem_rows = []
        for s in ms["semantic"]:
            c = self.m["claims"][s["claim"]]
            d3 = s.get("d3_yes")
            d3c = f'<span data-sort="{d3}">{d3:.2f}</span>' if d3 is not None else '<span class="muted" data-sort="-1">–</span>'
            emb = s.get("embedding")
            how = f'lexical {s["lexical"]:.2f}' + (f", embedding {emb:.2f}" if emb is not None else "")
            sem_rows.append([
                self.claim_link(s["claim"], root) + " " + chip(c["status"]),
                f'<span class="quote-inline">{e(clip(c["quote"], 230))}</span>',
                self.fn_link(s["function"], root),
                f'<span data-sort="{s["score"]}" title="{e(how)}">{s["score"]:.2f}</span>', d3c])
        sem = table([("Claim", ""), ("Quote", "text"), ("Close to (no claim names it)", ""),
                     ("Score", "num"), ("d3: a real link?", "num")], sem_rows) if sem_rows \
            else "<p>No suggestions.</p>"
        groups = []
        for mod in sorted(ms["unclaimed"]):
            names = ms["unclaimed"][mod]
            groups.append(_details(f'<code>{e(mod)}</code> ({len(names)})',
                                   ", ".join(self.fn_link(n, root, True) for n in names)))
        ex_rows = [[self.fn_link(x["function"], root),
                    " ".join(self.test_link(t) for t in x["tests"][:8])
                    + (f' <span class="muted small">+{len(x["tests"]) - 8}</span>' if len(x["tests"]) > 8 else "")]
                   for x in ms["exercised_unmirrored"]]
        method = ms["method"]
        body = f"""
<h1>Missing links</h1>
{self.links_nav('missing.html')}
<section>
<h2 id="semantic">Claims that read like a function no claim names <span class="tag t-suggest">suggestion</span></h2>
<p class="small muted">For each claim, the function most like its quote ({e(method)} over the function's name and docstring), among the functions no claim names; sorted by similarity (hover a score for its parts). {'The d3 column is a local model rating the pair (probability of a real link); ' if any(s.get('d3_yes') is not None for s in ms['semantic']) else ''}none of this is checked: treat each row as a lead.</p>
{sem}
</section>
<section>
<h2 id="unclaimed">Functions no claim names ({ms['unclaimed_total']})</h2>
<p class="small muted">In the mirrored modules, not out of scope; a claim naming the function's class counts as naming it.</p>
{''.join(groups)}
</section>
<section>
<h2 id="exercised">Run by a differential test, but not mirrored ({len(ex_rows)})</h2>
<p class="small muted">coverage.py saw these functions run under <code>tests/model/test_differential*.py</code>, yet no <code>@[py_mirror]</code> names them: the test checks them only through something else.</p>
{table([("Function", ""), ("Tests", "")], ex_rows) if ex_rows else '<p>None.</p>'}
</section>"""
        self.page("links/missing.html", "Missing links", "links", body,
                  [("Overview", "index.html"), ("Correlation", "links/index.html"),
                   ("Missing links", "")])

    # -- Scope, about ---------------------------------------------------------------------

    def scope(self) -> None:
        sc = self.m["scope"]
        root = ""

        def claim_rows(ids: list[str]) -> str:
            return "".join(
                f'<li>{self.claim_link(c, root)} <span class="quote-inline">{e(clip(self.m["claims"][c]["quote"], 170))}</span>'
                f'<br><span class="small muted">{e(self.m["claims"][c]["reason"])}</span></li>'
                for c in ids)

        parts = []
        for g in sc["groups"]:
            theory = g.get("theory")
            meta = " · ".join(x for x in (g.get("outcome"), g.get("effort")) if x and x != "-")
            parts.append(f'<section class="panel" id="{slug(g["name"])}"><h3>{e(g["name"])} ({len(g["claims"])})</h3>'
                         + (f'<p class="small">{e(meta)}</p>' if meta else "")
                         + (f'<p class="small muted">{e(theory)}</p>' if theory and theory != "-" else "")
                         + f'<ul class="plain">{claim_rows(g["claims"])}</ul></section>')
        if sc["ungrouped"]:
            by_dr: dict[str, list[str]] = {}
            for c in sc["ungrouped"]:
                by_dr.setdefault(self.m["claims"][c]["dr"], []).append(c)
            title = "Not in a SCOPE.md group" if sc["has_scope_md"] else "By Decision Record"
            parts.append(f'<h3>{title} ({len(sc["ungrouped"])})</h3>' + "".join(
                _details(f"{e(dr)} ({len(ids)})", f'<ul class="plain">{claim_rows(ids)}</ul>')
                for dr, ids in sorted(by_dr.items())))
        note = "" if sc["has_scope_md"] else \
            '<p class="small muted"><code>spec/SCOPE.md</code> is not in this checkout, so the claims are listed by DR with the reason each claim file gives.</p>'
        fn_rows = [[f'<code>{e(x["name"])}</code>', tag(x.get("whole", "")), tag(x.get("kind", "")),
                    e(x.get("reason"))] for x in sc["functions"]]
        fns = table([("Name", ""), ("Whole", ""), ("Kind", ""), ("Reason", "text")], fn_rows) \
            if fn_rows else ('<p class="small muted"><code>spec/scope/functions.toml</code> is not in this '
                             'checkout yet: no function is out of scope by declaration.</p>')
        n_oos = sum(len(g["claims"]) for g in sc["groups"]) + len(sc["ungrouped"])
        body = f"""
<h1>Scope</h1>
<p class="lede">What the model leaves out, and why: {n_oos} out-of-scope claims and the functions declared out of scope.</p>
<h2>Out-of-scope claims</h2>
{note}
<div class="scope-groups">{''.join(parts)}</div>
<h2 id="functions">Out-of-scope functions ({len(fn_rows)})</h2>
{fns}"""
        self.page("scope.html", "Scope", "scope", body, [("Overview", "index.html"), ("Scope", "")])

    def about(self) -> None:
        meta = self.meta
        inputs = "".join(f"<li><code>{e(k)}</code> {flag_chip(v, 'read', 'absent')}</li>"
                         for k, v in sorted(meta["inputs"].items()))
        mm = meta["models"]
        gh = meta["github_source"] or "none"
        body = f"""
<h1>About this report</h1>
<p>Generated by <code>python3 scripts/report.py</code> from the files below, at commit <code>{e(meta['commit'])}</code>. Links to source point at that commit on GitHub. <code>correspondence.json</code> was made at <code>{e(meta['correspondence_commit'][:12])}</code>.</p>
<h2>Inputs</h2><ul class="plain">{inputs}</ul>
<p>Coverage data: {e(meta['coverage_source'] or 'none (function pages show no line marks)')}.</p>
<p>Issues and PRs: {e(gh)}.</p>
<h2>Local models</h2>
<p>{'On' if mm['enabled'] else 'Off'} for this run: {mm['calls']} calls, {mm['cached']} cached answers used{(', failed: ' + e(mm['failed'])) if mm['failed'] else ''}. Similarity falls back to TF-IDF with no model. Model output is only ever shown as a <span class="tag t-suggest">suggestion</span>.</p>
<h2>Keyboard</h2>
<ul class="plain"><li><kbd>/</kbd> search · <kbd>↑</kbd><kbd>↓</kbd> move through results · <kbd>Enter</kbd> open · <kbd>Esc</kbd> close</li>
<li>Column headings sort a table (Enter or Space on the focused heading).</li></ul>
<h2>Third-party code</h2><p>See <a href="assets/vendor/NOTICE.txt">NOTICE</a>.</p>"""
        self.page("about.html", "About", "", body, [("Overview", "index.html"), ("About", "")])

    # -- data files -----------------------------------------------------------------------

    def data(self) -> None:
        docs = []
        for d in self.m["drs"]:
            docs.append({"id": "dr:" + d["id"], "t": "DR", "title": f'{d["id"]} {d["title"]}',
                         "text": "", "u": d["href"]})
        for cid, c in self.m["claims"].items():
            docs.append({"id": "claim:" + cid, "t": "claim", "title": cid,
                         "text": c["quote"], "s": c["status"],
                         "u": dr_page(c["dr"]) + "#" + slug(cid)})
        for name, f in self.m["functions"].items():
            docs.append({"id": "fn:" + name, "t": "function", "title": name,
                         "text": (f.get("doc") or "").split("\n\n")[0][:200], "u": f["href"]})
        for decl, t in self.m["theorems"].items():
            first = t["claims"][0] if t["claims"] else ""
            u = (dr_page(self.m["claims"][first]["dr"]) + "#" + slug(first)) if first else ""
            docs.append({"id": "thm:" + decl, "t": "theorem", "title": decl,
                         "text": (t.get("statement") or "")[:300], "u": u})
        for m in self.m["modules"]:
            docs.append({"id": "mod:" + m["module"], "t": "module", "title": m["module"],
                         "text": "", "u": m["href"]})
        self.write("data/search.js", "window.SEARCH_DOCS=" + json.dumps(docs, separators=(",", ":")) + ";\n")
        self.write("data/graph.js", "window.GRAPH=" + json.dumps(self.m["graph"], separators=(",", ":")) + ";\n")
        self.write("data/model.json", json.dumps(self.m, separators=(",", ":"), default=list))

    # -- extraction -----------------------------------------------------------------------

    def extraction_chip(self, name: str) -> str:
        x = (self.m.get("extraction") or {}).get("functions", {}).get(name)
        if x is None:
            return ""
        if x["ok"]:
            href = f' href="{e(x["lean_url"])}"' if x["lean_url"] else ""
            chip = f'<a class="tag t-ok"{href} title="translated mechanically to Lean">extracted</a>'
            fn = self.m.get("functions", {}).get(name, {})
            if fn.get("bridged_by"):
                chip += (' <a class="tag t-ok" href="../extract/index.html#bridges" title="proved to compute '
                         f'what its mirror does: {e(", ".join(fn["bridged_by"]))}">bridged</a>')
            if x.get("flags"):
                chip += (' <a class="tag t-xfail" href="../extract/index.html#flags" title="'
                         + e("; ".join(x["flags"])) + '">not modelled: ' + str(len(x["flags"])) + "</a>")
            return chip
        return (f'<a class="tag t-xfail" href="../extract/index.html" title="{e(x["reason"])}">'
                f'not extracted: {e(x["root"] or x["reason"].split(":")[0])}</a>')

    def grammar_sections(self, x: dict) -> str:
        """Grammar coverage (railroad diagrams of CPython's PEG grammar), the code treemap, and the
        AST node table behind them. Charts follow the report's one-hue sequential scale; every chart
        has hover/focus details and a table view."""
        a = x.get("ast")
        if not a:
            return ""

        def pct(t: int, n: int) -> str:
            return f"{round(100 * t / n)}%" if n else "–"

        def meter(t: int, n: int) -> str:
            w = 100 * t / n if n else 0
            full = " full" if n and t == n else ""
            return f'<span class="qm{full}" aria-hidden="true"><span style="width:{w:.1f}%"></span></span>'

        # -- what to support next (constructs that refuse definitions themselves)
        gaps = [r for g in a["groups"] for r in g["rows"]
                if (r["total"] and not r["translated"]) or r["refused_directly"]]
        gaps.sort(key=lambda r: (-r["refused_directly"], -(r["total"] - r["translated"])))
        gaps = gaps[:12]
        top = max([r["refused_directly"] for r in gaps] + [1])
        gap_rows = "".join(
            f'<li tabindex="0" title="{e(r["production"])}: {r["refused_directly"]} definitions refused directly; '
            f'{r["total"] - r["translated"]} of {r["total"]} occurrences untranslated">'
            f'<span><code>{e(r["production"])}</code></span>'
            f'<span class="gbar"><span style="width:{100 * r["refused_directly"] / top:.1f}%"></span></span>'
            f'<span class="gval">{r["refused_directly"] or "–"}'
            f'<span class="muted"> · {r["total"] - r["translated"]} untranslated</span></span></li>'
            for r in gaps)

        rr_html, rr_tiles = "", ""
        gr = self.m.get("grammar")
        if gr:
            tm_ = gr["totals"]["m"]
            rr_tiles = f"""
  <div class="tile"><span class="lbl">Grammar rules modelled</span>
    <span class="big">{tm_["rules_good"]}<span class="of">/ {tm_["rules_used"]}</span></span>
    <span class="small muted">used in <code>src/</code>; {gr["rules_total"]} in the grammar</span></div>
  <div class="tile"><span class="lbl">Alternatives modelled</span>
    <span class="big">{tm_["alts_good"]}<span class="of">/ {tm_["alts_used"]}</span></span>
    <span class="small muted">used in <code>src/</code>; {gr["alts_total"]} in the grammar</span></div>"""
            rr_html = ('<p>Every rule of the grammar, with what is modelled highlighted part by part: '
                       '<a href="../grammar/index.html">Python grammar</a>.</p>')

        # -- treemap: packages > modules > definitions, area = AST nodes
        sizes = a.get("def_nodes", {})
        tm = self.treemap_svg([
            {"name": n, "module": r["module"], "weight": max(1, sizes.get(n, 1)), "cls": "full" if r["ok"] else "off",
             "tip": f'{n} · {max(1, sizes.get(n, 1)):,} AST nodes · '
                    + ("translated" if r["ok"] else f'refused: {r.get("root") or r.get("reason", "")}')}
            for n, r in x["functions"].items()], "Treemap of src/ definitions by size, translated or refused")

        # -- the table view: every AST node kind
        groups = []
        for g in a["groups"]:
            used = [r for r in g["rows"] if r["total"] or r["refused_directly"]]
            unused = [r["production"] for r in g["rows"] if not r["variant"] and not r["total"]]
            if not used and not unused:
                continue
            rows = []
            for r in sorted(used, key=lambda r: -r["total"]):
                name = (f'<span class="muted">↳ </span><code>{e(r["production"])}</code>' if r["variant"]
                        else f'<code>{e(r["production"])}</code>')
                rows.append(
                    f'<tr data-name="{e(r["production"].lower())}" data-total="{r["total"]}" '
                    f'data-pct="{r["translated"] / r["total"] if r["total"] else 0:.4f}" '
                    f'data-refused="{r["refused_directly"]}">'
                    f'<td>{name}</td><td>{meter(r["translated"], r["total"])}</td>'
                    f'<td class="num">{r["translated"]:,} / {r["total"]:,}</td>'
                    f'<td class="num">{pct(r["translated"], r["total"])}</td>'
                    f'<td class="num">{r["refused_directly"] or ""}</td></tr>')
            note = ('<tr class="unused"><td colspan="5" class="small muted">Not used in <code>src/</code>: '
                    + ", ".join(f"<code>{e(u)}</code>" for u in unused) + "</td></tr>") if unused else ""
            groups.append(f'<tbody class="grp"><tr class="gh"><th colspan="5"><code>{e(g["asdl"])}</code></th></tr>'
                          f'{"".join(rows)}{note}</tbody>')

        return f"""
{self.gx_css()}
<div class="gx" id="gx">
<section><h2 id="python-grammar-coverage">Python grammar coverage</h2>
<p class="doc">How much of Python's grammar the translator handles, measured on the grammar itself: CPython's PEG
grammar <code>Grammar/python.gram</code> (3.11), the source of the
<a href="https://docs.python.org/3.11/reference/grammar.html">Full Grammar specification</a> in the Python docs.
<code>src/</code> is parsed with a parser generated from it (pegen), every alternative instrumented, and each match
counts as <em>translated</em> when the definition holding it translated.</p>
<div class="tiles">{rr_tiles}
  <div class="tile"><span class="lbl">AST nodes translated</span>
    <span class="big">{pct(*a["nodes"])}</span>
    <span class="small muted">{a["nodes"][0]:,} of {a["nodes"][1]:,} nodes inside definitions</span></div>
</div>
<h3>What to support next</h3>
<p class="small muted">Constructs that refuse definitions themselves, ranked by how many; hover or focus a row for its occurrences.</p>
<ol class="gaps">{gap_rows}</ol>
{rr_html}
</section>
<section><h2 id="treemap">Where the code is</h2>
<p class="doc">Every definition in <code>src/</code> as a tile, its area its size in AST nodes, grouped by package and
module: <span class="legend" style="display:inline-flex"><span class="sw good"></span><span class="lt">✓ translated</span>
<span class="sw off"></span><span class="lt">refused</span></span>. Hover or focus a tile for the definition and why it was
refused; click to open its page. The list of every definition below is the table view.</p>
{tm}
</section>
<section><h2 id="ast-nodes">AST node table</h2>
<details><summary>Every node kind of Python's <code>ast</code> (Python {e(a["python"])}), with its occurrences inside
definitions and how many are translated: the table view behind the charts above.</summary>
<div class="controls"><input type="search" id="gxq" placeholder="Filter node kinds…" aria-label="Filter node kinds"></div>
<table class="data prods" id="gxt"><thead><tr>
<th class="sort" data-key="name">Node kind</th><th>Translated</th>
<th class="sort num" data-key="total">Occurrences</th><th class="sort num" data-key="pct">Share</th>
<th class="sort num" data-key="refused">Refused directly</th></tr></thead>{"".join(groups)}</table>
</details></section>
{self.gx_script()}
</div>"""

    def gx_css(self) -> str:
        """The charts' stylesheet: one validated sequential blue ramp, stepped for each theme."""
        return """<style>
.gx { --good:#0aac23; --crit:#dc3c3d; --q0:#84b9f3; --q1:#519ced; --q2:#2370cd; --q3:#1757ac; --q4:#0e3d7e; --qt:#e3eefb; --qf:#2370cd;
      --off:#c3c8d0; --offi:#333; }
:root[data-theme="dark"] .gx { --q0:#1757ac; --q1:#2370cd; --q2:#338ced; --q3:#6aabf1; --q4:#b6d5f8;
      --qt:#22324a; --qf:#6aabf1; --off:#4b505c; --offi:#ddd; }
.gx .gaps { list-style:none; padding:0; margin:.5em 0; max-width:820px; }
.gx .gaps li { display:grid; grid-template-columns:minmax(12em,16em) 1fr minmax(11em,auto); gap:.75em; align-items:center; padding:3px 0; }
.gx .gaps li:focus { outline:2px solid var(--qf); outline-offset:2px; }
.gx .gbar { height:12px; } .gx .gbar span { display:block; height:100%; background:var(--qf); border-radius:0 4px 4px 0; min-width:2px; }
.gx .gval, .gx .num { font-variant-numeric:tabular-nums; }
.gx .qm { display:inline-block; width:120px; height:8px; border-radius:4px; background:var(--qt); vertical-align:middle; overflow:hidden;
      box-shadow:inset 0 0 0 1px color-mix(in srgb, var(--qf) 25%, transparent); }
.gx .qm span { display:block; height:100%; background:var(--qf); border-radius:4px; }
.gx .controls { display:flex; gap:1em; align-items:center; flex-wrap:wrap; margin:.6em 0; }
.gx .legend { display:flex; align-items:center; gap:4px; font-size:.8em; margin:.3em 0 .8em; flex-wrap:wrap; }
.gx .legend .sw { display:inline-block; width:2.2em; height:.7em; border-radius:2px; }
.gx .legend .lt { margin-right:.7em; color:var(--text-2,#666); }
.gx .sw.q0 { background:var(--q0); } .gx .sw.q1 { background:var(--q1); } .gx .sw.q2 { background:var(--q2); }
.gx .sw.q3 { background:var(--q3); } .gx .sw.q4 { background:var(--q4); }
.gx .sw.dash { background:repeating-linear-gradient(90deg, var(--text-2,#888) 0 5px, transparent 5px 9px); height:2px; }
.gx .sw.crit { background:var(--crit); } .gx .sw.good { background:var(--good); }
.gx .qm.full span { background:var(--good); } .gx .vmeter.full .num { color:var(--good); font-weight:600; }
.gx .tm rect.d.full { fill:var(--good); } .gx .tm text.ml.full { fill:#fff; }
.gx .sw.on { background:var(--qf); } .gx .sw.off { background:var(--off); }
.gx details.rule { border-top:1px solid var(--edge,#ddd); padding:.25em 0; }
.gx details.rule > summary { display:grid; grid-template-columns:minmax(14em,20em) 9em 12em 1fr; gap:.6em; align-items:center; cursor:pointer; }
.gx details.rule[open] > summary { font-weight:600; }
.gx details.rule:target { background:color-mix(in srgb, var(--qf) 8%, transparent); }
.gx .rrwrap { overflow-x:auto; padding:.4em 0; }
.gx svg.railroad-diagram { background:transparent; }
.gx svg.railroad-diagram path { stroke-width:2; stroke:var(--text-2,#777); fill:none; }
.gx svg.railroad-diagram rect { stroke-width:1.5; stroke:var(--text-2,#777); fill:var(--sheet,#fff); }
.gx svg.railroad-diagram text { font:12px ui-monospace, monospace; fill:var(--text,#222); text-anchor:middle; }
.gx svg.railroad-diagram text.comment { font:italic 11px system-ui, sans-serif; fill:var(--text-2,#666); }
.gx svg.railroad-diagram g.non-terminal a text { text-decoration:underline; fill:var(--pen, var(--qf)); }
.gx.view-m g.alt.m-full > g path, .gx.view-m g.alt.m-full > g rect { stroke:var(--good); stroke-width:3; }
.gx.view-m g.alt.m-full text.comment { fill:var(--good); font-weight:600; }
.gx.view-m g.part.m-full path, .gx.view-m g.part.m-full rect { stroke:var(--good) !important; stroke-width:3; }
.gx.view-c g.alt.c-full > g path, .gx.view-c g.alt.c-full > g rect { stroke:var(--good); stroke-width:3; }
.gx.view-c g.alt.c-full text.comment { fill:var(--good); font-weight:600; }
.gx.view-c g.part.c-full path, .gx.view-c g.part.c-full rect { stroke:var(--good) !important; stroke-width:3; }
.gx.view-m g.alt.m-zero > g path, .gx.view-m g.alt.m-zero > g rect { stroke:var(--crit); stroke-width:3; }
.gx.view-m g.alt.m-zero text.comment { fill:var(--crit); font-weight:600; }
.gx.view-m g.part.m-zero path, .gx.view-m g.part.m-zero rect { stroke:var(--crit) !important; stroke-width:3; }
.gx.view-c g.alt.c-zero > g path, .gx.view-c g.alt.c-zero > g rect { stroke:var(--crit); stroke-width:3; }
.gx.view-c g.alt.c-zero text.comment { fill:var(--crit); font-weight:600; }
.gx.view-c g.part.c-zero path, .gx.view-c g.part.c-zero rect { stroke:var(--crit) !important; stroke-width:3; }
.gx.view-m g.alt.m-q0 > g path, .gx.view-m g.alt.m-q0 > g rect { stroke:var(--q0); }
.gx.view-m g.alt.m-q1 > g path, .gx.view-m g.alt.m-q1 > g rect { stroke:var(--q1); }
.gx.view-m g.alt.m-q2 > g path, .gx.view-m g.alt.m-q2 > g rect { stroke:var(--q2); }
.gx.view-m g.alt.m-q3 > g path, .gx.view-m g.alt.m-q3 > g rect { stroke:var(--q3); }
.gx.view-m g.alt.m-q4 > g path, .gx.view-m g.alt.m-q4 > g rect { stroke:var(--q4); }
.gx.view-m g.alt[class*="m-q"] > g path { stroke-width:3; }
.gx.view-m g.alt.m-none path, .gx.view-m g.alt.m-none rect { stroke-dasharray:4 3; opacity:.55; }
.gx.view-m g.part.m-none path, .gx.view-m g.part.m-none rect { stroke-dasharray:3 3; stroke:var(--text-2,#888) !important; opacity:.7; }
.gx.view-m g.part.m-once > path { stroke-dasharray:3 3; }
.gx.view-m .vm-other { }
.gx.view-c g.alt.c-q0 > g path, .gx.view-c g.alt.c-q0 > g rect { stroke:var(--q0); }
.gx.view-c g.alt.c-q1 > g path, .gx.view-c g.alt.c-q1 > g rect { stroke:var(--q1); }
.gx.view-c g.alt.c-q2 > g path, .gx.view-c g.alt.c-q2 > g rect { stroke:var(--q2); }
.gx.view-c g.alt.c-q3 > g path, .gx.view-c g.alt.c-q3 > g rect { stroke:var(--q3); }
.gx.view-c g.alt.c-q4 > g path, .gx.view-c g.alt.c-q4 > g rect { stroke:var(--q4); }
.gx.view-c g.alt[class*="c-q"] > g path { stroke-width:3; }
.gx.view-c g.alt.c-none path, .gx.view-c g.alt.c-none rect { stroke-dasharray:4 3; opacity:.55; }
.gx.view-c g.part.c-none path, .gx.view-c g.part.c-none rect { stroke-dasharray:3 3; stroke:var(--text-2,#888) !important; opacity:.7; }
.gx.view-c g.part.c-once > path { stroke-dasharray:3 3; }
.gx.view-c .vm-other { }
.gx.view-m .vmeter.v-c, .gx.view-c .vmeter.v-m { display:none; }
.gx .vmeter.zero .num { color:var(--crit); font-weight:600; }
.gx details.gtext pre { font-size:.8em; white-space:pre-wrap; margin:.3em 0; }
.gx .tmcrumb { position:sticky; top:0; z-index:2; min-height:1.8em; padding:.35em .6em; margin:.4em 0;
  background:var(--sheet,#fff); border:1px solid var(--edge,#ccc); border-radius:4px; font-size:.9em; }
.gx .tmcrumb .sep { color:var(--text-2,#888); } .gx .tmcrumb .info { color:var(--text-2,#666); }
.gx .tm { width:100%; max-width:1180px; height:auto; display:block; }
.gx .tm rect.d { stroke:var(--sheet,#fff); stroke-width:1; }
.gx .tm rect.d.on { fill:var(--qf); } .gx .tm rect.d.off { fill:var(--off); }
.gx .tm a:focus rect.d, .gx .tm rect.d:hover { stroke:var(--text,#000); stroke-width:2; }
.gx .tm rect.m { fill:none; stroke:var(--sheet,#fff); stroke-width:2; }
.gx .tm rect.p { fill:none; stroke:var(--text-2,#888); stroke-width:1; }
.gx .tm text { font:11px system-ui, sans-serif; pointer-events:none; }
.gx .tm text.pl { font-weight:600; fill:var(--text,#222); }
.gx .tm text.ml { fill:#fff; font-size:10px; } .gx .tm text.ml.off { fill:var(--offi); }
.gx table.prods tr.gh th { text-align:left; padding-top:1em; border-bottom:1px solid var(--edge,#ccc); }
.gx th.sort { cursor:pointer; user-select:none; } .gx th.sort::after { content:" ↕"; color:var(--text-2,#888); }
</style>"""

    def rules_html(self, gr: dict) -> str:
        """Every rule of the grammar as a collapsible railroad diagram, both views (modelled: in
        translated definitions; covered: executed by the tests), switched by the view control."""
        def pct(t: int, n: int) -> str:
            return f"{round(100 * t / n)}%" if n else "–"

        def meter(v: str, t: int, n: int) -> str:
            w = 100 * t / n if n else 0
            state = " zero" if n and not t else " full" if n and t == n else ""
            label = "✗ 0%" if state == " zero" else "✓ 100%" if state == " full" else pct(t, n)
            return (f'<span class="vmeter v-{v}{state}" title="{t:,} of {n:,}"><span class="qm{state}" aria-hidden="true">'
                    f'<span style="width:{w:.1f}%"></span></span> <span class="num">{label}</span></span>')

        items = []
        for r in gr["rules"]:
            n = r["m"][1]
            used = sum(1 for al in r["alts"] if al["m"][1])
            gap_m = any(al["m"][1] and al["m"][0] < al["m"][1] for al in r["alts"])
            gap_c = any(al["c"][1] and al["c"][0] < al["c"][1] for al in r["alts"])
            items.append(
                f'<details class="rule" id="rule-{e(r["name"])}" data-name="{e(r["name"])}" '
                f'data-used="{int(bool(n))}" data-gapm="{int(gap_m)}" data-gapc="{int(gap_c)}">'
                f'<summary><code class="rn">{e(r["name"])}</code>'
                f'<span class="num small">{n:,} matches</span>'
                f'<span class="vms">{meter("m", *r["m"])}{meter("c", *r["c"])}</span>'
                f'<span class="small muted">{used} of {len(r["alts"])} alternatives used</span></summary>'
                f'<div class="rrwrap">{r["svg"]}</div>'
                f'<details class="gtext"><summary class="small muted">grammar text</summary>'
                f'<pre>{e(r["text"])}</pre></details></details>')
        legend = "".join(f'<span class="sw q{i}"></span><span class="lt">{20 * i}–{20 * i + 20}%</span>'
                         for i in range(5))
        cov = "" if gr.get("has_coverage") else " disabled"
        return f"""
<div class="controls viewswitch" role="radiogroup" aria-label="What to highlight">
  <span class="small muted">Highlight:</span>
  <label><input type="radio" name="gview" value="m" checked> modelled (in translated definitions)</label>
  <label><input type="radio" name="gview" value="c" id="view-c"{cov}> covered (executed by the tests)</label>
</div>
<div class="controls">
  <input type="search" id="rrq" placeholder="Find a rule…" aria-label="Find a grammar rule">
  <label><input type="checkbox" id="rrgap"> Only rules with gaps in this view</label>
  <label><input type="checkbox" id="rrused"> Only rules used in src/</label>
  <button type="button" id="rropen">Expand all</button> <button type="button" id="rrclose">Collapse all</button>
</div>
<div class="legend" aria-hidden="true"><span class="sw crit"></span><span class="lt">✗ occurs in src/, none of it modelled / run</span>{legend}<span class="sw good"></span><span class="lt">✓ 100%</span><span class="sw dash"></span><span class="lt">never occurs in src/</span></div>
<div class="rules" id="rrlist">{"".join(items)}</div>"""

    def treemap_svg(self, entries: list[dict], aria: str) -> str:
        """Packages > modules > definitions; each entry has name, module, weight, cls (its fill
        class) and tip (hover text)."""
        from .treemap import layout

        pkgs: dict[str, dict[str, list[dict]]] = {}
        for d in entries:
            mod = d["module"]
            pkg = mod.rsplit(".", 1)[0] if "." in mod else mod
            pkgs.setdefault(pkg, {}).setdefault(mod, []).append(dict(d))
        tree = {"children": [{"name": p, "children": [
            {"name": m, "children": ds, "weight": sum(d["weight"] for d in ds)} for m, ds in mods.items()]}
            for p, mods in pkgs.items()]}
        for p in tree["children"]:
            p["weight"] = sum(m["weight"] for m in p["children"])
        W, H = 1180, 680
        layout(tree, (0, 0, W, H), pad=(0, 18, 1))
        have = set(self.m["functions"])
        out = []
        for p in tree["children"]:
            px, py, pw, ph = p["rect"]
            for m in p["children"]:
                for d in m["children"]:
                    dx, dy, dw, dh = d["rect"]
                    if dw < 0.5 or dh < 0.5:
                        continue
                    rect = (f'<rect class="d {d["cls"]}" x="{dx:.1f}" y="{dy:.1f}" width="{dw:.1f}" height="{dh:.1f}" '
                            f'data-pkg="{e(p["name"])}" data-mod="{e(m["name"])}" data-def="{e(d["name"])}" '
                            f'data-tip="{e(d["tip"])}" tabindex="0"><title>{e(d["tip"])}</title></rect>')
                    if d["name"] in have:
                        rect = f'<a href="../{function_page(d["name"])}" aria-label="{e(d["tip"])}">{rect}</a>'
                    out.append(rect)
                    if dw > 70 and dh > 14:
                        short = d["name"].rsplit(".", 1)[-1]
                        out.append(f'<text class="ml {d["cls"]}" x="{dx + 3:.1f}" y="{dy + 11:.1f}">'
                                   f'{e(short[: int(dw / 6)])}</text>')
                mx, my, mw, mh = m["rect"]
                out.append(f'<rect class="m" x="{mx:.1f}" y="{my:.1f}" width="{mw:.1f}" height="{mh:.1f}"/>')
            out.append(f'<rect class="p" x="{px + .5:.1f}" y="{py + .5:.1f}" width="{max(0, pw - 1):.1f}" height="{max(0, ph - 1):.1f}"/>')
            if pw > 60:
                out.append(f'<text class="pl" x="{px + 4:.1f}" y="{py + 13:.1f}">{e(p["name"][: int(pw / 7)])}</text>')
        crumb = ('<div class="tmcrumb" aria-live="polite"><span class="muted">Hover or focus a tile: '
                 'package › module › definition</span></div>')
        script = """<script>
(function () {
  document.querySelectorAll("svg.tm").forEach(function (svg) {
    var bar = svg.previousElementSibling;
    function show(t) {
      if (!t || !t.dataset || !t.dataset.def) return;
      var d = t.dataset, mod = d.mod, name = d.def;
      var short = name.indexOf(mod + ".") === 0 ? name.slice(mod.length + 1) : name;
      var rest = d.tip.indexOf(" · ") >= 0 ? d.tip.slice(d.tip.indexOf(" · ") + 3) : "";
      bar.innerHTML = "";
      [d.pkg, mod.slice(d.pkg.length + 1) || mod, short].forEach(function (part, i) {
        if (i) { var sep = document.createElement("span"); sep.className = "sep"; sep.textContent = " › "; bar.appendChild(sep); }
        var c = document.createElement("code"); c.textContent = part; bar.appendChild(c);
      });
      var info = document.createElement("span"); info.className = "info"; info.textContent = "  " + rest; bar.appendChild(info);
    }
    svg.addEventListener("mouseover", function (ev) { show(ev.target); });
    svg.addEventListener("focusin", function (ev) { show(ev.target.closest ? (ev.target.querySelector && ev.target.querySelector("rect.d")) || ev.target : ev.target); });
  });
})();
</script>"""
        return (crumb + f'<svg class="tm" viewBox="0 0 {W} {H}" role="img" aria-label="{e(aria)}">{"".join(out)}</svg>'
                + script)

    def gx_script(self) -> str:
        """Find/filter/expand for the rule list, opening a rule a link targets, and sorting and
        filtering the node table."""
        return """<script>
(function () {
  var root = document.getElementById("gx");
  function $(id) { return document.getElementById(id); }
  var rrq = $("rrq"), rrgap = $("rrgap"), rrused = $("rrused");
  function view() { var c = root.querySelector('input[name="gview"]:checked'); return c ? c.value : "m"; }
  function rr() {
    if (!rrq) return;
    var t = rrq.value.toLowerCase(), v = view();
    root.classList.remove("view-m", "view-c"); root.classList.add("view-" + v);
    root.querySelectorAll("details.rule").forEach(function (d) {
      d.hidden = (t && d.dataset.name.indexOf(t) < 0) || (rrgap.checked && d.dataset["gap" + v] !== "1")
        || (rrused.checked && d.dataset.used !== "1");
    });
  }
  root.querySelectorAll('input[name="gview"]').forEach(function (r) { r.addEventListener("change", rr); });
  if (rrq) {
    rrq.addEventListener("input", rr); rrgap.addEventListener("change", rr); rrused.addEventListener("change", rr);
    $("rropen").addEventListener("click", function () { root.querySelectorAll("details.rule:not([hidden])").forEach(function (d) { d.open = true; }); });
    $("rrclose").addEventListener("click", function () { root.querySelectorAll("details.rule").forEach(function (d) { d.open = false; }); });
    rr();
  }
  function openTarget() {
    var id = decodeURIComponent(location.hash.slice(1)), d = id && document.getElementById(id);
    if (d && d.tagName === "DETAILS") { d.hidden = false; d.open = true; setTimeout(function () { d.scrollIntoView({block: "start"}); }, 0); }
  }
  window.addEventListener("hashchange", openTarget); openTarget();
  var q = $("gxq");
  if (q) q.addEventListener("input", function () {
    var t = q.value.toLowerCase();
    root.querySelectorAll("#gxt tbody tr[data-name]").forEach(function (r) { r.hidden = t && r.dataset.name.indexOf(t) < 0; });
  });
  var dir = {};
  root.querySelectorAll("#gxt th.sort").forEach(function (th) {
    th.addEventListener("click", function () {
      var k = th.dataset.key, d = dir[k] = -(dir[k] || (k === "name" ? -1 : 1));
      root.querySelectorAll("#gxt tbody.grp").forEach(function (tb) {
        var rows = Array.prototype.slice.call(tb.querySelectorAll("tr[data-name]")), tail = tb.querySelector("tr.unused");
        rows.sort(function (a, b) { var x = a.dataset[k], y = b.dataset[k];
          return k === "name" ? d * x.localeCompare(y) : d * (parseFloat(x) - parseFloat(y)); });
        rows.forEach(function (r) { tb.insertBefore(r, tail); });
      });
    });
  });
})();
</script>"""

    def grammar_page(self) -> None:
        """The Python grammar tab: CPython's full grammar as railroad diagrams, every rule and every
        alternative, highlighting part by part what is modelled (in translated definitions) or
        covered (executed by the tests)."""
        g = self.m.get("grammar")
        crumbs = [("Overview", "index.html"), ("Python grammar", "")]
        if not g:
            self.page("grammar/index.html", "Python grammar", "grammar",
                      '<header class="page-head"><h1>Python grammar</h1><p class="doc">Not computed for this '
                      'report.</p></header>', crumbs)
            return
        tm, tc = g["totals"]["m"], g["totals"]["c"]
        cov_tiles = (f"""
  <div class="tile"><span class="lbl">Covered by the tests</span>
    <span class="big">{tc["alts_good"]}<span class="of">/ {tc["alts_used"]}</span></span>
    <span class="small muted">alternatives used in <code>src/</code> that the tests execute; rules {tc["rules_good"]} / {tc["rules_used"]}</span></div>"""
                     if g.get("has_coverage") else
                     '<div class="tile"><span class="lbl">Covered by the tests</span><span class="big">–</span>'
                     '<span class="small muted">build the report with <code>--run-coverage</code></span></div>')
        body = f"""{self.gx_css()}
<div class="gx view-m" id="gx">
<header class="page-head">
  <p class="eyebrow">The language, rule by rule</p>
  <h1>Python grammar</h1>
  <p class="doc">CPython's grammar in full: every rule of <code>Grammar/python.gram</code> (Python 3.11, the source
  of the <a href="https://docs.python.org/3.11/reference/grammar.html">Full Grammar specification</a>) as a railroad
  diagram, every alternative a track. <code>src/</code> is parsed with a parser generated from this grammar, and each
  match is counted where it occurs. Switch what the shading shows: <em>modelled</em>, the share of matches that lie in
  definitions translated to Lean; <em>covered</em>, the share the tests execute. Inside a track, an optional part that
  never occurs, or a repetition that never repeats, is dashed. Rules that only word error messages
  (<code>invalid_…</code>) are left out.</p>
</header>
<div class="tiles">
  <div class="tile"><span class="lbl">Rules and alternatives</span>
    <span class="big">{g["rules_total"]}<span class="of"> rules</span></span>
    <span class="small muted">{g["alts_total"]} alternatives; {tm["rules_used"]} rules and {tm["alts_used"]} alternatives used in <code>src/</code></span></div>
  <div class="tile"><span class="lbl">Modelled in Lean</span>
    <span class="big">{tm["alts_good"]}<span class="of">/ {tm["alts_used"]}</span></span>
    <span class="small muted">alternatives used in <code>src/</code> with translated matches; rules {tm["rules_good"]} / {tm["rules_used"]}</span></div>
  {cov_tiles}
</div>
<section><h2 id="rules">Every rule</h2>
{self.rules_html(g)}
</section>
{self.gx_script()}
<script>
(function () {{
  if (location.hash === "#view-c") {{
    var r = document.querySelector('input[name="gview"][value="c"]');
    if (r && !r.disabled) {{ r.checked = true; r.dispatchEvent(new Event("change")); }}
  }}
}})();
</script>
</div>"""
        self.page("grammar/index.html", "Python grammar", "grammar", body, crumbs, wide=True)

    def ast_coverage(self) -> None:
        """The AST coverage tab: Python's AST and grammar as covered by the coverage tool."""
        c = self.m.get("astcov")
        crumbs = [("Overview", "index.html"), ("AST coverage", "")]
        if not c:
            self.page("astcov/index.html", "AST coverage", "astcov",
                      '<header class="page-head"><h1>Python AST coverage</h1><p class="doc">No coverage data: '
                      'build the report with <code>--run-coverage</code> (or point <code>--coverage-data</code> at a '
                      '<code>.coverage</code> file) to see which parts of Python\'s grammar the tests execute.</p></header>',
                      crumbs)
            return

        def pct(t: int, n: int) -> str:
            return f"{round(100 * t / n)}%" if n else "–"

        ex, pa, mi = c["nodes"]
        n = ex + pa + mi
        gr = (self.m.get("grammar") or {}).get("totals", {}).get("c", {})
        gtot = self.m.get("grammar") or {}

        def bin_cls(d: list[int]) -> str:
            run = d[0] + d[1]
            tot = sum(d)
            if not tot or not run:
                return "off"
            f = run / tot
            return "full" if f == 1 else f"q{min(4, int(5 * f))}"

        sizes = (self.m.get("extraction") or {}).get("ast", {}).get("def_nodes", {})
        fns = (self.m.get("extraction") or {}).get("functions", {})
        entries = []
        for name, d in c["defs"].items():
            r = fns.get(name)
            if r is None:
                continue
            tot = sum(d)
            entries.append({"name": name, "module": r["module"], "weight": max(1, sizes.get(name, tot)),
                            "cls": bin_cls(d),
                            "tip": f"{name} · {d[0] + d[1]} of {tot} statements executed"
                                   + (f" ({d[1]} with a branch missed)" if d[1] else "")})
        tm = self.treemap_svg(entries, "Treemap of src/ definitions by size, shaded by the share of statements executed")
        legend = ('<span class="sw off"></span><span class="lt">not executed</span>'
                  + "".join(f'<span class="sw q{i}"></span><span class="lt">{20 * i}–{20 * i + 20}%</span>'
                            for i in range(5))
                  + '<span class="sw good"></span><span class="lt">✓ 100%</span>')

        def stack(r: dict) -> str:
            t = r["total"] or 1
            full = " full" if r["total"] and r["executed"] == r["total"] else ""
            return (f'<span class="stk{full}" aria-hidden="true">'
                    f'<span class="s-ex" style="width:{100 * r["executed"] / t:.1f}%"></span>'
                    f'<span class="s-pa" style="width:{100 * r["partial"] / t:.1f}%"></span></span>')

        groups = []
        for g in c["groups"]:
            used = [r for r in g["rows"] if r["total"]]
            unused = [r["production"] for r in g["rows"] if not r["variant"] and not r["total"]]
            if not used and not unused:
                continue
            rows = []
            for r in sorted(used, key=lambda r: -r["total"]):
                name = (f'<span class="muted">↳ </span><code>{e(r["production"])}</code>' if r["variant"]
                        else f'<code>{e(r["production"])}</code>')
                rows.append(
                    f'<tr data-name="{e(r["production"].lower())}" data-total="{r["total"]}" '
                    f'data-pct="{(r["executed"] + r["partial"]) / r["total"]:.4f}" data-missed="{r["missed"]}">'
                    f'<td>{name}</td><td>{stack(r)}</td>'
                    f'<td class="num">{r["executed"]:,}</td><td class="num">{r["partial"]:,}</td>'
                    f'<td class="num">{r["missed"]:,}</td>'
                    f'<td class="num">{pct(r["executed"] + r["partial"], r["total"])}</td></tr>')
            note = ('<tr class="unused"><td colspan="6" class="small muted">Not used in <code>src/</code>: '
                    + ", ".join(f"<code>{e(u)}</code>" for u in unused) + "</td></tr>") if unused else ""
            groups.append(f'<tbody class="grp"><tr class="gh"><th colspan="6"><code>{e(g["asdl"])}</code></th></tr>'
                          f'{"".join(rows)}{note}</tbody>')

        body = f"""{self.gx_css()}
<style>
.gx .stk {{ display:inline-flex; width:140px; height:8px; border-radius:4px; background:var(--qt); overflow:hidden; vertical-align:middle;
      box-shadow:inset 0 0 0 1px color-mix(in srgb, var(--qf) 25%, transparent); }}
.gx .stk .s-ex {{ background:var(--qf); }} .gx .stk .s-pa {{ background:var(--q0); }}
.gx .stk.full .s-ex {{ background:var(--good); }}
.gx .tm rect.d.q0 {{ fill:var(--q0); }} .gx .tm rect.d.q1 {{ fill:var(--q1); }} .gx .tm rect.d.q2 {{ fill:var(--q2); }}
.gx .tm rect.d.q3 {{ fill:var(--q3); }} .gx .tm rect.d.q4 {{ fill:var(--q4); }} .gx .tm rect.d.off {{ fill:var(--off); }}
.gx .tm text.ml.q0, .gx .tm text.ml.q1 {{ fill:#111; }}
:root[data-theme="dark"] .gx .tm text.ml.q3, :root[data-theme="dark"] .gx .tm text.ml.q4 {{ fill:#111; }}
</style>
<div class="gx" id="gx">
<header class="page-head">
  <p class="eyebrow">What the tests execute, node by node</p>
  <h1>Python AST coverage</h1>
  <p class="doc">The coverage tool (coverage.py, recording the differential tests that compare <code>src/</code> with the
  Lean model) at the level of Python's own syntax: every node of the <code>ast</code> module and every alternative of
  CPython's grammar (<code>Grammar/python.gram</code>, 3.11, the source of the
  <a href="https://docs.python.org/3.11/reference/grammar.html">Full Grammar specification</a>) found in
  <code>src/</code>, with the coverage state of the statement holding it: <em>executed</em>, <em>partial</em> (a branch
  ran but missed an arm) or <em>missed</em>.</p>
  <p class="small muted">Coverage data: {e(c["source"] or "unknown")}; {c["files_measured"]} of {c["files"]} files measured
  (a file the tests never import counts as missed).</p>
</header>
<div class="tiles">
  <div class="tile"><span class="lbl">AST nodes executed</span><span class="big">{pct(ex + pa, n)}</span>
    <span class="small muted">{ex + pa:,} of {n:,}; {pa:,} in a branch with an arm missed</span></div>
  <div class="tile"><span class="lbl">Grammar rules exercised</span>
    <span class="big">{gr.get("rules_good", 0)}<span class="of">/ {gr.get("rules_used", 0)}</span></span>
    <span class="small muted">used in <code>src/</code>; {gtot.get("rules_total", 0)} in the grammar</span></div>
  <div class="tile"><span class="lbl">Alternatives exercised</span>
    <span class="big">{gr.get("alts_good", 0)}<span class="of">/ {gr.get("alts_used", 0)}</span></span>
    <span class="small muted">used in <code>src/</code>; {gtot.get("alts_total", 0)} in the grammar</span></div>
</div>
<section><h2 id="grammar">Grammar production coverage</h2>
<p>Every rule of the grammar, with what the tests execute highlighted part by part:
<a href="../grammar/index.html#view-c">Python grammar</a> (switch to <em>covered</em>).</p>
</section>
<section><h2 id="treemap">Where the code is executed</h2>
<p class="doc">Every definition in <code>src/</code> as a tile sized by its AST nodes, grouped by package and module, shaded by
the share of its statements the tests execute; gray ones never run. Hover or focus a tile for its counts; click to open its page.</p>
<div class="legend" aria-hidden="true">{legend}</div>
{tm}
</section>
<section><h2 id="ast-nodes">AST node coverage</h2>
<p class="small muted">Every node kind of Python's <code>ast</code> found in <code>src/</code>: occurrences executed, partial and
missed. Sort by a column; filter by name. The bar shows executed (dark) and partial (light).</p>
<div class="controls"><input type="search" id="gxq" placeholder="Filter node kinds…" aria-label="Filter node kinds"></div>
<table class="data prods" id="gxt"><thead><tr>
<th class="sort" data-key="name">Node kind</th><th>Executed</th><th class="num">Executed</th><th class="num">Partial</th>
<th class="sort num" data-key="missed">Missed</th><th class="sort num" data-key="pct">Share run</th></tr></thead>
{"".join(groups)}</table>
</section>
{self.gx_script()}
</div>"""
        self.page("astcov/index.html", "AST coverage", "astcov", body, crumbs, wide=True)

    def extraction(self) -> None:
        x = self.m.get("extraction")
        if not x:
            self.page("extract/index.html", "Extraction", "extract",
                      '<header class="page-head"><h1>Python → Lean extraction</h1><p class="doc">No '
                      'extraction yet: run <code>uv run python -m scripts.pyextract</code>.</p></header>',
                      [("Overview", "index.html"), ("Extraction", "")])
            return
        root = "../"
        tiles = f"""<div class="tiles">
  <div class="tile"><span class="lbl">Definitions translated</span>
    <span class="big">{x['ok']}<span class="of">/ {x['total']}</span></span>
    <span class="small muted">functions, methods and module constants, each agreeing with CPython</span></div>
  <div class="tile"><span class="lbl">Classes translated</span>
    <span class="big">{x['types_ok']}<span class="of">/ {x['types_total']}</span></span>
    <span class="small muted">records, enums and heap objects</span></div>
  <div class="tile"><span class="lbl">With outside calls replayed</span>
    <span class="big">{x['with_outside_calls']}</span>
    <span class="small muted">calls out of <code>src/</code> checked call by call</span></div>
</div>"""
        blockers = "".join(
            f"<tr><td><code>{e(b['key'])}</code></td><td class=\"num\">{b['kept']}</td>"
            f"<td class=\"num\">{b['direct']}</td></tr>" for b in x["blockers"])
        have = {m["module"] for m in self.m["modules"]}
        mods = "".join(
            "<tr><td>" + (f'<a href="{root}{module_page(m["module"])}"><code>{e(m["module"])}</code></a>'
                          if m["module"] in have else f'<code>{e(m["module"])}</code>')
            + f'</td><td>{ratio_bar(m["ok"], m["total"])}</td></tr>' for m in x["modules"])
        rows = []
        for r in x["functions"].values():
            if r["ok"]:
                status = '<span class="tag t-ok">translated</span>'
                detail = (f'<a href="{e(r["lean_url"])}"><code>{e(r["lean"])}</code></a>' if r["lean_url"]
                          else f'<code>{e(r["lean"])}</code>')
                extra = []
                if r["outside"]:
                    extra.append(f'outside calls: {", ".join(f"<code>{e(o)}</code>" for o in r["outside"][:4])}'
                                 + (" …" if len(r["outside"]) > 4 else ""))
                if r["heap"]:
                    extra.append("heap object")
                if r["while_loop"]:
                    extra.append("<code>while</code> (runs; not yet provable)")
                if r.get("flags"):
                    extra.append("not modelled: " + "; ".join(e(f) for f in r["flags"]))
                if extra:
                    detail += '<br><span class="small muted">' + " · ".join(extra) + "</span>"
            else:
                status = '<span class="tag t-xfail">refused</span>'
                detail = f'<span class="small">{e(r["reason"][:160])}</span>'
                if r["root"] and r["root"] != r["reason"].split(":")[0]:
                    detail += f'<br><span class="small muted">root: <code>{e(r["root"])}</code></span>'
            name = self.fn_link(r["name"], root) if r["name"] in self.m["functions"] else f'<code>{e(r["name"])}</code>'
            rows.append(f'<tr data-ok="{int(r["ok"])}" data-text="{e(r["name"].lower())} {e(r["root"].lower())}">'
                        f'<td>{name}</td><td>{status}</td><td>{detail}</td></tr>')
        body = f"""
<header class="page-head">
  <p class="eyebrow">Mechanical translation, after Charon/Aeneas</p>
  <h1>Python → Lean extraction</h1>
  <p class="doc"><code>scripts/pyextract</code> translates <code>src/</code> with mypy's types into Lean
  <code>do</code> code in <code>Py.M</code> (exceptions over a world of replayed outside calls and a heap).
  A definition translates completely or is refused with its reason; every translated one is checked
  against CPython on generated inputs, outside-call traces and heap objects included.
  See <code>spec/EXTRACTION.md</code>.</p>
</header>
{tiles}
{self.grammar_sections(x)}
{self.blockers_section(blockers)}
{self.bridges_section(root)}
<section id="flags"><h2>Not modelled at run time</h2>
<p class="small muted">A translated definition can still reach a step the model does not follow: it is flagged
(<code>Py.Value.castError</code>) rather than given a meaning, and the differential tests set such an example aside.
{x.get("with_flags", 0)} of {x["ok"]} translated definitions hold one; the runtime flags further cases of its own.</p>
<table class="data"><thead><tr><th>Step flagged in generated code</th><th class="num">Definitions</th></tr></thead>
<tbody>{"".join(f'<tr><td>{e(f["step"])}</td><td class="num">{f["definitions"]}</td></tr>' for f in x.get("flags", []))}</tbody></table></section>
<section><h2>By module</h2>
<table class="data"><thead><tr><th>Module</th><th>Translated</th></tr></thead><tbody>{mods}</tbody></table></section>
<section><h2>Every definition</h2>
<p><input id="xfilter" type="search" placeholder="Filter by name or blocker…" aria-label="Filter definitions">
<label><input type="checkbox" id="xrefused"> refused only</label></p>
<table class="data" id="xtable"><thead><tr><th>Definition</th><th>Status</th><th>Lean, or why not</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table>
<script>
(function () {{
  var q = document.getElementById("xfilter"), only = document.getElementById("xrefused");
  var rows = document.querySelectorAll("#xtable tbody tr");
  function apply() {{
    var t = q.value.toLowerCase();
    rows.forEach(function (r) {{
      var show = (!t || r.dataset.text.indexOf(t) >= 0) && (!only.checked || r.dataset.ok === "0");
      r.hidden = !show;
    }});
  }}
  q.addEventListener("input", apply); only.addEventListener("change", apply);
}})();
</script></section>"""
        self.page("extract/index.html", "Extraction", "extract", body,
                  [("Overview", "index.html"), ("Extraction", "")], wide=True)

    @staticmethod
    def blockers_section(blockers: str) -> str:
        if not blockers:
            return ('<section><h2>What blocks the rest</h2><p class="doc">Nothing: every definition '
                    "translates.</p></section>")
        return f"""<section><h2>What blocks the rest</h2>
<p class="small muted">Each refused definition is charged to the root construct that keeps it out, following calls to
refused functions. Fixing from the top brings in the most code.</p>
<table class="data"><thead><tr><th>Blocker</th><th class="num">Kept out</th><th class="num">Directly</th></tr></thead>
<tbody>{blockers}</tbody></table></section>"""

    def bridges_section(self, root: str) -> str:
        """The mirrors proved equal to their translation (`@[py_refines]`), and what that carries."""
        tiles = {t["key"]: t for t in self.m["summary"]["tiles"]}
        b, c = tiles.get("bridges", {}), tiles.get("claims_on_extracted", {})
        rows = "".join(
            f'<tr><td>{self.fn_link(n, root)}</td><td>{", ".join(f"<code>{e(d)}</code>" for d in f["bridged_by"])}</td></tr>'
            for n, f in sorted(self.m["functions"].items()) if f.get("bridged_by"))
        return f"""<section id="bridges"><h2>Bridges to the model</h2>
<p class="doc">A bridge (<code>@[py_refines]</code>) proves that the translated function computes what its hand-written
mirror computes, on every input. A claim proved of the mirrors then holds of the translated Python.
<b>{b.get("value", 0)}</b> of {b.get("total", "?")} mirrors with a translation are bridged;
<b>{c.get("value", 0)}</b> of {c.get("total", "?")} proved claims hold of the translated code.</p>
<table class="data"><thead><tr><th>Python</th><th>Bridge theorem</th></tr></thead><tbody>{rows}</tbody></table></section>"""

    # -- Code explorer --------------------------------------------------------------------

    @staticmethod
    def explore_page(path: str) -> str:
        return f"explore/{path}.html"

    def explore_tree(self, files: list[dict], here: str | None, root: str) -> str:
        """`src/` as folders and files; the open file's folders open, the file marked."""
        tree: dict = {}
        for f in files:
            node = tree
            parts = f["path"].split("/")
            for part in parts[:-1]:
                node = node.setdefault(part + "/", {})
            node[parts[-1]] = f

        def render(node: dict, prefix: str) -> str:
            items = []
            for key in sorted(node, key=lambda k: (not k.endswith("/"), k)):
                v = node[key]
                if key.endswith("/"):
                    sub = prefix + key
                    is_open = (here is None and prefix == "") or (here or "").startswith(sub)
                    items.append(f'<li><details{" open" if is_open else ""}><summary>'
                                 f'<span class="ico" aria-hidden="true">▸</span>{e(key)}</summary>'
                                 f'{render(v, sub)}</details></li>')
                else:
                    c = v["counts"]
                    cur = ' aria-current="page" class="here"' if v["path"] == here else ""
                    full = bool(c["defs"]) and c["translated"] == c["defs"]
                    th = f' · {c["theorems"]}⊢' if c["theorems"] else ""
                    meter = (f'<span class="xt-n{" full" if full else ""}" title="{c["translated"]} of '
                             f'{c["defs"]} definitions translated; {c["theorems"]} theorems">'
                             f'{c["translated"]}/{c["defs"]}{th}</span>')
                    items.append(f'<li><a href="{root}{self.explore_page(v["path"])}"{cur}>{e(key)}</a>{meter}</li>')
            return f'<ul>{"".join(items)}</ul>'

        return ('<nav class="xtree" aria-label="Source files"><div class="pane-head"><span class="lbl">src/</span>'
                '<input type="search" placeholder="filter files" data-xfilter aria-label="Filter files"></div>'
                f'{render(tree, "")}</nav>')

    @staticmethod
    def explore_script() -> str:
        return """<script>
document.querySelectorAll('[data-xfilter]').forEach(function (box) {
  box.addEventListener('input', function () {
    var q = box.value.toLowerCase(), nav = box.closest('nav');
    nav.querySelectorAll('li').forEach(function (li) {
      if (li.querySelector('details')) return;
      li.hidden = !!q && li.textContent.toLowerCase().indexOf(q) < 0;
    });
    Array.prototype.slice.call(nav.querySelectorAll('details')).reverse().forEach(function (d) {
      var any = Array.prototype.some.call(d.querySelectorAll('li'), function (li) {
        return !li.hidden && !li.querySelector('details'); });
      d.parentNode.hidden = !any;
      if (q) d.open = any;
    });
  });
});
</script>"""

    def explore_index(self, x: dict) -> None:
        files = x["files"]
        n_defs = sum(f["counts"]["defs"] for f in files)
        n_ok = sum(f["counts"]["translated"] for f in files)
        n_mir = sum(f["counts"]["mirrored"] for f in files)
        n_th = len({t["decl"] for f in files for d in f["defs"] for t in d["theorems"]})
        n_on = len({t["decl"] for f in files for d in f["defs"] for t in d["theorems"] if t["on"] == "translation"})
        body = f"""
<header class="page-head">
  <p class="eyebrow">code explorer</p>
  <h1>Python and its Lean, file by file</h1>
  <p class="lede">Every file of <code>src/</code>. Open one to see each definition's Python beside its
  mechanical Lean translation (<code>spec/PyExtracted</code>), the hand-written mirrors tied to it, and
  the theorems about it: those proving a claim that names it, and those stated over its translation.</p>
  <p class="meta-line"><span class="lbl">files</span> {len(files)}
   <span class="lbl">definitions</span> {n_defs}
   <span class="lbl">translated</span> {ratio_bar(n_ok, n_defs)}
   <span class="lbl">mirrored</span> {n_mir}
   <span class="lbl">theorems</span> {n_th} <span class="muted small">({n_on} over translations)</span></p>
</header>
<div class="xwrap">{self.explore_tree(files, None, "../")}
<section class="xmain"><p class="muted">Pick a file on the left. Beside each file: definitions translated
of all its definitions, then the theorems about them (⊢).</p></section></div>
{self.explore_script()}"""
        self.page("explore/index.html", "Code explorer", "explore", body,
                  [("Overview", "index.html"), ("Code explorer", "")], wide=True)

    def explore_card(self, f: dict, d: dict, hl: list[str], root: str) -> str:
        py_rows = "".join(
            f'<tr id="L{n}"><td class="ln"><a href="{e(f["url"])}#L{n}">{n}</a></td>'
            f'<td class="code">{hl[n - 1] if 0 < n <= len(hl) else ""}</td></tr>'
            for n in range(d["line"], min(d["end_line"], len(hl)) + 1))
        py = f'<table class="src py"><tbody>{py_rows}</tbody></table>'
        head = '<div class="pane-head"><span class="lbl">Lean translation</span>'
        if d["lean"]:
            ln = d["lean"]
            lean = (f'{head} <a href="{e(ln["url"])}"><code>{e(ln["file"])}:{ln["start"]}</code></a></div>'
                    + self.lean_pre({"lines": ln["lines"], "start": ln["start"]}))
        else:
            lean = f'{head}</div><p class="xnot">Not translated: <code>{e(d["reason"])}</code></p>'
        mirrors = ""
        if d["mirrors"]:
            mirrors = ('<p class="meta-line"><span class="lbl">hand-written mirror</span> '
                       + ", ".join(f'<a href="{e(m["url"] or "#")}"><code>{e(m["decl"])}</code></a>'
                                   for m in d["mirrors"]) + "</p>")
        ths = []
        for t in d["theorems"]:
            claims = " ".join(self.claim_link(c, root) for c in t["claims"])
            on_tr = t["on"] == "translation"
            where = "over its translation" if on_tr else "for a claim naming it"
            stmt = "\n".join(lean_lines(t["statement"].splitlines())) if t["statement"] else ""
            ths.append(f'<li><div class="xth-head"><a href="{e(t["url"] or "#")}"><code>{e(t["decl"])}</code></a> '
                       f'<span class="tag{" on-tr" if on_tr else ""}">{where}</span> {claims}</div>'
                       + (f'<pre class="xstmt">{stmt}</pre>' if stmt else "") + "</li>")
        if ths:
            plural = "s" if len(ths) != 1 else ""
            theorems = (f'<details class="xths" open><summary>{len(ths)} theorem{plural}'
                        f'</summary><ul class="plain">{"".join(ths)}</ul></details>')
        else:
            theorems = '<p class="muted small">No theorem about it yet.</p>'
        st = chip("proved", "translated") if d["ok"] else chip("unmodelled", "not translated")
        fn = self.fn_link(d["name"], root, True) if d["name"] in self.m["functions"] \
            else f'<code>{e(d["qualname"])}</code>'
        count = f'<span class="tag">{len(d["theorems"])} ⊢</span>' if d["theorems"] else ""
        return (f'<section class="xdef" id="{slug(d["qualname"])}">'
                f'<header class="xdef-head"><h2>{fn}</h2> <span class="muted small">{e(d["kind"])} · lines '
                f'{d["line"]}–{d["end_line"]}</span> {st} {count}</header>'
                f'<div class="side xside"><section class="pane" aria-label="Python"><div class="pane-head">'
                f'<span class="lbl">Python</span></div>{py}</section>'
                f'<section class="pane" aria-label="Lean">{lean}</section></div>{mirrors}{theorems}</section>')

    def explore_file(self, x: dict, f: dict) -> None:
        rel = self.explore_page(f["path"])
        root = "../" * rel.count("/")
        hl = python_lines(f["lines"])
        cards = "".join(self.explore_card(f, d, hl, root) for d in f["defs"])
        c = f["counts"]
        toc = "".join(f'<li><a href="#{slug(d["qualname"])}"><code>{e(d["qualname"])}</code></a>'
                      + (" ✓" if d["ok"] else "") + (f' · {len(d["theorems"])}⊢' if d["theorems"] else "")
                      + "</li>" for d in f["defs"])
        toc_html = (f'<details class="xtoc"><summary>{len(f["defs"])} definitions</summary>'
                    f'<ul class="plain cols">{toc}</ul></details>') if f["defs"] \
            else '<p class="muted">No definitions.</p>'
        body = f"""
<header class="page-head">
  <p class="eyebrow"><a href="{root}explore/index.html">code explorer</a> · <a href="{e(f['url'])}"><code>src/{e(f['path'])}</code></a> · {len(f['lines'])} lines</p>
  <h1><code>{e(f['module'])}</code></h1>
  <p class="meta-line"><span class="lbl">translated</span> {ratio_bar(c['translated'], c['defs'])}
   <span class="lbl">mirrored</span> {c['mirrored']}
   <span class="lbl">theorems</span> {c['theorems']} <span class="muted small">({c['on_translation']} over translations)</span></p>
</header>
<div class="xwrap">{self.explore_tree(x["files"], f["path"], root)}
<section class="xmain">{toc_html}
{cards}</section></div>
{self.explore_script()}"""
        self.page(rel, f["path"], "explore", body,
                  [("Overview", "index.html"), ("Code explorer", "explore/index.html"), (f["path"], "")], wide=True)

    def all(self) -> None:
        x = self.m.get("explorer") or {"files": []}
        self.explore_index(x)
        for f in x["files"]:
            self.explore_file(x, f)
        self.overview()
        self.dr_index()
        for d in self.m["drs"]:
            self.dr_detail(d)
        self.corr_index()
        for m in self.m["modules"]:
            self.module(m)
        for name in self.m["functions"]:
            self.function(name)
        self.graph()
        self.matrix()
        self.missing()
        self.scope()
        self.about()
        self.extraction()
        self.ast_coverage()
        self.grammar_page()
        self.data()


def clip(text: str, n: int) -> str:
    """*text* cut at a word boundary to about *n* characters, with an ellipsis."""
    if len(text) <= n:
        return text
    cut = text[:n].rsplit(" ", 1)[0]
    return cut.rstrip(",;:.") + "\u2026"


def _taken(items: list[dict[str, Any]]) -> str:
    if not items:
        return '<span class="muted">–</span>'
    taken = sum(1 for x in items if x.get("taken"))
    cls = "ok" if taken == len(items) else "part"
    return f'<span class="taken {cls}" data-sort="{len(items) - taken}">{taken}/{len(items)}</span>'


def _details(summary: str, inner: str) -> str:
    if not inner:
        return f'<p class="muted small">{summary}: none.</p>'
    return f'<details class="fold"><summary>{summary}</summary><div>{inner}</div></details>'
