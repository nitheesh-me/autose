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
            return f'<a class="tag t-ok"{href} title="translated mechanically to Lean">extracted</a>'
        return (f'<a class="tag t-xfail" href="../extract/index.html" title="{e(x["reason"])}">'
                f'not extracted: {e(x["root"] or x["reason"].split(":")[0])}</a>')

    def grammar_sections(self, a: dict | None) -> str:
        """Python grammar production coverage, and the module × node-kind heatmap."""
        if not a:
            return ""

        def status(r: dict) -> str:
            if not r["total"]:
                return '<span class="tag">unused in src/</span>'
            if r["translated"]:
                return '<span class="tag t-ok">supported</span>'
            return '<span class="tag t-xfail">not yet</span>'

        groups = []
        for g in a["groups"]:
            rows = []
            for r in g["rows"]:
                if r["variant"] and not r["total"] and not r["refused_directly"]:
                    continue
                name = (f'<span class="muted">↳</span> <code>{e(r["production"])}</code>' if r["variant"]
                        else f'<code>{e(r["production"])}</code>')
                rows.append(
                    f'<tr data-unused="{int(not r["total"])}"><td>{name}</td><td>{status(r)}</td>'
                    f'<td>{ratio_bar(r["translated"], r["total"], r["production"])}</td>'
                    f'<td class="num">{r["refused_directly"] or ""}</td></tr>')
            seen = sum(1 for r in g["rows"] if not r["variant"] and r["total"])
            sup = sum(1 for r in g["rows"] if not r["variant"] and r["translated"])
            cons = sum(1 for r in g["rows"] if not r["variant"])
            groups.append(
                f'<tbody><tr class="group"><th colspan="4"><code>{e(g["asdl"])}</code> '
                f'<span class="small muted">{sup} supported · {seen} used in src/ · {cons} in the grammar'
                f'</span></th></tr>{"".join(rows)}</tbody>')

        def cell(t: int, n: int) -> str:
            if not n:
                return '<td class="heat na" title="none">·</td>'
            f = t / n
            return (f'<td class="heat" style="background:hsl({int(120 * f)},65%,{88 - 18 * f:.0f}%)" '
                    f'title="{t} of {n} occurrences in translated definitions">{round(100 * f)}</td>')

        head = "".join(f'<th class="rot"><span>{e(c)}</span></th>' for c in a["columns"])
        heat_rows = "".join(
            f'<tr><td><code>{e(h["module"])}</code></td>{cell(*h["all"])}'
            + "".join(cell(t, n) for t, n in h["cells"]) + "</tr>" for h in a["heatmap"])
        return f"""
<style>
table.grammar tr.group th {{ text-align:left; padding-top:1em; border-bottom:1px solid var(--line, #ccc); }}
table.heatmap td.heat {{ text-align:center; font-size:.75em; color:#222; min-width:2.2em; }}
table.heatmap td.na {{ color:#aaa; }}
table.heatmap th.rot {{ height:9em; white-space:nowrap; vertical-align:bottom; }}
table.heatmap th.rot span {{ display:inline-block; transform:rotate(-60deg); transform-origin:left bottom;
  width:1.6em; font-weight:normal; font-size:.8em; }}
</style>
<section><h2>Python grammar coverage</h2>
<p class="small muted">Every production of Python's own grammar (the ASDL behind <code>ast</code>, Python
{e(a["python"])}), with how many of its occurrences in <code>src/</code> lie in translated definitions. A
production is <em>supported</em> once some occurrence translates; the bar counts occurrences, so it also
reflects definitions refused for other reasons. <em>Refused directly</em> counts definitions whose own
refusal names the production. Variants (↳) are forms the translator treats differently.</p>
<div class="tiles">
  <div class="tile"><span class="lbl">Productions supported</span>
    <span class="big">{a["productions_supported"]}<span class="of">/ {a["productions_seen"]}</span></span>
    <span class="small muted">of those used in <code>src/</code> ({a["productions"]} in the grammar)</span></div>
  <div class="tile"><span class="lbl">AST nodes in translated definitions</span>
    <span class="big">{a["nodes"][0]}<span class="of">/ {a["nodes"][1]}</span></span>
    <span class="small muted">{round(100 * a["nodes"][0] / max(1, a["nodes"][1]))}% of the nodes inside definitions</span></div>
</div>
<p><label><input type="checkbox" id="gunused"> hide productions unused in src/</label></p>
<table class="data grammar" id="gtable"><thead><tr><th>Production</th><th>Status</th>
<th>Occurrences translated</th><th class="num">Refused directly</th></tr></thead>{"".join(groups)}</table>
<script>
(function () {{
  var box = document.getElementById("gunused");
  box.addEventListener("change", function () {{
    document.querySelectorAll('#gtable tr[data-unused="1"]').forEach(function (r) {{ r.hidden = box.checked; }});
  }});
}})();
</script></section>
<section><h2>AST heatmap</h2>
<p class="small muted">Per module, the share of each node kind's occurrences that lie in translated definitions
(the {len(a["columns"])} most frequent kinds; <em>all</em> is every node). Green is translated, red is not;
hover for counts.</p>
<div style="overflow-x:auto"><table class="data heatmap"><thead><tr><th>Module</th><th class="rot"><span>all</span></th>{head}</tr></thead>
<tbody>{heat_rows}</tbody></table></div></section>"""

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
{self.grammar_sections(x.get("ast"))}
<section><h2>What blocks the rest</h2>
<p class="small muted">Each refused definition is charged to the root construct that keeps it out, following calls to
refused functions. Fixing from the top brings in the most code.</p>
<table class="data"><thead><tr><th>Blocker</th><th class="num">Kept out</th><th class="num">Directly</th></tr></thead>
<tbody>{blockers}</tbody></table></section>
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

    def all(self) -> None:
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
