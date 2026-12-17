/* verified-SE report: theme, search, sortable tables, filters. No framework, no network:
 * every file is loaded from the report folder, so the pages work opened from disk. */
(function () {
  "use strict";
  var root = document.body.getAttribute("data-root") || "";
  var docEl = document.documentElement;

  /* ---------- light / dark ---------- */
  if (!docEl.dataset.theme && window.matchMedia && matchMedia("(prefers-color-scheme: dark)").matches) {
    docEl.dataset.theme = "dark";
  }
  var themeBtn = document.querySelector(".theme");
  if (themeBtn) {
    themeBtn.addEventListener("click", function () {
      var next = docEl.dataset.theme === "dark" ? "light" : "dark";
      docEl.dataset.theme = next;
      try { localStorage.setItem("vse-theme", next); } catch (_) { /* file:// may refuse */ }
      document.dispatchEvent(new CustomEvent("vse-theme"));
    });
  }

  /* ---------- load a script from the report folder (works on file://) ---------- */
  var loading = {};
  function load(src) {
    if (!loading[src]) {
      loading[src] = new Promise(function (resolve, reject) {
        var s = document.createElement("script");
        s.src = root + src;
        s.onload = resolve;
        s.onerror = reject;
        document.head.appendChild(s);
      });
    }
    return loading[src];
  }

  /* ---------- search ---------- */
  var input = document.getElementById("q");
  var list = document.getElementById("q-results");
  var index = null;
  var active = -1;
  var LABEL = { DR: "DR", claim: "claim", "function": "function", theorem: "theorem", module: "module" };

  function ensureIndex() {
    if (index) return Promise.resolve(index);
    return Promise.all([load("assets/vendor/minisearch-7.2.0.js"), load("data/search.js")]).then(function () {
      index = new MiniSearch({
        fields: ["title", "text"],
        storeFields: ["t", "title", "text", "u", "s"],
        tokenize: function (s) { return s.split(/[\s.,:;()\[\]`'"\/_-]+/).filter(Boolean); },
        searchOptions: { boost: { title: 3 }, prefix: true, fuzzy: 0.15, combineWith: "AND" }
      });
      index.addAll(window.SEARCH_DOCS || []);
      return index;
    });
  }

  function render(results, q) {
    list.innerHTML = "";
    active = -1;
    if (!q) { close(); return; }
    if (!results.length) {
      var li = document.createElement("li");
      li.className = "empty";
      li.textContent = "Nothing matches “" + q + "”.";
      list.appendChild(li);
    }
    results.slice(0, 12).forEach(function (r, i) {
      var li = document.createElement("li");
      li.setAttribute("role", "option");
      li.id = "q-opt-" + i;
      var a = document.createElement("a");
      a.href = root + r.u;
      a.tabIndex = -1;
      var t = document.createElement("span"); t.className = "rt"; t.textContent = (LABEL[r.t] || r.t) + (r.s ? " · " + r.s : "");
      var n = document.createElement("span"); n.className = "rn"; n.textContent = r.title;
      var x = document.createElement("span"); x.className = "rx"; x.textContent = r.text || "";
      a.appendChild(t); a.appendChild(n); a.appendChild(x);
      li.appendChild(a);
      list.appendChild(li);
    });
    list.hidden = false;
    input.setAttribute("aria-expanded", "true");
  }
  function close() {
    list.hidden = true;
    input.setAttribute("aria-expanded", "false");
    input.removeAttribute("aria-activedescendant");
  }
  function move(step) {
    var items = list.querySelectorAll("li[role=option]");
    if (!items.length) return;
    if (active >= 0) items[active].setAttribute("aria-selected", "false");
    active = (active + step + items.length) % items.length;
    items[active].setAttribute("aria-selected", "true");
    input.setAttribute("aria-activedescendant", items[active].id);
    items[active].scrollIntoView({ block: "nearest" });
  }
  if (input) {
    var timer = null;
    input.addEventListener("focus", function () { ensureIndex(); });
    input.addEventListener("input", function () {
      clearTimeout(timer);
      var q = input.value.trim();
      timer = setTimeout(function () {
        ensureIndex().then(function (ix) {
          var res = q ? ix.search(q) : [];
          if (q && !res.length) res = ix.search(q, { combineWith: "OR" });
          render(res, q);
        });
      }, 60);
    });
    input.addEventListener("keydown", function (ev) {
      if (ev.key === "ArrowDown") { ev.preventDefault(); move(1); }
      else if (ev.key === "ArrowUp") { ev.preventDefault(); move(-1); }
      else if (ev.key === "Enter") {
        var items = list.querySelectorAll("li[role=option] a");
        var pick = items[active >= 0 ? active : 0];
        if (pick) { ev.preventDefault(); location.href = pick.href; }
      } else if (ev.key === "Escape") { close(); input.blur(); }
    });
    document.addEventListener("click", function (ev) {
      if (!ev.target.closest || !ev.target.closest(".search")) close();
    });
  }
  document.addEventListener("keydown", function (ev) {
    var tag = (ev.target && ev.target.tagName) || "";
    if (ev.key === "/" && !/INPUT|TEXTAREA|SELECT/.test(tag) && input) {
      ev.preventDefault();
      input.focus();
      input.select();
    }
  });

  /* ---------- sortable tables ---------- */
  function cellValue(td) {
    if (!td) return "";
    var el = td.querySelector("[data-sort]");
    var v = el ? el.getAttribute("data-sort") : td.textContent.trim();
    var n = parseFloat(v);
    return isNaN(n) || !/^-?[\d.]/.test(v) ? v.toLowerCase() : n;
  }
  document.querySelectorAll("table.sortable").forEach(function (table) {
    var ths = table.querySelectorAll("thead th");
    ths.forEach(function (th, col) {
      var btn = th.querySelector("button");
      if (!btn) return;
      btn.addEventListener("click", function () {
        var dir = th.getAttribute("aria-sort") === "ascending" ? "descending" : "ascending";
        ths.forEach(function (o) { if (o.hasAttribute("aria-sort")) o.setAttribute("aria-sort", "none"); });
        th.setAttribute("aria-sort", dir);
        var body = table.tBodies[0];
        var rows = Array.prototype.slice.call(body.rows);
        rows.sort(function (a, b) {
          var x = cellValue(a.cells[col]), y = cellValue(b.cells[col]);
          var c = (typeof x === "number" && typeof y === "number") ? x - y : String(x).localeCompare(String(y), undefined, { numeric: true });
          return dir === "ascending" ? c : -c;
        });
        rows.forEach(function (r) { body.appendChild(r); });
      });
    });
  });

  /* ---------- filters ---------- */
  document.querySelectorAll("input[data-filter]").forEach(function (box) {
    var target = document.getElementById(box.getAttribute("data-filter"));
    if (!target) return;
    box.addEventListener("input", function () {
      var q = box.value.trim().toLowerCase();
      target.querySelectorAll("tbody tr, a.heat").forEach(function (row) {
        row.hidden = q && row.textContent.toLowerCase().indexOf(q) < 0;
      });
    });
  });
  var pills = document.querySelectorAll("[data-status-filter]");
  pills.forEach(function (pill) {
    pill.addEventListener("click", function () {
      var want = pill.getAttribute("data-status-filter");
      pills.forEach(function (p) { p.setAttribute("aria-pressed", p === pill ? "true" : "false"); });
      document.querySelectorAll(".claim[data-status]").forEach(function (c) {
        c.hidden = want && c.getAttribute("data-status") !== want;
      });
    });
  });
})();
