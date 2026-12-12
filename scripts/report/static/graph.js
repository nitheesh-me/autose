/* The correlation graph: cytoscape.js over window.GRAPH, showing the neighbourhood of one
 * node. The side panel lists the same links as buttons, so the graph can be walked by
 * keyboard and read by a screen reader. */
(function () {
  "use strict";
  var G = window.GRAPH;
  if (!G || !window.cytoscape) return;
  var root = document.body.getAttribute("data-root") || "";
  var nodes = {};
  var adj = {};
  G.nodes.forEach(function (n) {
    nodes[n[0]] = { id: n[0], type: n[1], label: n[2], href: n[3], status: n[4] };
    adj[n[0]] = [];
  });
  G.edges.forEach(function (e) {
    if (!adj[e[0]] || !adj[e[1]]) return;
    adj[e[0]].push([e[1], e[2], "out"]);
    adj[e[1]].push([e[0], e[2], "in"]);
  });
  var TYPE_LABEL = { dr: "Decision Record", claim: "Claim", theorem: "Theorem", "function": "Python function",
    mirror: "Lean mirror", test: "Differential test", issue: "Issue", pr: "Pull request" };

  function key(n) { return n.id.replace(/^[a-z]+:/, ""); }
  var byKey = {};
  var datalist = document.getElementById("g-names");
  var frag = document.createDocumentFragment();
  Object.keys(nodes).forEach(function (id) {
    var n = nodes[id];
    var k = n.type === "issue" || n.type === "pr" ? n.label : key(n);
    byKey[k.toLowerCase()] = id;
    byKey[id.toLowerCase()] = id;
    var o = document.createElement("option");
    o.value = k;
    frag.appendChild(o);
  });
  datalist.appendChild(frag);

  function css(name) { return getComputedStyle(document.documentElement).getPropertyValue(name).trim() || "#2552fc"; }
  function style() {
    var pen = css("--pen"), deep = css("--pen-deep"), go = css("--go"), red = css("--red"), text = css("--text"),
      text2 = css("--text-2"), sheet = css("--sheet"), pencil = css("--pencil"), call = css("--tok-call"),
      num = css("--tok-number");
    return [
      { selector: "node", style: { "label": "data(label)", "font-family": "IBM Plex Mono, monospace", "font-size": 10, "min-zoomed-font-size": 5,
        "color": text, "text-valign": "bottom", "text-margin-y": 3, "width": 16, "height": 16,
        "background-color": pen, "border-width": 1.5, "border-color": sheet, "text-wrap": "ellipsis", "text-max-width": 120 } },
      { selector: "node[type='dr']", style: { "shape": "round-rectangle", "width": 34, "height": 20, "background-color": pen,
        "label": "data(label)", "font-size": 10, "font-weight": "bold" } },
      { selector: "node[type='claim']", style: { "shape": "ellipse", "background-color": go } },
      { selector: "node[type='claim'][status='refuted']", style: { "background-color": red } },
      { selector: "node[type='claim'][status='unmodelled']", style: { "background-color": sheet, "border-color": pen, "border-style": "dashed", "border-width": 2 } },
      { selector: "node[type='claim'][status='out-of-scope']", style: { "background-color": pencil } },
      { selector: "node[type='theorem']", style: { "shape": "diamond", "background-color": go, "width": 16, "height": 16 } },
      { selector: "node[type='theorem'][status='refutes']", style: { "background-color": red } },
      { selector: "node[type='function']", style: { "shape": "rectangle", "background-color": text } },
      { selector: "node[type='mirror']", style: { "shape": "hexagon", "background-color": deep, "width": 16, "height": 16 } },
      { selector: "node[type='test']", style: { "shape": "triangle", "background-color": call } },
      { selector: "node[type='issue']", style: { "shape": "tag", "background-color": red, "width": 18, "height": 14 } },
      { selector: "node[type='issue'][status='closed']", style: { "background-color": go } },
      { selector: "node[type='pr']", style: { "shape": "vee", "background-color": num, "width": 16, "height": 16 } },
      { selector: "node.focus", style: { "border-color": red, "border-width": 3, "width": 26, "height": 26, "font-size": 11, "font-weight": "bold" } },
      { selector: "node:selected", style: { "border-color": pen, "border-width": 3 } },
      { selector: "edge", style: { "width": 1, "line-color": pencil, "curve-style": "bezier", "target-arrow-shape": "triangle",
        "target-arrow-color": pencil, "arrow-scale": 0.6, "opacity": 0.85 } },
      { selector: "edge[type='refutes']", style: { "line-color": red, "target-arrow-color": red } },
      { selector: "edge[type='mirrored by']", style: { "line-style": "dashed", "line-color": deep, "target-arrow-color": deep } },
      { selector: "edge[type='checks']", style: { "line-color": call, "target-arrow-color": call } },
      { selector: "edge[type='fixes'], edge[type='about']", style: { "line-color": num, "target-arrow-color": num, "line-style": "dotted" } },
      { selector: ".faded", style: { "opacity": 0.15 } },
      { selector: "node", style: { "text-outline-color": sheet, "text-outline-width": 2 } },
      { selector: "edge.hl", style: { "width": 2.5, "opacity": 1 } }
    ];
  }

  var cy = cytoscape({ container: document.getElementById("cy"), style: style(), wheelSensitivity: 0.25, minZoom: 0.1, maxZoom: 3 });
  document.addEventListener("vse-theme", function () { cy.style(style()); });

  function allowed() {
    var set = {};
    document.querySelectorAll(".types input[type=checkbox]").forEach(function (c) { set[c.value] = c.checked; });
    return set;
  }

  var LIMIT = 450;
  function neighbourhood(start, depth) {
    var ok = allowed();
    var dist = {};
    dist[start] = 0;
    var queue = [start];
    var truncated = false;
    while (queue.length) {
      var id = queue.shift();
      if (dist[id] >= depth) continue;
      var nb = adj[id] || [];
      for (var i = 0; i < nb.length; i++) {
        var other = nb[i][0];
        if (other in dist || !ok[nodes[other].type]) continue;
        if (Object.keys(dist).length >= LIMIT) { truncated = true; break; }
        dist[other] = dist[id] + 1;
        queue.push(other);
      }
    }
    return { dist: dist, truncated: truncated };
  }

  var side = document.getElementById("g-side");
  var focusId = null;

  function show(start, depth) {
    var hood = neighbourhood(start, depth);
    var ids = Object.keys(hood.dist);
    var elements = ids.map(function (id) {
      var n = nodes[id];
      return { group: "nodes", data: { id: id, label: n.label, type: n.type, status: n.status || "", d: hood.dist[id] } };
    });
    var inSet = {};
    ids.forEach(function (id) { inSet[id] = true; });
    G.edges.forEach(function (e, i) {
      if (inSet[e[0]] && inSet[e[1]]) elements.push({ group: "edges", data: { id: "e" + i, source: e[0], target: e[1], type: e[2] } });
    });
    cy.elements().remove();
    cy.add(elements);
    cy.getElementById(start).addClass("focus");
    var maxD = depth;
    cy.layout({ name: ids.length > 260 ? "concentric" : "cose", animate: false, nodeDimensionsIncludeLabels: true,
      concentric: function (n) { return maxD - n.data("d"); }, levelWidth: function () { return 1; },
      minNodeSpacing: 14, spacingFactor: 1.1, idealEdgeLength: function () { return 45; }, nodeRepulsion: function () { return 6000; },
      gravity: 0.6, numIter: 1500, componentSpacing: 40,
      randomize: false, fit: true, padding: 30 }).run();
    focusId = start;
    describe(start, hood.truncated, ids.length);
    if (history.replaceState) history.replaceState(null, "", "#focus=" + encodeURIComponent(start) + "&depth=" + depth);
  }

  function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]; }); }

  function describe(id, truncated, count) {
    var n = nodes[id];
    var groups = {};
    (adj[id] || []).forEach(function (x) {
      var o = nodes[x[0]];
      var g = TYPE_LABEL[o.type] || o.type;
      (groups[g] = groups[g] || []).push(o);
    });
    var href = n.href ? (/^https?:/.test(n.href) ? n.href : root + n.href) : "";
    var html = '<p class="lbl">' + esc(TYPE_LABEL[n.type] || n.type) + (n.status ? " · " + esc(n.status) : "") + "</p>" +
      "<h3><code>" + esc(key(n)) + "</code></h3>" +
      (href ? '<p><a href="' + esc(href) + '">Open ' + (/^https?:/.test(n.href) ? "on GitHub" : "its page") + "</a></p>" : "") +
      '<p class="small muted">' + count + " nodes shown" + (id === focusId ? "" : "") + "</p>" +
      (truncated ? '<p class="g-note">Only the first ' + LIMIT + " nodes are drawn: take fewer steps or hide a type.</p>" : "");
    Object.keys(groups).sort().forEach(function (g) {
      html += '<p class="lbl">' + esc(g) + " (" + groups[g].length + ")</p><ul>";
      groups[g].slice(0, 60).forEach(function (o) {
        html += '<li><button type="button" data-go="' + esc(o.id) + '">' + esc(o.type === "issue" || o.type === "pr" ? o.label : key(o)) + "</button></li>";
      });
      if (groups[g].length > 60) html += '<li class="muted small">and ' + (groups[g].length - 60) + " more</li>";
      html += "</ul>";
    });
    side.innerHTML = html;
  }

  side.addEventListener("click", function (ev) {
    var b = ev.target.closest && ev.target.closest("button[data-go]");
    if (!b) return;
    var id = b.getAttribute("data-go");
    document.getElementById("g-focus").value = key(nodes[id]);
    show(id, +document.getElementById("g-depth").value);
    side.querySelector("h3") && side.querySelector("h3").setAttribute("tabindex", "-1");
    side.querySelector("h3") && side.querySelector("h3").focus();
  });

  cy.on("tap", "node", function (ev) {
    var id = ev.target.id();
    cy.edges().removeClass("hl");
    ev.target.connectedEdges().addClass("hl");
    describe(id, false, cy.nodes().length);
  });
  cy.on("dbltap", "node", function (ev) {
    var id = ev.target.id();
    document.getElementById("g-focus").value = key(nodes[id]);
    show(id, +document.getElementById("g-depth").value);
  });

  function resolve(text) {
    var t = (text || "").trim().toLowerCase();
    if (!t) return null;
    if (byKey[t]) return byKey[t];
    var hit = Object.keys(byKey).filter(function (k) { return k.indexOf(t) >= 0; }).sort(function (a, b) { return a.length - b.length; })[0];
    return hit ? byKey[hit] : null;
  }

  document.getElementById("graph-form").addEventListener("submit", function (ev) {
    ev.preventDefault();
    var id = resolve(document.getElementById("g-focus").value);
    if (id) show(id, +document.getElementById("g-depth").value);
    else side.innerHTML = '<p class="g-note">No node matches that name.</p>';
  });
  document.getElementById("g-all-drs").addEventListener("click", function () {
    // every issue and PR with the claims they touch
    var ids = Object.keys(nodes).filter(function (id) { return nodes[id].type === "issue" || nodes[id].type === "pr"; });
    var dist = {};
    ids.forEach(function (id) { dist[id] = 0; (adj[id] || []).forEach(function (x) { if (!(x[0] in dist)) dist[x[0]] = 1; }); });
    var els = Object.keys(dist).map(function (id) { var n = nodes[id]; return { group: "nodes", data: { id: id, label: n.label, type: n.type, status: n.status || "", d: dist[id] } }; });
    G.edges.forEach(function (e, i) { if (e[0] in dist && e[1] in dist) els.push({ group: "edges", data: { id: "e" + i, source: e[0], target: e[1], type: e[2] } }); });
    cy.elements().remove(); cy.add(els);
    cy.layout({ name: "cose", animate: false, nodeDimensionsIncludeLabels: true, fit: true, padding: 30 }).run();
    side.innerHTML = '<p class="lbl">Issues and PRs</p><p>' + ids.length + " issues and PRs, and the claims and other nodes they link to. Select a node for its links.</p>";
  });
  document.querySelectorAll(".types input").forEach(function (c) {
    c.addEventListener("change", function () { if (focusId) show(focusId, +document.getElementById("g-depth").value); });
  });

  // start from the URL (#focus=dr:DR-024&depth=2) or the DR with the most links
  var params = {};
  location.hash.replace(/^#/, "").split("&").forEach(function (kv) { var p = kv.split("="); if (p[0]) params[p[0]] = decodeURIComponent(p[1] || ""); });
  var start = params.focus && nodes[params.focus] ? params.focus : null;
  if (!start) {
    var best = null, bestN = -1;
    Object.keys(nodes).forEach(function (id) { if (nodes[id].type === "dr" && adj[id].length > bestN) { best = id; bestN = adj[id].length; } });
    start = best;
  }
  if (params.depth) document.getElementById("g-depth").value = params.depth;
  if (start) { document.getElementById("g-focus").value = key(nodes[start]); show(start, +document.getElementById("g-depth").value); }
})();
