/* Settings: providers, API keys, and which model a session uses (DR-036).
 *
 * Pure renderers over the `/api/providers` payload, like inspector.js: they
 * return markup, and `app.js` owns the requests and the event handling. A key
 * is only ever typed into a password field and sent to the server; what comes
 * back, and what is drawn here, is its masked tail.
 */

/* Where to get a key, per hosted provider. Plain text, not a link: the page
 * itself reaches nothing on the network (DR-029). */
const KEY_SOURCES = {};

/* Providers the dashboard does not offer. The free edition runs on a model
 * on this machine or on a server you point it at; a paid cloud is not one. */
const HIDDEN_PROVIDERS = new Set(["ollama-cloud"]);

function shownProviders(payload) {
  return ((payload && payload.providers) || []).filter(
    (connection) =>
      !HIDDEN_PROVIDERS.has(connection.provider) &&
      // A shared server with no address yet (the campus one, until the
      // university gives it one) has nothing to show.
      (connection.base_url || connection.provider === "openai-compatible")
  );
}

function providerTitle(name) {
  const titles = {
    ollama: "Ollama",
    "ollama-cloud": "Ollama Cloud",
    "lm-studio": "LM Studio",
    vllm: "vLLM",
    "llama-cpp": "llama.cpp",
    "openai-compatible": "OpenAI-compatible",
  };
  return titles[name] || humanize(name);
}

function connectionState(connection) {
  if (connection.requires_api_key && !connection.has_key) {
    return { tone: "idle", text: "needs a key" };
  }
  if (!connection.reachable) {
    // A local runtime that is not running is a fact about this machine, not
    // a fault; a hosted one that does not answer is worth flagging.
    return connection.is_local ? { tone: "idle", text: "not running here" } : { tone: "bad", text: "not reachable" };
  }
  if (!connection.models.length) return { tone: "work", text: "running, no models" };
  return { tone: "good", text: `${connection.models.length} model${connection.models.length === 1 ? "" : "s"}` };
}

function settingsMarkup(payload, current) {
  if (!payload) return `<p class="panel-note">Looking for providers…</p>`;
  const fallback = payload.default || {};
  const defaultLine = fallback.model
    ? `New sessions start on <strong>${escapeHtml(fallback.model)}</strong> via ${escapeHtml(providerTitle(fallback.provider))}.`
    : "No default saved: new sessions use whatever AutoSE finds running on this machine.";
  // What can be used first: the one in use, then working ones, then ones a
  // key would unlock, then runtimes that are simply not running here.
  const rank = (connection) =>
    current && connection.provider === current.provider
      ? 0
      : connection.usable
        ? 1
        : connection.requires_api_key && !connection.has_key
          ? 2
          : 3;
  const ordered = [...shownProviders(payload)].sort((a, b) => rank(a) - rank(b));
  // Usable and key-waiting providers get a card; local runtimes that are not
  // running here are one line each, since there is nothing to do with them.
  const off = ordered.filter((connection) => rank(connection) === 3 && connection.is_local);
  const cards = ordered
    .filter((connection) => !off.includes(connection))
    .map((connection) => providerCardMarkup(connection, current))
    .join("");
  const offRows = off
    .map(
      (connection) =>
        `<div class="provider-off"><span class="provider-name">${escapeHtml(providerTitle(connection.provider))}</span>` +
        `<span class="provider-url mono">${escapeHtml(connection.base_url || "")}</span>` +
        `<span class="provider-state tone-idle">not running here</span></div>`
    )
    .join("");
  return (
    `<p class="panel-note">${defaultLine}</p>` +
    `<div class="provider-list">${cards}</div>` +
    (offRows ? `<div class="provider-off-list"><span class="lbl">Not running on this machine</span>${offRows}</div>` : "")
  );
}

function providerCardMarkup(connection, current) {
  const name = connection.provider;
  const state = connectionState(connection);
  const inUse = current && current.provider === name;
  const serverRow =
    name === "openai-compatible"
      ? `<div class="server-row">` +
        `<input type="text" spellcheck="false" placeholder="Server address, e.g. 10.0.0.5:8000/v1" aria-label="Server address" value="${escapeHtml(connection.base_url || "")}" data-url-input />` +
        `<input type="password" autocomplete="off" spellcheck="false" placeholder="${connection.has_key ? `Key ${escapeHtml(connection.masked_key)} ${connection.key_source && connection.key_source !== "stored" ? `from ${escapeHtml(connection.key_source)}` : "saved"}` : "Key (optional)"}" aria-label="API key, optional" data-key-input />` +
        `<button type="button" class="primary-button small" data-provider-action="connect" data-provider="${escapeHtml(name)}">Connect</button>` +
        `</div>`
      : "";
  const keyRow =
    name !== "openai-compatible" && (connection.requires_api_key || connection.has_key)
      ? `<div class="provider-key">` +
        (connection.has_key
          ? `<span class="key-chip">key ${escapeHtml(connection.masked_key)}${connection.key_source && connection.key_source !== "stored" ? ` · from ${escapeHtml(connection.key_source)}` : ""}</span>`
          : `<span class="key-chip missing">no key</span>`) +
        `<input type="password" autocomplete="off" spellcheck="false" placeholder="${connection.has_key ? "Replace key" : "Paste API key"}" data-key-input="${escapeHtml(name)}" />` +
        `<button type="button" class="ghost-button small" data-provider-action="save_key" data-provider="${escapeHtml(name)}">Save key</button>` +
        (connection.has_key && connection.key_source === "stored"
          ? `<button type="button" class="ghost-button small" data-provider-action="delete_key" data-provider="${escapeHtml(name)}">Remove</button>`
          : "") +
        // A saved key that is not the one in use (#183): say so, and keep it removable.
        (connection.saved_key
          ? `<div class="provider-saved-key"><span class="provider-hint">${
              connection.saved_is_shown
                ? "The same key is also saved in the credentials file."
                : `A saved key ${escapeHtml(connection.saved_key)} is not in use: ${
                    connection.key_source === "environment" ? "AUTOSE_API_KEY overrides it" : "the key above is used instead"
                  }.`
            }</span>` +
            `<button type="button" class="ghost-button small" data-provider-action="delete_key" data-provider="${escapeHtml(name)}">Remove</button></div>`
          : "") +
        (KEY_SOURCES[name] ? `<div class="provider-hint">Create a key at <span class="mono">${escapeHtml(KEY_SOURCES[name])}</span></div>` : "") +
        `</div>`
      : "";
  const models = connection.models || [];
  const modelRow = models.length
    ? `<div class="provider-models">` +
      `<select data-model-input="${escapeHtml(name)}">` +
      models
        .map(
          (model) =>
            `<option value="${escapeHtml(model.name)}"${inUse && current.model === model.name ? " selected" : ""}>${escapeHtml(model.name)}${model.parameter_size ? ` · ${escapeHtml(model.parameter_size)}` : ""}${model.supports_tools === false ? " · no tools" : ""}</option>`
        )
        .join("") +
      `</select>` +
      `<button type="button" class="primary-button small" data-provider-action="use" data-provider="${escapeHtml(name)}">Use in this session</button>` +
      `<button type="button" class="ghost-button small" data-provider-action="set_default" data-provider="${escapeHtml(name)}">Make default</button>` +
      `</div>`
    : "";
  return (
    `<div class="provider-card${inUse ? " in-use" : ""}">` +
    `<div class="provider-head"><span class="provider-name">${escapeHtml(providerTitle(name))}</span>` +
    `<span class="provider-kind">${connection.is_local ? "on this machine" : "hosted"}</span>` +
    (inUse ? `<span class="choice-tag now">in use</span>` : "") +
    `<span class="provider-state tone-${state.tone}">${escapeHtml(state.text)}</span></div>` +
    `<div class="provider-desc">${escapeHtml(name === "openai-compatible" ? "A model served on another machine (vLLM, LM Studio, Jan …). Your requests and the files AutoSE reads go to that server." : connection.description || "")}</div>` +
    (serverRow || `<div class="provider-url mono">${escapeHtml(connection.base_url || "")}</div>`) +
    // A local runtime's connection-refused error says nothing the state does not.
    (connection.error &&
    !(connection.is_local && !connection.reachable) &&
    !(connection.requires_api_key && !connection.has_key)
      ? `<div class="provider-error">${escapeHtml(connection.error)}</div>`
      : "") +
    keyRow +
    modelRow +
    `</div>`
  );
}

/* The header picker: every usable provider's models, grouped (DR-036). The
 * value carries both halves, because a model name alone is ambiguous across
 * providers. */
function modelPickerMarkup(payload, current) {
  const groups = shownProviders(payload).filter((connection) => connection.models.length);
  if (!groups.length) {
    return current && current.model
      ? `<option value="${escapeHtml(`${current.provider}|${current.model}`)}" selected>${escapeHtml(current.model)}</option>`
      : `<option value="">no models</option>`;
  }
  return groups
    .map(
      (connection) =>
        `<optgroup label="${escapeHtml(providerTitle(connection.provider))}">` +
        connection.models
          .map((model) => {
            const value = `${connection.provider}|${model.name}`;
            const selected = current && current.provider === connection.provider && current.model === model.name;
            return `<option value="${escapeHtml(value)}"${selected ? " selected" : ""}>${escapeHtml(model.name)}</option>`;
          })
          .join("") +
        `</optgroup>`
    )
    .join("");
}

/* Every setting in the config file's `settings:` section, and every prompt
 * (DR-021), drawn from `/api/settings`. The server says what each setting does,
 * its default, its bounds and which file set it; nothing here knows a setting
 * by name. A change is saved to your own config file. */

function settingLabel(key) {
  return key.split(".").slice(1).join(".").replace(/_/g, " ");
}

function settingSourceMarkup(item) {
  if (item.source === "workspace") return `<span class="setting-source workspace">this workspace's file</span>`;
  if (item.source === "yours") return `<span class="setting-source yours">your file</span>`;
  return `<span class="setting-source">default</span>`;
}

function settingInputMarkup(item, locked) {
  const id = `setting-${item.key.replace(/[^a-z0-9]/gi, "-")}`;
  const shared = `id="${id}" data-setting-input="${escapeHtml(item.key)}" aria-label="${escapeHtml(item.key)}"${locked ? " disabled" : ""}`;
  if (item.kind === "str") {
    return `<input type="text" spellcheck="false" ${shared} value="${escapeHtml(String(item.value))}" />`;
  }
  const step = item.kind === "int" ? "1" : "any";
  const bounds = `min="${item.minimum}"${item.maximum !== null ? ` max="${item.maximum}"` : ""}`;
  return `<input type="number" step="${step}" ${bounds} ${shared} value="${escapeHtml(String(item.value))}" />`;
}

function settingRowMarkup(item, locked) {
  const changed = item.source !== "default";
  return (
    `<div class="setting-row" data-setting-row="${escapeHtml(item.key)}">` +
    `<div class="setting-text"><span class="setting-name mono">${escapeHtml(settingLabel(item.key))}</span>` +
    `<span class="setting-help">${escapeHtml(item.help.charAt(0).toUpperCase() + item.help.slice(1))}. Default ${escapeHtml(String(item.default))}.` +
    `${item.workspace ? "" : " Only your own config file can set it."}</span></div>` +
    settingInputMarkup(item, locked || item.source === "workspace") +
    settingSourceMarkup(item) +
    (changed && item.source === "yours" && !locked
      ? `<button type="button" class="ghost-button small" data-setting-reset="${escapeHtml(item.key)}">Reset</button>`
      : `<span></span>`) +
    `</div>`
  );
}

function promptMarkup(prompt, locked) {
  return (
    `<details class="setting-prompt" data-prompt="${escapeHtml(prompt.name)}">` +
    `<summary><span class="setting-name mono">${escapeHtml(prompt.name)}</span>` +
    `<span class="setting-source${prompt.changed ? " yours" : ""}">${prompt.changed ? "changed" : "built in"}</span></summary>` +
    `<textarea rows="12" spellcheck="false" data-prompt-input="${escapeHtml(prompt.name)}"${locked ? " disabled" : ""}>${escapeHtml(prompt.value)}</textarea>` +
    `<div class="setting-prompt-actions">` +
    (locked ? "" : `<button type="button" class="primary-button small" data-prompt-save="${escapeHtml(prompt.name)}">Save</button>`) +
    (prompt.changed && !locked
      ? `<button type="button" class="ghost-button small" data-prompt-reset="${escapeHtml(prompt.name)}">Use the built-in prompt</button>`
      : "") +
    `</div></details>`
  );
}

function allSettingsMarkup(view, filter) {
  if (!view) return `<p class="panel-note">Reading settings…</p>`;
  const locked = Boolean(view.refused);
  const words = (filter || "").trim().toLowerCase();
  const matches = (item) =>
    !words || item.key.toLowerCase().includes(words) || item.help.toLowerCase().includes(words);
  const groups = view.groups
    .map((group) => {
      const items = group.settings.filter(matches);
      if (!items.length) return "";
      const changed = items.filter((item) => item.source !== "default").length;
      return (
        `<details class="setting-group"${words ? " open" : ""}>` +
        `<summary>${escapeHtml(group.title)}<span class="setting-count">${items.length}` +
        `${changed ? ` · ${changed} changed` : ""}</span></summary>` +
        items.map((item) => settingRowMarkup(item, locked)).join("") +
        `</details>`
      );
    })
    .join("");
  const prompts = view.prompts.filter((prompt) => !words || prompt.name.includes(words));
  return (
    (locked
      ? `<p class="panel-note">${escapeHtml(view.refused)}</p>`
      : `<p class="panel-note">Saved to <span class="mono">${escapeHtml(view.file)}</span>. ` +
        `A change applies to what starts after it; a prompt, to sessions opened after it.</p>`) +
    (groups || `<p class="panel-note">No setting matches.</p>`) +
    (prompts.length
      ? `<details class="setting-group"${words ? " open" : ""}><summary>Prompts<span class="setting-count">${prompts.length}</span></summary>` +
        prompts.map((prompt) => promptMarkup(prompt, locked)).join("") +
        `</details>`
      : "")
  );
}
