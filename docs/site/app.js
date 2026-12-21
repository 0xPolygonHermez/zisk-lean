// The website of the ZisK verification. Everything it shows about the code comes from
// `data/decls.json`, which `Extract.lean` writes from the built Lean libraries; the prose comes
// from `pages/*.md`. In the prose, `[[Name]]` links a declaration, and a line `{{directive args}}`
// inserts a component: `decl`, `list`, `graph`, `trust`, `differences`, `stats` or `longest`.
'use strict';

// Where the source is browsable.
const SOURCE_URL = 'https://github.com/0xPolygonHermez/zisk-lean/blob/main';
const MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern=';

const PAGES = [
  { id: 'overview', title: 'Overview', group: 'Start Here' },
  { id: 'statement', title: 'The Statement, Unfolded', group: 'Start Here' },
  { id: 'framework', title: 'The Framework', group: 'How It is Proved' },
  { id: 'system', title: 'The ZisK System', group: 'How It is Proved' },
  { id: 'arguments', title: 'Arguments on Lists', group: 'How It is Proved' },
  { id: 'memory', title: 'Memory', group: 'How It is Proved' },
  { id: 'run', title: 'From Rows to a Run', group: 'How It is Proved' },
  { id: 'scope', title: 'Scope and Deviations', group: 'Status' },
  { id: 'explorer', title: 'Explorer', group: 'Reference' },
];

const $ = (sel, root = document) => root.querySelector(sel);
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

const DB = { decls: [], modules: [], byName: new Map(), usedBy: new Map(), byModule: new Map(), modByName: new Map() };

// A declaration's name without the library's namespace; a tactic's, the atom it is written with.
function shortName(n) {
  const d = DB.byName.get(n);
  if (d && d.label) return d.label;
  return n.replace(/^(PilLean|Zisk)\./, '');
}

function moduleFile(m) {
  return m.replace(/\./g, '/') + '.lean';
}

function sourceHref(d) {
  return SOURCE_URL ? `${SOURCE_URL}/${moduleFile(d.module)}#L${d.line}-L${d.endLine}` : '';
}

// ---------------------------------------------------------------------------------------------
// Loading

async function loadData() {
  const res = await fetch('data/decls.json', { cache: 'no-cache' });
  if (!res.ok) throw new Error('data/decls.json is missing: run the extractor (see docs/site/README.md).');
  const data = await res.json();
  DB.decls = data.decls;
  DB.modules = data.modules;
  for (const m of DB.modules) {
    DB.modByName.set(m.name, m);
    DB.byModule.set(m.name, []);
  }
  for (const d of DB.decls) {
    d.lemma = d.kind === 'theorem' && /^(@\[[^\]]*\]\s*)*((private|protected)\s+)*lemma\b/.test(d.header);
    DB.byName.set(d.name, d);
    DB.byModule.get(d.module)?.push(d);
  }
  // the namespaces each module declares things in, innermost first
  DB.modNs = new Map();
  for (const [m, ds] of DB.byModule) {
    const ns = new Set();
    for (const d of ds) {
      const parts = d.name.split('.');
      for (let k = parts.length - 1; k >= 1; k--) ns.add(parts.slice(0, k).join('.'));
    }
    DB.modNs.set(m, [...ns].sort((a, b) => b.split('.').length - a.split('.').length));
  }
  for (const d of DB.decls) {
    for (const u of d.uses) {
      if (u === d.name || !DB.byName.has(u)) continue;
      if (!DB.usedBy.has(u)) DB.usedBy.set(u, []);
      DB.usedBy.get(u).push(d.name);
    }
  }
}

// A name as the prose writes it: a full name, or the end of exactly one full name.
function resolveRef(text) {
  const t = text.trim();
  if (DB.byName.has(t)) return t;
  let found = null;
  for (const n of DB.byName.keys()) {
    if (n.endsWith('.' + t)) {
      if (found) return null;
      found = n;
    }
  }
  return found;
}

// ---------------------------------------------------------------------------------------------
// Lean code

const KEYWORDS = new Set(['theorem', 'lemma', 'def', 'abbrev', 'structure', 'inductive', 'class',
  'instance', 'where', 'extends', 'fun', 'λ', 'let', 'in', 'have', 'show', 'from', 'by', 'at',
  'with', 'match', 'if', 'then', 'else', 'do', 'return', 'for', 'mut', 'calc', 'open', 'namespace',
  'end', 'section', 'variable', 'private', 'protected', 'noncomputable', 'partial', 'deriving',
  'Type', 'Prop', 'Sort', 'omit', 'set_option', 'decreasing_by', 'termination_by']);
const SYMBOLS = new Set(['∀', '∃', '→', '↔', '∧', '∨', '¬', ':=', '|', '⟨', '⟩', '←', '↦', '∘', '∑', '∈', '∉']);
const ID = String.raw`[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{N}_'!?]*)*`;
// An attribute, `@[simp]` or `@[simp, norm_cast]`, is one token.
const TOKEN_RE = new RegExp(String.raw`(\/-[\s\S]*?-\/)|(--[^\n]*)|("(?:[^"\\]|\\.)*")|(@\[[^\]\n]*\])|(\b0x[0-9a-fA-F]+\b|\b\d+\b)|(${ID})|(:=|[\s\S])`, 'gu');

// The declaration an identifier in the code of `ctx` names: one it refers to, or one in its
// namespaces.
function resolveIdent(tok, ctx) {
  const refs = ctx ? [...ctx.uses, ...ctx.typeRefs, ...(ctx.ctors || [])] : [];
  const parts = tok.split('.');
  for (let k = 0; k < parts.length; k++) {
    const suf = parts.slice(k).join('.');
    let ext = null;
    for (const c of refs) {
      if (c === suf || c.endsWith('.' + suf)) {
        const d = DB.byName.get(c);
        // a bare name that only matches a field is a local variable, like `publics`
        if (d && parts.length === 1 && c !== suf && d.kind === 'field') continue;
        if (d) return { name: c, ours: true };
        ext = ext || c;
      }
    }
    if (ext) return { name: ext, ours: false };
    if (k === 0 && ctx) {
      const ns = ctx.name.split('.');
      for (let i = ns.length - 1; i >= 1; i--) {
        const cand = ns.slice(0, i).join('.') + '.' + suf;
        if (DB.byName.has(cand)) return { name: cand, ours: true };
      }
    }
  }
  return null;
}

// A link for the identifier `tok`, or nothing if it names no declaration.
function identLink(tok, ctx) {
  const r = ctx && resolveIdent(tok, ctx);
  if (r && r.ours && r.name !== ctx.name) return `<a class="tk-id" data-decl="${esc(r.name)}" title="${esc(r.name)}">${esc(tok)}</a>`;
  if (r && !r.ours) return `<a class="tk-ext" href="${MATHLIB_DOCS}${encodeURIComponent(r.name)}#doc" target="_blank" rel="noopener" title="${esc(r.name)} (Lean or Mathlib)">${esc(tok)}</a>`;
  return null;
}

// A dotted identifier the whole of which names nothing, like `air.rowTerms.map`: from left to
// right, the longest run of parts that names a declaration is linked, and the rest is left as is.
function dottedLinks(tok, ctx) {
  const parts = tok.split('.');
  const out = [];
  for (let k = 0; k < parts.length;) {
    let j = parts.length;
    let link = null;
    for (; j > k; j--) {
      link = identLink(parts.slice(k, j).join('.'), ctx);
      if (link) break;
    }
    if (link) { out.push(link); k = j; } else { out.push(esc(parts[k])); k++; }
  }
  return out.join('.');
}

// A comment or docstring, its code spans (`a`) set apart as Lean's editor shows them.
function commentHtml(text) {
  return text.split(/(`[^`\n]+`)/).map((part) => part.startsWith('`') && part.length > 1
    ? `<span class="tk-cm-code">${esc(part)}</span>` : esc(part)).join('');
}

function highlight(code, ctx) {
  let out = '';
  for (const m of code.matchAll(TOKEN_RE)) {
    const [tok, bc, lc, str, attr, num, id] = m;
    if (bc || lc) out += `<span class="tk-cm">${commentHtml(tok)}</span>`;
    else if (str) out += `<span class="tk-str">${esc(tok)}</span>`;
    // as Lean's editor shows it: the brackets as a keyword, the attributes inside as text
    else if (attr) out += `<span class="tk-kw">@[</span>${esc(tok.slice(2, -1))}<span class="tk-kw">]</span>`;
    else if (num) out += `<span class="tk-num">${esc(tok)}</span>`;
    else if (id) {
      if (KEYWORDS.has(tok)) { out += `<span class="tk-kw">${esc(tok)}</span>`; continue; }
      out += identLink(tok, ctx) || (tok.includes('.') ? dottedLinks(tok, ctx) : esc(tok));
    } else if (SYMBOLS.has(tok)) out += `<span class="tk-kw">${esc(tok)}</span>`;
    else out += esc(tok);
  }
  return out;
}

// PIL, as the docstrings quote it, colored as the pil2 VS Code extension colors it: keywords,
// declarations of columns and values, identifiers, numbers and comments.
const PIL_KEYWORDS = new Set(['airtemplate', 'airgroup', 'air', 'const', 'expr', 'int', 'fe',
  'string', 'for', 'in', 'if', 'else', 'while', 'switch', 'case', 'default', 'break', 'continue',
  'return', 'function', 'use', 'include', 'require', 'container', 'alias', 'private', 'on', 'final']);
const PIL_DECLS = new Set(['col', 'witness', 'fixed', 'cached', 'public', 'proofval', 'airval',
  'challenge']);
const PIL_RE = /(\/\*[\s\S]*?\*\/)|(\/\/[^\n]*)|("(?:[^"\\]|\\.)*")|(\b0x[0-9a-fA-F_]+\b|\b\d[\d_]*\b)|([A-Za-z_]\w*)|([\s\S])/g;

function highlightPil(code) {
  let out = '';
  for (const m of code.matchAll(PIL_RE)) {
    const [tok, bc, lc, str, num, id] = m;
    const cls = bc || lc ? 'pil-cm' : str ? 'tk-str' : num ? 'pil-num' : !id ? null :
      PIL_KEYWORDS.has(tok) ? 'tk-kw' : PIL_DECLS.has(tok) ? 'pil-decl' : 'pil-id';
    out += cls ? `<span class="${cls}">${esc(tok)}</span>` : esc(tok);
  }
  return out;
}

// ---------------------------------------------------------------------------------------------
// Markdown

function md(text) {
  return window.marked ? window.marked.parse(text) : `<pre>${esc(text)}</pre>`;
}

// The namespaces a docstring is written in, innermost first: those of its declaration, then those
// of the declarations of its module.
function docNamespaces(module, name) {
  const own = name ? name.split('.').slice(0, -1).map((_, k, a) => a.slice(0, a.length - k).join('.')) : [];
  return [...own, ...(DB.modNs.get(module) || [])];
}

// What a code span of a docstring names: a declaration, by its full name, in one of the
// docstring's namespaces, or, for a name with a dot or at least six letters, by the end of exactly
// one full name; or a module. Short names like `r` or `na` are only looked up in the docstring's
// own namespaces, where they are columns of its AIR.
function docTarget(text, namespaces, self) {
  if (!/^[\p{L}_][\p{L}\p{N}_'!?.₀-₉]*$/u.test(text)) return null;
  const pick = (n) => (n && n !== self ? { decl: n } : null);
  if (DB.byName.has(text)) return pick(text);
  if (DB.modByName.has(text)) return { module: text };
  for (const ns of namespaces) if (DB.byName.has(`${ns}.${text}`)) return pick(`${ns}.${text}`);
  if (text.includes('.') || text.length >= 6) {
    const n = resolveRef(text);
    if (n && DB.byName.get(n).kind !== 'field') return pick(n);
  }
  return null;
}

// A code block of a docstring: a block tagged `pil` is highlighted, any other is left as it is.
function docBlock(html) {
  const unesc = (s) => s.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&#39;/g, "'")
    .replace(/&quot;/g, '"').replace(/&amp;/g, '&');
  return html.replace(/^<pre><code(?: class="language-(\w+)")?>([\s\S]*?)<\/code><\/pre>$/, (whole, lang, body) => {
    const code = unesc(body);
    return lang === 'pil' ? `<pre class="pil"><code>${highlightPil(code)}</code></pre>` : whole;
  });
}

// A docstring as HTML, its code spans linked to what they name, and its PIL highlighted.
function docMd(text, module, name) {
  const namespaces = docNamespaces(module, name);
  const unesc = (s) => s.replace(/&#39;/g, "'").replace(/&quot;/g, '"').replace(/&amp;/g, '&');
  return md(text).split(/(<pre[\s\S]*?<\/pre>)/).map((part) => part.startsWith('<pre') ? docBlock(part) :
    part.replace(/<code>([^<]+)<\/code>/g, (whole, code) => {
      const t = docTarget(unesc(code), namespaces, name);
      if (!t) return whole;
      if (t.module) return `<a class="code-ref" data-module="${esc(t.module)}" title="${esc(t.module)}">${whole}</a>`;
      return `<a class="code-ref" data-decl="${esc(t.decl)}" title="${esc(t.decl)}">${whole}</a>`;
    })).join('');
}

function refLink(name, label) {
  const d = DB.byName.get(name);
  const title = d ? d.name : 'not found';
  return `<a class="ref" data-decl="${esc(name)}" title="${esc(title)}">${esc(label ?? shortName(name))}</a>`;
}

// Turns `[[Name]]`, `[[Name|label]]` and directive lines into HTML before Markdown.
function preprocess(text) {
  return text
    .replace(/^\{\{(\w+)([^}]*)\}\}[ \t]*$/gm, (_, dir, arg) =>
      `\n<div class="dir" data-dir="${dir}" data-arg="${esc(arg.trim())}"></div>\n`)
    .replace(/\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g, (_, name, label) => {
      // `[[PilLean/IR/Expr.lean]]` opens a module, proofs hidden
      if (name.trim().endsWith('.lean')) {
        const m = name.trim().replace(/\.lean$/, '').replace(/\//g, '.');
        if (!DB.modByName.has(m)) return `<a class="ref broken" title="no such module">${esc(label || name)}</a>`;
        return `<a class="ref mod" data-module="${esc(m)}" data-spec="1" title="Read ${esc(m)}, proofs hidden">${esc(label || name.trim())}</a>`;
      }
      const n = resolveRef(name);
      if (!n) return `<a class="ref broken" title="not found">${esc(label || name)}</a>`;
      return refLink(n, label || name.trim());
    });
}

// ---------------------------------------------------------------------------------------------
// Declaration cards

function kindLabel(k) {
  return k === 'def' ? 'def' : k;
}

// The label of a declaration. Lean records a `lemma` as a theorem; its source tells them apart.
function kindBadge(d) {
  const k = d.lemma ? 'lemma' : d.kind;
  return `<span class="kind ${esc(k)}">${esc(kindLabel(k))}</span>`;
}

function declCard(name, opts = {}) {
  const d = DB.byName.get(name);
  const el = document.createElement('div');
  el.className = 'decl';
  if (!d) {
    el.innerHTML = `<div class="decl-head"><span class="kind">missing</span><span class="decl-name">${esc(name)}</span></div><div class="decl-doc"><p>This declaration is not in the extracted data.</p></div>`;
    return el;
  }
  const views = [['written', 'As written']];
  if (d.type && d.kind !== 'field') views.push(['printed', 'Full statement']);
  if (d.source && d.source.trim() !== d.header.trim()) views.push(['source', d.kind === 'theorem' ? 'Proof' : 'Source']);
  const used = DB.usedBy.get(d.name) || [];
  const uses = d.uses.filter((u) => u !== d.name && DB.byName.has(u));
  const href = sourceHref(d);
  el.innerHTML = `
    <div class="decl-head">
      ${kindBadge(d)}
      <a class="decl-name" data-decl="${esc(d.name)}">${esc(shortName(d.name))}</a>
      <span class="decl-where" title="${esc(moduleFile(d.module))}">${esc(d.module)} · ${d.line}</span>
    </div>
    ${d.doc ? `<div class="decl-doc">${docMd(d.doc, d.module, d.name)}</div>` : '<div class="decl-doc muted"><p>No docstring.</p></div>'}
    <pre class="decl-code"></pre>
    <div class="decl-tabs">
      ${views.map(([v, l]) => `<button type="button" data-view="${v}">${l}</button>`).join('')}
      <button type="button" data-panel="uses">Uses ${uses.length}</button>
      <button type="button" data-panel="usedby">Used by ${used.length}</button>
      ${href ? `<a class="src-link" href="${esc(href)}" target="_blank" rel="noopener">Source ↗</a>` : ''}
    </div>
    <div class="decl-panel" hidden></div>`;
  const pre = $('.decl-code', el);
  const panel = $('.decl-panel', el);
  const show = (v) => {
    const text = v === 'printed' ? `${shortName(d.name)} :\n  ${d.type.replace(/\n/g, '\n  ')}` : v === 'source' ? d.source : d.header;
    pre.innerHTML = highlight(text, d);
    for (const b of el.querySelectorAll('[data-view]')) b.classList.toggle('on', b.dataset.view === v);
  };
  show(opts.view || 'written');
  if (opts.maxHeight) pre.style.maxHeight = opts.maxHeight;
  el.addEventListener('click', (e) => {
    const vb = e.target.closest('[data-view]');
    if (vb) { show(vb.dataset.view); return; }
    const pb = e.target.closest('[data-panel]');
    if (!pb) return;
    const which = pb.dataset.panel;
    const on = pb.classList.contains('on');
    for (const b of el.querySelectorAll('[data-panel]')) b.classList.remove('on');
    if (on) { panel.hidden = true; return; }
    pb.classList.add('on');
    const list = which === 'uses' ? uses : used;
    panel.innerHTML = list.length
      ? `<div class="chips">${list.slice().sort().map((n) => refLink(n)).join('')}</div>`
      : `<span class="muted">${which === 'uses' ? 'It uses no other declaration of this repository.' : 'No other declaration of this repository uses it.'}</span>`;
    panel.hidden = false;
  });
  return el;
}

// ---------------------------------------------------------------------------------------------
// The drawer

const drawerHistory = [];

function openDrawer(name, push = true) {
  const drawer = $('#drawer');
  if (push && drawer.dataset.current && drawer.dataset.current !== name) drawerHistory.push(drawer.dataset.current);
  drawer.dataset.current = name;
  const d = DB.byName.get(name);
  drawer.innerHTML = `
    <div class="drawer-bar">
      <button type="button" data-act="back" title="${drawerHistory.length ? `Back to ${esc(shortName(drawerHistory[drawerHistory.length - 1]))}` : 'Back to the page'}">← Back</button>
      <span class="spacer"></span>
      ${d ? '<button type="button" data-act="module">Open its module</button>' : ''}
      <button type="button" data-act="close" aria-label="Close">Close</button>
    </div>`;
  drawer.appendChild(declCard(name, { view: 'written' }));
  drawer.hidden = false;
  drawer.scrollTop = 0;
}

// Back to the declaration opened before this one, or to the page if this is the first.
function drawerBack() {
  if (drawerHistory.length) openDrawer(drawerHistory.pop(), false);
  else closeDrawer();
}

function closeDrawer() {
  const drawer = $('#drawer');
  drawer.hidden = true;
  drawer.dataset.current = '';
  drawerHistory.length = 0;
}

// ---------------------------------------------------------------------------------------------
// Directives

// What a reader must read to believe a statement: the definitions reachable from `seeds`, through
// definitions only. Theorems are checked by Lean, and the channels and specs of
// `PilLean.Security` and the arguments of `PilLean.Arguments` are proof devices, so neither needs
// reading.
function trustClosure(seeds) {
  const seen = new Set();
  const stack = [...seeds];
  while (stack.length) {
    const n = stack.pop();
    if (seen.has(n)) continue;
    const d = DB.byName.get(n);
    if (!d || d.kind === 'theorem') continue;
    if (d.module.startsWith('PilLean.Security') || d.module.startsWith('PilLean.Arguments')) continue;
    seen.add(n);
    for (const u of d.uses) stack.push(u);
  }
  return [...seen].map((n) => DB.byName.get(n));
}

function linesOf(ds) {
  return ds.reduce((s, d) => s + (d.endLine - d.line + 1), 0);
}

function renderTrust(el, args) {
  const seeds = args.map(resolveRef).filter(Boolean);
  const ds = trustClosure(seeds).filter((d) => d.kind !== 'field' && d.kind !== 'constructor');
  const groups = new Map();
  for (const d of ds) {
    if (!groups.has(d.module)) groups.set(d.module, []);
    groups.get(d.module).push(d);
  }
  const mods = [...groups.keys()].sort((a, b) => groups.get(b).length - groups.get(a).length);
  el.innerHTML = `
    <div class="stat-row">
      <div class="stat"><b>${ds.length}</b><span>definitions to read</span></div>
      <div class="stat"><b>${linesOf(ds).toLocaleString('en')}</b><span>lines of them</span></div>
      <div class="stat"><b>${mods.length}</b><span>modules they sit in</span></div>
    </div>
    ${mods.map((m) => {
      const g = groups.get(m).sort((a, b) => a.line - b.line);
      return `<details class="group-list"><summary><span class="mono">${esc(m)}</span><span class="count">${g.length} · ${linesOf(g)} lines</span></summary>
        <div class="chips">${g.map((d) => refLink(d.name)).join('')}</div></details>`;
    }).join('')}`;
}

// Edges between the given declarations, as `[b, a]` when the proof of `a` uses `b`: `b` is
// reachable from `a`'s uses through theorems only. Definitions stop the search, since what a
// definition refers to is part of what it means, not of a proof; `ziskSystem`, for one, packs every
// AIR's soundness theorem. Edges implied by two others are dropped.
function graphEdges(nodes) {
  const set = new Set(nodes);
  const deps = new Map(nodes.map((a) => [a, new Set()]));
  for (const a of nodes) {
    const seen = new Set([a]);
    const stack = [...(DB.byName.get(a)?.uses || [])];
    while (stack.length) {
      const n = stack.pop();
      if (seen.has(n)) continue;
      seen.add(n);
      if (set.has(n)) { deps.get(a).add(n); continue; }
      const d = DB.byName.get(n);
      if (d && d.kind === 'theorem') for (const u of d.uses) stack.push(u);
    }
  }
  // the transitive reduction: drop `b → a` when `a` also depends on `b` through another node
  const reach = (from, target, skip) => {
    const seen = new Set();
    const stack = [...deps.get(from)].filter((x) => x !== skip);
    while (stack.length) {
      const n = stack.pop();
      if (n === target) return true;
      if (seen.has(n)) continue;
      seen.add(n);
      for (const m of deps.get(n) || []) stack.push(m);
    }
    return false;
  };
  const edges = [];
  for (const a of nodes) for (const b of deps.get(a)) if (!reach(a, b, b)) edges.push([b, a]);
  return edges;
}

function renderGraph(el, args) {
  const nodes = args.map(resolveRef).filter(Boolean);
  if (!window.dagre) { el.innerHTML = '<p class="muted">The graph needs the dagre library, which did not load.</p>'; return; }
  const g = new dagre.graphlib.Graph();
  g.setGraph({ rankdir: 'TB', nodesep: 18, ranksep: 34, marginx: 12, marginy: 12 });
  g.setDefaultEdgeLabel(() => ({}));
  for (const n of nodes) g.setNode(n, { width: shortName(n).length * 7.3 + 22, height: 28 });
  const edges = graphEdges(nodes);
  for (const [a, b] of edges) g.setEdge(a, b);
  dagre.layout(g);
  const W = Math.ceil(g.graph().width), H = Math.ceil(g.graph().height);
  let svg = `<svg viewBox="0 0 ${W} ${H}" width="${W}" role="img" aria-label="Which of these declarations each one relies on">`;
  svg += '<defs><marker id="arr" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="arrow" d="M0,0 L8,4 L0,8 z"/></marker></defs>';
  for (const e of g.edges()) {
    const pts = g.edge(e).points;
    svg += `<path class="edge" marker-end="url(#arr)" d="M${pts.map((p) => `${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(' L')}"/>`;
  }
  for (const n of g.nodes()) {
    const v = g.node(n);
    const d = DB.byName.get(n);
    svg += `<g class="node ${d ? esc(d.kind) : ''}" data-decl="${esc(n)}" transform="translate(${(v.x - v.width / 2).toFixed(1)},${(v.y - v.height / 2).toFixed(1)})">
      <rect width="${v.width}" height="${v.height}" rx="6"/><text x="${v.width / 2}" y="18.5" text-anchor="middle">${esc(shortName(n))}</text></g>`;
  }
  svg += '</svg>';
  el.className = 'graph';
  el.innerHTML = svg;
}

function differencesOf(doc) {
  const out = [];
  const re = /(^|\n)(## Differences from ZisK|Where it deviates from ZisK:)([\s\S]*?)(?=\n## |$)/g;
  for (const m of doc.matchAll(re)) out.push(m[3].trim());
  return out;
}

function renderDifferences(el) {
  let html = '';
  for (const m of DB.modules) {
    const parts = m.docs.flatMap((b) => differencesOf(b.doc));
    if (!parts.length) continue;
    html += `<h4><a data-module="${esc(m.name)}">${esc(shortName(m.name))}</a></h4>${parts.map((t) => docMd(t, m.name)).join('')}`;
  }
  el.innerHTML = html;
}

function renderStats(el) {
  const thms = DB.decls.filter((d) => d.kind === 'theorem' && !d.lemma);
  const lemmas = DB.decls.filter((d) => d.lemma);
  const defs = DB.decls.filter((d) => ['def', 'structure', 'inductive', 'instance'].includes(d.kind));
  el.innerHTML = `<div class="stat-row">
    <div class="stat"><b>${thms.length}</b><span>theorems</span></div>
    <div class="stat"><b>${lemmas.length}</b><span>lemmas</span></div>
    <div class="stat"><b>${defs.length}</b><span>definitions</span></div>
    <div class="stat"><b>${DB.modules.filter(hasDecls).length}</b><span>modules</span></div>
    <div class="stat"><b>${linesOf(DB.decls).toLocaleString('en')}</b><span>lines of declarations</span></div>
  </div>`;
}

// How the lines split between the spec and the proofs, and the `n` longest proofs.
function renderLongest(el, args) {
  const n = parseInt(args[0], 10) || 15;
  const lines = (t) => t.split('\n').length;
  const thms = DB.decls.filter((d) => d.kind === 'theorem');
  const proof = (d) => lines(d.source) - lines(d.header);
  const tactics = DB.decls.filter((d) => category(d) === 'tactic');
  const proofLines = thms.reduce((k, d) => k + proof(d), 0) + tactics.reduce((k, d) => k + lines(d.source), 0);
  const specLines = DB.decls.filter((d) => d.kind !== 'field' && d.kind !== 'constructor' && category(d) !== 'tactic')
    .reduce((k, d) => k + lines(d.kind === 'theorem' ? d.header : d.source), 0);
  const top = thms.slice().sort((a, b) => proof(b) - proof(a)).slice(0, n);
  el.innerHTML = `<div class="stat-row">
      <div class="stat"><b>${specLines.toLocaleString('en')}</b><span>lines of spec: definitions and statements</span></div>
      <div class="stat"><b>${proofLines.toLocaleString('en')}</b><span>lines of proof</span></div>
    </div>
    <table><thead><tr><th>Proof</th><th>Module</th><th>Lines</th></tr></thead><tbody>
    ${top.map((d) => `<tr><td>${refLink(d.name)}</td><td><a data-module="${esc(d.module)}" data-spec="1">${esc(moduleFile(d.module))}</a></td><td>${proof(d)}</td></tr>`).join('')}
    </tbody></table>`;
}

function renderList(el, args) {
  el.innerHTML = args.map(resolveRef).filter(Boolean).map((n) => rowDecl(DB.byName.get(n))).join('');
}

function renderDirectives(root) {
  // the planned results go to the map of the same page, which draws them
  const plans = [...root.querySelectorAll('.dir[data-dir="plan"]')].map((el) => {
    el.remove();
    return parsePlan(el.dataset.arg || '');
  });
  for (const el of root.querySelectorAll('.dir')) {
    const dir = el.dataset.dir;
    const args = (el.dataset.arg || '').split(/\s+/).filter(Boolean);
    if (dir === 'decl') {
      const n = resolveRef(args[0] || '');
      el.replaceWith(declCard(n || args[0], { view: args[1] }));
    } else if (dir === 'graph') renderGraph(el, args);
    else if (dir === 'trust') renderTrust(el, args);
    else if (dir === 'differences') renderDifferences(el);
    else if (dir === 'stats') renderStats(el);
    else if (dir === 'longest') renderLongest(el, args);
    else if (dir === 'list') renderList(el, args);
    else if (dir === 'map') renderMap(el, args, plans);
  }
}

// ---------------------------------------------------------------------------------------------
// The map of the theorems
//
// Its nodes are the declarations stated with `theorem`: the results a reader should know, as
// `AGENTS.md` reserves the keyword for them. Lemmas are not drawn: an edge from `b` to `a` says that
// the proof of `a` relies on `b`, directly or through lemmas (`graphEdges`). The map opens on the
// page's headline results; each node's `+n` adds the theorems its proof relies on, and its `−` folds
// them back. Results still to prove are drawn dashed, from the page's `{{plan …}}` lines.

// The layers of the proof, bottom up, by module.
const LAYERS = [
  ['framework', 'Framework', (m) => m.startsWith('PilLean.') && !m.startsWith('PilLean.Arguments')],
  ['arguments', 'Arguments on lists', (m) => m.startsWith('PilLean.Arguments')],
  ['airs', 'AIRs', (m) => m.startsWith('Zisk.Airs.')],
  ['system', 'ZisK system', (m) => m.startsWith('Zisk.') && !m.startsWith('Zisk.RiscV.')],
  ['riscv', 'RISC-V', (m) => m.startsWith('Zisk.RiscV.')],
  ['plan', 'To prove', () => false],
];

function layerOf(d) {
  return (LAYERS.find(([, , test]) => test(d.module)) || LAYERS[0])[0];
}

// A `{{plan id | what it states | after: a b | before: c}}` line: a result still to prove, the
// results it will rely on (`after`) and those that will rely on it (`before`). Names are
// declarations, or the ids of other plans.
function parsePlan(arg) {
  const [id, label, ...rest] = arg.split('|').map((x) => x.trim());
  const plan = { id: `plan:${id}`, label: label || id, after: [], before: [] };
  for (const part of rest) {
    const m = part.match(/^(after|before):\s*(.*)$/);
    if (m) plan[m[1]] = m[2].split(/\s+/).filter(Boolean);
  }
  return plan;
}

// What the map shows: the headline results, and what each theorem the reader expanded relies on,
// down from the headline results through expanded theorems only, so folding one back leaves no
// orphans. **Show all** starts from the tops of the whole graph too (`roots`), the theorems no
// other relies on. `pos` keeps where each node was drawn, so the next drawing can move it from
// there.
const MAP = { all: null, deps: null, roots: null, everything: false, expanded: new Set(), off: new Set(), pos: new Map() };

// The theorems of the map, and what each one's proof relies on among them.
function mapGraph() {
  if (MAP.all) return;
  MAP.all = DB.decls
    .filter((d) => d.kind === 'theorem' && !d.lemma && !d.module.startsWith('Examples.') &&
      /^(@\[[^\]]*\]\s*)*((private|protected)\s+)*theorem\b/.test(d.header))
    .map((d) => d.name);
  MAP.deps = new Map(MAP.all.map((n) => [n, []]));
  for (const [b, a] of graphEdges(MAP.all)) MAP.deps.get(a).push(b);
  const used = new Set([...MAP.deps.values()].flat());
  MAP.roots = MAP.all.filter((n) => !used.has(n));
}

function mapShown(heads) {
  const seeds = MAP.everything ? [...heads, ...MAP.roots] : heads;
  const shown = new Set(seeds);
  const stack = [...seeds];
  while (stack.length) {
    const n = stack.pop();
    if (!MAP.expanded.has(n)) continue;
    for (const b of MAP.deps.get(n) || []) if (!shown.has(b)) { shown.add(b); stack.push(b); }
  }
  return shown;
}

function firstSentence(doc) {
  const t = (doc || '').replace(/`/g, '').replace(/\s+/g, ' ').trim();
  const m = t.match(/^.*?[.:](\s|$)/);
  return m ? m[0].trim() : t;
}

const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');

function renderMap(el, args, plans) {
  if (!window.dagre) { el.innerHTML = '<p class="muted">The map needs the dagre library, which did not load.</p>'; return; }
  mapGraph();
  const heads = args.map(resolveRef).filter(Boolean);
  const ids = new Map(plans.map((p) => [p.id.slice(5), p.id]));
  const ref = (n) => ids.get(n) || resolveRef(n);
  MAP.pos.clear();
  el.className = 'map';
  el.innerHTML = `
    <div class="map-bar">
      <div class="map-layers">${LAYERS.map(([id, label]) =>
        `<button type="button" class="chip layer-${id}" data-layer="${id}" aria-pressed="${!MAP.off.has(id)}">${esc(label)}</button>`).join('')}</div>
      <span class="map-count"></span>
      <button type="button" data-map="all">Show all</button>
      <button type="button" data-map="reset">Reset</button>
    </div>
    <div class="map-view"></div>`;
  const view = $('.map-view', el);

  // `focus` is the theorem just expanded or folded: the drawing moves from the last one, grows the
  // new nodes out of it, and marks them
  const draw = (focus) => {
    const shown = mapShown(heads);
    const visible = MAP.all.filter((n) => shown.has(n) && !MAP.off.has(layerOf(DB.byName.get(n))));
    const vis = new Set(visible);
    const shownPlans = MAP.off.has('plan') ? [] : plans;
    const g = new dagre.graphlib.Graph();
    g.setGraph({ rankdir: 'BT', nodesep: 16, ranksep: 40, marginx: 14, marginy: 14 });
    g.setDefaultEdgeLabel(() => ({}));
    const hidden = (n) => MAP.deps.get(n).filter((b) => !shown.has(b)).length;
    const badge = (n) => MAP.expanded.has(n) && MAP.deps.get(n).length ? '−' : hidden(n) ? `+${hidden(n)}` : '';
    for (const n of visible) g.setNode(n, { width: shortName(n).length * 7.3 + 22 + (badge(n) ? 30 : 0), height: 28 });
    for (const p of shownPlans) g.setNode(p.id, { width: Math.min(p.label.length, 46) * 6.9 + 24, height: 28 });
    for (const [b, a] of graphEdges(visible)) g.setEdge(b, a);
    const known = (n) => vis.has(n) || shownPlans.some((p) => p.id === n);
    for (const p of shownPlans) {
      for (const n of p.after.map(ref)) if (n && known(n)) g.setEdge(n, p.id, { plan: true });
      for (const n of p.before.map(ref)) if (n && known(n)) g.setEdge(p.id, n, { plan: true });
    }
    dagre.layout(g);

    const animate = MAP.pos.size > 0 && !reducedMotion.matches;
    const origin = focus && MAP.pos.get(focus);
    const fresh = new Set(focus && MAP.expanded.has(focus) ? MAP.deps.get(focus).filter((b) => vis.has(b) && !MAP.pos.has(b)) : []);
    // a node starts where it was, or, if new, where the theorem it came out of was
    const start = (n, v) => {
      const c = MAP.pos.get(n) || origin;
      return animate && c ? [c.x - v.width / 2, c.y - v.height / 2] : [v.x - v.width / 2, v.y - v.height / 2];
    };
    const at = ([x, y]) => `transform: translate(${x.toFixed(1)}px, ${y.toFixed(1)}px)`;
    const moves = [];

    const W = Math.ceil(g.graph().width), H = Math.ceil(g.graph().height);
    let svg = `<svg viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" role="img" aria-label="The theorems of the proof, and which each one's proof relies on">`;
    svg += '<defs><marker id="map-arr" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="arrow" d="M0,0 L8,4 L0,8 z"/></marker>' +
      '<marker id="map-arr-fresh" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="arrow fresh" d="M0,0 L8,4 L0,8 z"/></marker></defs>';
    svg += `<g class="edges${animate ? ' entering' : ''}">`;
    for (const e of g.edges()) {
      const pts = g.edge(e).points;
      const hot = e.w === focus && fresh.has(e.v);
      svg += `<path class="edge${g.edge(e).plan ? ' plan' : ''}${hot ? ' fresh' : ''}" marker-end="url(#${hot ? 'map-arr-fresh' : 'map-arr'})" d="M${pts.map((q) => `${q.x.toFixed(1)},${q.y.toFixed(1)}`).join(' L')}"/>`;
    }
    svg += '</g>';
    for (const n of g.nodes()) {
      const v = g.node(n);
      const end = [v.x - v.width / 2, v.y - v.height / 2];
      const from = start(n, v);
      moves.push([n, end]);
      const plan = shownPlans.find((p) => p.id === n);
      const isNew = animate && !MAP.pos.has(n);
      if (plan) {
        const label = plan.label.length > 46 ? plan.label.slice(0, 45) + '…' : plan.label;
        svg += `<g class="node plan${isNew ? ' new' : ''}" data-node="${esc(n)}" style="${at(from)}"><title>To prove: ${esc(plan.label)}</title>
          <rect width="${v.width}" height="${v.height}" rx="6"/><text x="${v.width / 2}" y="18.5" text-anchor="middle">${esc(label)}</text></g>`;
        continue;
      }
      const d = DB.byName.get(n);
      const b = badge(n);
      const w = v.width - (b ? 30 : 0);
      const cls = `node layer-${layerOf(d)}${heads.includes(n) ? ' head' : ''}${n === focus ? ' focus' : ''}${fresh.has(n) ? ' fresh' : ''}${isNew ? ' new' : ''}`;
      svg += `<g class="${cls}" data-decl="${esc(n)}" data-node="${esc(n)}" style="${at(from)}">
        <title>${esc(n)}${d.doc ? `\n${esc(firstSentence(d.doc))}` : ''}</title>
        <rect width="${v.width}" height="${v.height}" rx="6"/><text x="${w / 2}" y="18.5" text-anchor="middle">${esc(shortName(n))}</text>`;
      if (b) {
        const tip = b === '−' ? 'Fold back what it brought in' : `Show the ${hidden(n)} theorem${hidden(n) > 1 ? 's' : ''} its proof relies on`;
        svg += `<g class="expand${b === '−' ? ' open' : ''}" data-expand="${esc(n)}" transform="translate(${(v.width - 28).toFixed(1)},5)">
          <title>${tip}</title><rect width="24" height="18" rx="9"/><text x="12" y="13" text-anchor="middle">${b}</text></g>`;
      }
      svg += '</g>';
    }
    svg += '</svg>';
    view.innerHTML = svg;

    // then move every node to its place, and bring the edges in once they have arrived
    MAP.pos = new Map(g.nodes().map((n) => [n, { x: g.node(n).x, y: g.node(n).y }]));
    const place = () => {
      for (const [n, end] of moves) {
        const node = view.querySelector(`[data-node="${CSS.escape(n)}"]`);
        if (node) { node.style.cssText = at(end); node.classList.remove('new'); }
      }
      view.querySelector('.edges')?.classList.remove('entering');
    };
    if (animate) { view.getBoundingClientRect(); requestAnimationFrame(place); } else place();

    $('.map-count', el).textContent = `${visible.length} of ${MAP.all.length} theorems`;
    for (const b of el.querySelectorAll('[data-layer]')) b.setAttribute('aria-pressed', String(!MAP.off.has(b.dataset.layer)));
    if (focus && g.node(focus)) {
      const v = g.node(focus);
      view.scrollTo({ left: v.x - view.clientWidth / 2, top: v.y - view.clientHeight / 3, behavior: animate ? 'smooth' : 'auto' });
    }
  };

  el.addEventListener('click', (e) => {
    const exp = e.target.closest('[data-expand]');
    if (exp) {
      e.stopPropagation();
      const n = exp.dataset.expand;
      if (MAP.expanded.has(n)) MAP.expanded.delete(n); else MAP.expanded.add(n);
      draw(n);
      return;
    }
    const layer = e.target.closest('[data-layer]');
    if (layer) {
      const id = layer.dataset.layer;
      if (MAP.off.has(id)) MAP.off.delete(id); else MAP.off.add(id);
      draw();
      return;
    }
    const act = e.target.closest('[data-map]');
    if (act) {
      MAP.everything = act.dataset.map === 'all';
      MAP.expanded = MAP.everything ? new Set(MAP.all) : new Set();
      MAP.off.clear();
      draw();
    }
  });
  draw();
}

// ---------------------------------------------------------------------------------------------
// Pages

const pageCache = new Map();

async function pageText(id) {
  if (!pageCache.has(id)) {
    const res = await fetch(`pages/${id}.md`, { cache: 'no-cache' });
    pageCache.set(id, res.ok ? await res.text() : `# Not found\n\nThe page \`${id}\` is missing.`);
  }
  return pageCache.get(id);
}

// The headings of the page shown, which its entry in the page list links to.
let navHeadings = [];

// The page list. On the Explorer, the list folds away above the file tree, which takes the
// sidebar.
function renderNav(active, headings = []) {
  const nav = $('#nav');
  const ide = active === 'explorer';
  navHeadings = headings;
  $('.layout').classList.toggle('ide', ide);
  nav.classList.toggle('ide', ide);
  let html = '';
  let group = '';
  for (const p of PAGES) {
    if (p.group !== group) { group = p.group; html += `<div class="group">${esc(group)}</div>`; }
    html += `<a class="page ${p.id === active ? 'active' : ''}" href="#${p.id}">${esc(p.title)}</a>`;
    if (p.id === active && headings.length) {
      html += `<div class="toc">${headings.map((h, i) => `<a data-scroll="${i}">${esc(h.textContent)}</a>`).join('')}</div>`;
    }
  }
  if (!ide) { nav.innerHTML = html; return; }
  nav.innerHTML = `
    <details class="nav-pages" ${explorer.pagesOpen ? 'open' : ''}><summary>Pages</summary>${html}</details>
    <div class="ft-head">
      <span class="ft-title">Files</span>
      <button type="button" class="ft-btn" data-ft="collapse" title="Collapse all folders" aria-label="Collapse all folders">${ICON.collapse}</button>
    </div>
    <input type="search" class="ft-filter" id="ft-filter" placeholder="Go to file" autocomplete="off" aria-label="Go to file" value="${esc(explorer.fileQuery)}">
    <div class="ftree" id="ftree" role="tree" aria-label="Files"></div>`;
  $('details.nav-pages', nav).addEventListener('toggle', (e) => { explorer.pagesOpen = e.target.open; });
  const filter = $('#ft-filter');
  filter.addEventListener('input', () => { explorer.fileQuery = filter.value; renderTree(); });
  filter.addEventListener('keydown', (e) => {
    if (e.key === 'Enter') {
      const first = $('#ftree .ft-file');
      if (first) { explorer.fileQuery = ''; first.click(); }
      e.preventDefault();
    }
    if (e.key === 'ArrowDown') { $('#ftree .ft-row')?.focus(); e.preventDefault(); }
    if (e.key === 'Escape' && filter.value) { filter.value = ''; explorer.fileQuery = ''; renderTree(true); e.stopPropagation(); }
  });
  $('#ftree').addEventListener('keydown', treeKeys);
}

async function showPage(id) {
  const main = $('#main');
  // the Map, reached from the top bar, takes the whole width
  $('.layout').classList.toggle('full', id === 'map');
  $('#map-btn').classList.toggle('active', id === 'map');
  if (id === 'explorer') {
    if (!$('#ftree')) renderNav(id);
    showExplorer();
    return;
  }
  const text = await pageText(id);
  const wrap = document.createElement('div');
  wrap.className = id === 'map' ? 'prose map-page' : 'prose';
  wrap.innerHTML = md(preprocess(text));
  const first = wrap.querySelector('h1 + p');
  if (first) first.classList.add('lede');
  renderDirectives(wrap);
  main.replaceChildren(wrap);
  renderNav(id, [...wrap.querySelectorAll('h2')]);
  window.scrollTo(0, 0);
}

// ---------------------------------------------------------------------------------------------
// Explorer
//
// The repository as an editor shows it: a tree of folders and `.lean` files in the sidebar, the
// open file's outline under it (the sections of its docstrings and its declarations), and the file
// itself in the middle, its declarations between the module's own explanation. The address names
// what is open, so the browser's Back works and a link can be shared: `#explorer/Zisk/Correct.lean`
// a file, `#explorer/Zisk/Correct.lean:Zisk.split` a declaration in it, `#explorer/Zisk/Airs` a
// folder, `#explorer/` the whole repository, and `#explorer` the file open last.

function localGet(key) {
  try { return localStorage.getItem(key); } catch (e) { return null; }
}

function localSet(key, value) {
  try { localStorage.setItem(key, value); } catch (e) { /* not kept: private window */ }
}

const explorer = {
  module: 'Zisk.Correct', // the file open, or open last
  folder: null, // the folder open instead of a file: its path, '' for the root
  target: null, // a declaration of the file to scroll to
  query: '', // the filter on declarations, across all files
  fileQuery: '', // the filter on the names of files, in the tree
  kinds: new Set(['theorem', 'lemma', 'def', 'tactic']),
  spec: true,
  outline: true,
  pagesOpen: false,
  open: new Set(JSON.parse(localGet('ex-open') || '["PilLean","Zisk"]')),
};

const ICON = {
  chev: '<svg class="chev" viewBox="0 0 16 16" aria-hidden="true"><path d="M6 3.5 10.5 8 6 12.5"/></svg>',
  folder: '<svg class="ico" viewBox="0 0 16 16" aria-hidden="true"><path d="M1.75 3.25h4.5l1.5 1.5h6.5v8.5H1.75z"/></svg>',
  file: '<svg class="ico" viewBox="0 0 16 16" aria-hidden="true"><path d="M3.25 1.75h6l3.5 3.5v9H3.25z"/><path d="M9.25 1.75v3.5h3.5"/></svg>',
  collapse: '<svg viewBox="0 0 16 16" aria-hidden="true"><rect x="2" y="2" width="12" height="12" rx="2"/><path d="M5 8h6"/></svg>',
};

// What the Explorer's filter calls a declaration: a theorem, a lemma, a definition or a tactic.
function category(d) {
  if (d.kind === 'theorem') return d.lemma ? 'lemma' : 'theorem';
  if (d.kind === 'tactic' || d.kind === 'syntax') return 'tactic';
  return 'def';
}

function rowDecl(d) {
  const firstPara = (d.doc || '').split(/\n\n/)[0];
  return `<div class="row-decl" data-anchor="${esc(d.name)}">
    ${kindBadge(d)}
    <a class="rd-name" data-decl="${esc(d.name)}">${esc(shortName(d.name))}</a>
    <div class="rd-doc">${firstPara ? docMd(firstPara, d.module, d.name) : '<p>No docstring.</p>'}</div>
  </div>`;
}

// A declaration as the spec shows it: its docstring and its code, a theorem without its proof.
function specDecl(d) {
  const code = d.kind === 'theorem' ? d.header : d.source;
  return `<div class="spec-decl" data-anchor="${esc(d.name)}">
    <div class="sd-head">${kindBadge(d)}
      <a class="rd-name" data-decl="${esc(d.name)}">${esc(shortName(d.name))}</a></div>
    ${d.doc ? `<div class="sd-doc">${docMd(d.doc, d.module, d.name)}</div>` : ''}
    <pre class="decl-code">${highlight(code, d)}</pre>
  </div>`;
}

function visibleDecl(d) {
  if (d.kind === 'field' || d.kind === 'constructor') return false;
  return explorer.kinds.has(category(d));
}

// A declaration the filter on declarations lets through: by its name or its docstring.
function matchesQuery(d) {
  const q = explorer.query.trim().toLowerCase();
  return !q || d.name.toLowerCase().includes(q) || d.doc.toLowerCase().includes(q);
}

// A module with declarations. The others only import the rest (`PilLean.lean`, `Zisk.lean`) or
// check axioms (`Axioms.lean`).
function hasDecls(m) {
  return (DB.byModule.get(m.name) || []).length > 0;
}

// The declarations of a module the Explorer shows, under both filters.
function shownDecls(module) {
  return (DB.byModule.get(module) || []).filter((d) => visibleDecl(d) && matchesQuery(d));
}

// The tree of folders and files, built once. A module with neither declarations nor a docstring
// has nothing to show, and is left out.
let TREE = null;

function buildTree() {
  const root = { name: '', path: '', dirs: new Map(), files: [] };
  for (const m of DB.modules) {
    if (!hasDecls(m) && !m.docs.length) continue;
    const parts = m.name.split('.');
    let node = root;
    for (let k = 0; k < parts.length - 1; k++) {
      if (!node.dirs.has(parts[k])) {
        node.dirs.set(parts[k], { name: parts[k], path: parts.slice(0, k + 1).join('/'), dirs: new Map(), files: [] });
      }
      node = node.dirs.get(parts[k]);
    }
    node.files.push({ name: `${parts[parts.length - 1]}.lean`, path: moduleFile(m.name), module: m.name });
  }
  return root;
}

function tree() {
  if (!TREE) TREE = buildTree();
  return TREE;
}

// The entries of a folder: folders, then files, by name.
function entries(node) {
  const dirs = [...node.dirs.values()];
  const files = node.files.slice();
  const byName = (a, b) => a.name.localeCompare(b.name);
  return [...dirs.sort(byName), ...files.sort(byName)];
}

function findFolder(path) {
  let node = tree();
  for (const part of path.split('/').filter(Boolean)) {
    node = node.dirs.get(part);
    if (!node) return null;
  }
  return node;
}

// Every file under a folder, in the order of the tree.
function filesUnder(node) {
  return entries(node).flatMap((e) => (e.dirs ? filesUnder(e) : [e]));
}

const filePath = (path) => `#explorer/${path}`;

function fileHit(f) {
  const q = explorer.fileQuery.trim().toLowerCase();
  return !q || f.path.toLowerCase().includes(q);
}

// The folders that hold the open file, so that the tree shows it.
function revealModule(name) {
  const parts = name.split('.');
  for (let k = 1; k < parts.length; k++) explorer.open.add(parts.slice(0, k).join('/'));
  localSet('ex-open', JSON.stringify([...explorer.open]));
}

// The outline of the open file: the sections of its docstrings and its declarations, in the order
// of the file, as the body shows them.
function outlineRows(depth) {
  const body = $('#ex-body');
  if (!body) return '';
  let html = '';
  let inner = depth;
  for (const el of body.querySelectorAll('[data-anchor]')) {
    const key = el.dataset.anchor;
    if (key.startsWith('sec-')) {
      const level = el.tagName === 'H3' ? 1 : 0;
      html += `<a class="ft-row ft-sec" role="treeitem" tabindex="-1" data-goto="${esc(key)}" style="--d:${depth + level}"><span class="k">#</span><span class="nm">${esc(el.textContent)}</span></a>`;
      inner = depth + level + 1;
    } else {
      const d = DB.byName.get(key);
      if (!d) continue;
      const c = category(d);
      html += `<a class="ft-row ft-decl" role="treeitem" tabindex="-1" data-goto="${esc(key)}" style="--d:${inner}" title="${esc(d.name)}"><span class="k k-${c}">${c === 'tactic' ? '⊢' : c[0].toUpperCase()}</span><span class="nm">${esc(shortName(d.name).split('.').pop())}</span></a>`;
    }
  }
  return html;
}

// A file's name in the tree. A name too long for the sidebar is cut in its middle, keeping its
// end, which tells apart files like `BinaryExtension.lean` and `BinaryExtensionTable.lean`.
function fileName(name) {
  const base = name.replace(/\.lean$/, '');
  if (base.length <= 10) return `<span class="nm">${esc(name)}</span>`;
  return `<span class="nm cut"><span class="head">${esc(base.slice(0, -6))}</span><span class="tail">${esc(base.slice(-6))}.lean</span></span>`;
}

function treeHtml(node, depth) {
  const searching = explorer.fileQuery.trim() !== '';
  let html = '';
  for (const e of entries(node)) {
    if (e.dirs) {
      const files = filesUnder(e).filter(fileHit);
      if (!files.length) continue;
      const count = files.reduce((k, f) => k + shownDecls(f.module).length, 0);
      const open = searching || explorer.open.has(e.path);
      const dim = explorer.query.trim() && !count ? ' dim' : '';
      html += `<div class="ft-row ft-dir${dim}" role="treeitem" tabindex="-1" aria-expanded="${open}" data-folder="${esc(e.path)}" style="--d:${depth}" title="${esc(e.path)}">${ICON.chev}${ICON.folder}<span class="nm">${esc(e.name)}</span><span class="n">${count || ''}</span></div>`;
      if (open) html += `<div role="group">${treeHtml(e, depth + 1)}</div>`;
      continue;
    }
    if (!fileHit(e)) continue;
    const count = shownDecls(e.module).length;
    const active = explorer.folder === null && e.module === explorer.module;
    const outline = active && !explorer.query.trim();
    const dim = explorer.query.trim() && !count;
    html += `<a class="ft-row ft-file${active ? ' active' : ''}${dim ? ' dim' : ''}" role="treeitem" tabindex="-1" href="${filePath(e.path)}" style="--d:${depth}" title="${esc(e.path)}"${outline ? ` aria-expanded="${explorer.outline}"` : ''}${active ? ' aria-current="page"' : ''}>${outline ? ICON.chev : '<span class="chev"></span>'}${ICON.file}${fileName(e.name)}<span class="n">${count || ''}</span></a>`;
    if (outline && explorer.outline) html += `<div class="ft-outline" role="group" style="--d-line:${depth}">${outlineRows(depth + 1)}</div>`;
  }
  return html;
}

// Draws the tree again, keeping where it is scrolled; with `reveal`, scrolls to the open file.
function renderTree(reveal = false) {
  const el = $('#ftree');
  if (!el) return;
  const top = el.scrollTop;
  const filter = $('#ft-filter');
  if (filter && filter.value !== explorer.fileQuery) filter.value = explorer.fileQuery;
  el.innerHTML = treeHtml(tree(), 0) || '<p class="empty">No file matches.</p>';
  el.scrollTop = top;
  const active = el.querySelector('.ft-file.active');
  (active || el.querySelector('.ft-row'))?.setAttribute('tabindex', '0');
  if (reveal && active) {
    const r = active.offsetTop;
    if (r < el.scrollTop || r > el.scrollTop + el.clientHeight - 40) el.scrollTop = r - el.clientHeight / 4;
  }
  spyOutline();
}

// The keys of the tree, as a file tree takes them: up and down move, right opens a folder and left
// closes it or moves to its parent, Enter opens what is focused.
function treeKeys(e) {
  const el = $('#ftree');
  const rows = [...el.querySelectorAll('.ft-row')];
  const i = rows.indexOf(document.activeElement);
  if (i < 0) return;
  const row = rows[i];
  const focus = (r) => { if (r) { rows.forEach((x) => x.setAttribute('tabindex', '-1')); r.setAttribute('tabindex', '0'); r.focus(); } };
  const expanded = row.getAttribute('aria-expanded');
  if (e.key === 'ArrowDown') focus(rows[i + 1]);
  else if (e.key === 'ArrowUp') { if (i === 0) $('#ft-filter')?.focus(); else focus(rows[i - 1]); }
  else if (e.key === 'Home') focus(rows[0]);
  else if (e.key === 'End') focus(rows[rows.length - 1]);
  else if (e.key === 'ArrowRight') {
    if (expanded === 'false') toggleRow(row);
    else if (expanded === 'true') focus(rows[i + 1]);
  } else if (e.key === 'ArrowLeft') {
    if (expanded === 'true') toggleRow(row);
    else focus(row.closest('[role="group"]')?.previousElementSibling);
  } else if (e.key === 'Enter' || e.key === ' ') {
    if (row.dataset.folder !== undefined) toggleRow(row); else row.click();
  } else return;
  e.preventDefault();
  e.stopPropagation();
}

// Opens or closes a folder, or the outline of the open file.
function toggleRow(row) {
  const path = row.dataset.folder;
  if (path !== undefined) {
    if (explorer.open.has(path)) explorer.open.delete(path); else explorer.open.add(path);
    localSet('ex-open', JSON.stringify([...explorer.open]));
  } else explorer.outline = !explorer.outline;
  renderTree();
  const again = path !== undefined
    ? $(`#ftree [data-folder="${CSS.escape(path)}"]`) : $('#ftree .ft-file.active');
  if (again) { $('#ftree').querySelectorAll('.ft-row').forEach((x) => x.setAttribute('tabindex', '-1')); again.setAttribute('tabindex', '0'); again.focus(); }
}

// What `#explorer/…` asks to open.
function parseExplorerRoute(rest) {
  explorer.target = null;
  if (rest === null) { explorer.folder = null; return; }
  const colon = rest.indexOf(':');
  const path = decodeURIComponent(colon < 0 ? rest : rest.slice(0, colon)).replace(/\/+$/, '');
  const target = colon < 0 ? null : decodeURIComponent(rest.slice(colon + 1));
  explorer.query = '';
  if (path.endsWith('.lean')) {
    const m = path.slice(0, -5).replace(/\//g, '.');
    if (DB.modByName.has(m)) {
      explorer.module = m;
      explorer.folder = null;
      if (target && DB.byName.has(target)) {
        explorer.target = target;
        explorer.kinds.add(category(DB.byName.get(target)));
      }
      revealModule(m);
      if (!fileHit({ path })) explorer.fileQuery = '';
      return;
    }
  }
  explorer.folder = findFolder(path) ? path : null;
}

// The path to what is open, each folder a link to it.
function crumbsHtml() {
  if (explorer.query.trim()) return '<span class="crumb-here">Matches in every file</span>';
  const path = explorer.folder ?? moduleFile(explorer.module);
  const parts = path.split('/').filter(Boolean);
  const links = parts.map((p, k) => (k === parts.length - 1
    ? `<span class="crumb-here">${esc(p)}</span>`
    : `<a href="${filePath(parts.slice(0, k + 1).join('/'))}">${esc(p)}</a>`));
  const root = parts.length ? `<a href="${filePath('')}">pil-lean</a>` : '<span class="crumb-here">pil-lean</span>';
  return [root, ...links].join('<span class="sep">/</span>');
}

// The opening paragraph of a module's docstring, after its title.
function moduleSummary(m) {
  const doc = m.docs[0]?.doc || '';
  const para = doc.split(/\n\s*\n/).map((p) => p.trim()).find((p) => p && !p.startsWith('#'));
  return para || '';
}

function countsHtml(ds) {
  const n = { theorem: 0, lemma: 0, def: 0, tactic: 0 };
  for (const d of ds) if (d.kind !== 'field' && d.kind !== 'constructor') n[category(d)]++;
  const label = { theorem: ['theorem', 'theorems'], lemma: ['lemma', 'lemmas'], def: ['definition', 'definitions'], tactic: ['tactic', 'tactics'] };
  return Object.entries(n).filter(([, k]) => k)
    .map(([c, k]) => `<span class="cnt ${c}">${k} ${label[c][k === 1 ? 0 : 1]}</span>`).join('');
}

// A folder: what it holds, each file with the start of its docstring.
function folderBody(path) {
  const node = findFolder(path);
  const intro = path ? '' : `<p class="lede">Every theorem and definition of <code>PilLean</code>, <code>Zisk</code> and <code>Examples</code>, file by file, with each module's own explanation between them. Open a file in the tree; select a declaration to see its statement, its proof and what it relies on.</p>`;
  const rows = entries(node).map((e) => {
    if (e.dirs) {
      const files = filesUnder(e);
      return `<a class="fv-row fv-dir" href="${filePath(e.path)}">${ICON.folder}<span class="fv-name">${esc(e.name)}/</span>
        <span class="fv-counts"><span class="cnt">${files.length} file${files.length === 1 ? '' : 's'}</span>${countsHtml(files.flatMap((f) => DB.byModule.get(f.module) || []))}</span></a>`;
    }
    const m = DB.modByName.get(e.module);
    const summary = moduleSummary(m);
    return `<a class="fv-row" href="${filePath(e.path)}">${ICON.file}<span class="fv-name">${esc(e.name)}</span>
      <span class="fv-counts">${countsHtml(DB.byModule.get(e.module) || [])}</span>
      ${summary ? `<span class="fv-doc">${esc(summary.replace(/`/g, ''))}</span>` : ''}</a>`;
  }).join('');
  return `<h1>${path ? esc(path) : 'Explorer'}</h1>${intro}<div class="fv">${rows}</div>`;
}

// What matches the filter on declarations, file by file.
function resultsBody() {
  const LIMIT = 300;
  let total = 0;
  let html = '';
  for (const f of filesUnder(tree())) {
    const hits = shownDecls(f.module);
    if (!hits.length || total >= LIMIT) continue;
    const shown = hits.slice(0, LIMIT - total);
    total += shown.length;
    html += `<div class="ex-group"><a class="ex-group-head" href="${filePath(f.path)}">${ICON.file}<span>${esc(f.path)}</span><span class="n">${hits.length}</span></a>${shown.map(rowDecl).join('')}</div>`;
  }
  if (!html) return '<p class="empty">Nothing matches.</p>';
  return `<p class="muted">${total >= LIMIT ? `The first ${LIMIT}` : total} matches.</p>${html}`;
}

// A file: its docstrings and declarations in the order of the source, then the files around it.
function moduleBody(m) {
  const items = [];
  for (const b of m.docs) items.push({ line: b.line, html: `<div class="mod-doc">${docMd(b.doc, m.name)}</div>` });
  for (const d of shownDecls(m.name)) items.push({ line: d.line, html: explorer.spec ? specDecl(d) : rowDecl(d) });
  items.sort((a, b) => a.line - b.line);
  const src = SOURCE_URL ? ` · <a href="${esc(`${SOURCE_URL}/${moduleFile(m.name)}`)}" target="_blank" rel="noopener">Source ↗</a>` : '';
  const imports = m.imports.length ? `Imports ${m.imports.map((i) => `<a data-module="${esc(i)}">${esc(i)}</a>`).join(', ')}` : 'Imports nothing of this repository';
  const files = filesUnder(tree());
  const k = files.findIndex((f) => f.module === m.name);
  const prev = files[k - 1];
  const next = files[k + 1];
  const pager = `<nav class="pager" aria-label="Files around this one">
    ${prev ? `<a class="prev" href="${filePath(prev.path)}"><span>Previous</span>${esc(prev.path)}</a>` : '<span></span>'}
    ${next ? `<a class="next" href="${filePath(next.path)}"><span>Next</span>${esc(next.path)}</a>` : '<span></span>'}</nav>`;
  return `<p class="ex-meta muted">${imports}.${src}</p>${items.map((i) => i.html).join('') || '<p class="empty">The filter hides every declaration of this file.</p>'}${pager}`;
}

function showExplorer() {
  const main = $('#main');
  let shell = $('.explorer-main', main);
  if (!shell) {
    shell = document.createElement('div');
    shell.className = 'prose explorer-main';
    shell.innerHTML = `
      <div class="ex-bar">
        <div class="crumbs" id="ex-crumbs"></div>
        <div class="filters">
          <input type="search" id="ex-q" placeholder="Filter declarations in every file" aria-label="Filter declarations by name or docstring">
          <div class="kind-filter" role="group" aria-label="Show">${[['theorem', 'Theorems'], ['lemma', 'Lemmas'], ['def', 'Definitions'], ['tactic', 'Tactics']].map(([k, l]) =>
            `<button type="button" class="chip ${k}" data-kind="${k}" aria-pressed="${explorer.kinds.has(k)}">${l}</button>`).join('')}</div>
          <label title="Show each declaration in one line, the start of its docstring, instead of its code"><input type="checkbox" id="ex-spec"> Hide code</label>
        </div>
      </div>
      <div id="ex-body"></div>`;
    main.replaceChildren(shell);
    $('#ex-q').addEventListener('input', (e) => { explorer.query = e.target.value; renderExplorerBody(); renderTree(); });
    $('#ex-q').addEventListener('keydown', (e) => {
      if (e.key === 'Escape' && e.target.value) { e.target.value = ''; explorer.query = ''; renderExplorerBody(); renderTree(true); e.stopPropagation(); }
    });
    for (const b of shell.querySelectorAll('.kind-filter [data-kind]')) {
      b.addEventListener('click', () => {
        const k = b.dataset.kind;
        if (explorer.kinds.has(k)) explorer.kinds.delete(k); else explorer.kinds.add(k);
        renderExplorerBody();
        renderTree();
      });
    }
    $('#ex-spec').addEventListener('change', (e) => { explorer.spec = !e.target.checked; renderExplorerBody(); renderTree(); });
  }
  renderExplorerBody();
  renderTree(true);
  const target = explorer.target && $(`#ex-body [data-anchor="${CSS.escape(explorer.target)}"]`);
  if (target) { target.scrollIntoView({ block: 'start' }); flash(target); pinOutline(explorer.target); } else { spyPin.key = null; window.scrollTo(0, 0); }
  spyOutline();
}

function renderExplorerBody() {
  const body = $('#ex-body');
  $('#ex-crumbs').innerHTML = crumbsHtml();
  $('#ex-q').value = explorer.query;
  $('#ex-spec').checked = !explorer.spec;
  for (const b of document.querySelectorAll('.kind-filter [data-kind]')) b.setAttribute('aria-pressed', String(explorer.kinds.has(b.dataset.kind)));
  if (explorer.query.trim()) body.innerHTML = resultsBody();
  else if (explorer.folder !== null) body.innerHTML = folderBody(explorer.folder);
  else body.innerHTML = moduleBody(DB.modByName.get(explorer.module) || DB.modules[0]);
  // the sections of the module, for its outline; its first heading is its title, and is left out
  [...body.querySelectorAll('.mod-doc :is(h1, h2, h3)')].slice(1).forEach((h, n) => { h.dataset.anchor = `sec-${n}`; });
  const bar = $('.ex-bar');
  if (bar) $('.explorer-main').style.setProperty('--bar-h', `${bar.offsetHeight}px`);
}

// Opens a module in the Explorer, proofs hidden if `spec`, at the declaration `target` if given.
function openModule(name, spec, target) {
  if (spec !== undefined) explorer.spec = spec;
  const hash = `#explorer/${moduleFile(name)}${target ? `:${encodeURIComponent(target)}` : ''}`;
  if (location.hash !== hash) location.hash = hash;
  else route();
}

function flash(el) {
  el.classList.remove('flash');
  void el.offsetWidth;
  el.classList.add('flash');
}

// Scrolls to a section or declaration of the open file, from its entry in the outline.
function goTo(key) {
  const el = $(`#ex-body [data-anchor="${CSS.escape(key)}"]`);
  if (!el) return;
  el.scrollIntoView({ behavior: 'smooth', block: 'start' });
  flash(el);
  pinOutline(key);
  spyOutline();
  if (!key.startsWith('sec-')) history.replaceState(null, '', `#explorer/${moduleFile(explorer.module)}:${encodeURIComponent(key)}`);
}

// The declaration just opened or gone to, which the outline marks until the reader scrolls away
// from it: at the end of a file, the page cannot scroll it up to the top.
const spyPin = { key: null, y: 0, at: 0 };

function pinOutline(key) {
  Object.assign(spyPin, { key, y: window.scrollY, at: performance.now() });
}

// Marks in the outline the section or declaration the reader is at, and keeps it in view.
function spyOutline() {
  const tr = $('#ftree');
  const body = $('#ex-body');
  if (!tr || !body || !tr.querySelector('.ft-outline')) return;
  let here = null;
  if (spyPin.key) {
    // a smooth scroll to it is still under way, or the reader has not moved since
    if (performance.now() - spyPin.at < 1000) spyPin.y = window.scrollY;
    else if (Math.abs(window.scrollY - spyPin.y) > 4) spyPin.key = null;
    here = spyPin.key;
  }
  const line = $('.ex-bar').getBoundingClientRect().bottom + 24;
  if (!here) {
    for (const el of body.querySelectorAll('[data-anchor]')) {
      if (el.getBoundingClientRect().top > line) break;
      here = el.dataset.anchor;
    }
  }
  for (const r of tr.querySelectorAll('.ft-outline .here')) r.classList.remove('here');
  if (!here) return;
  const row = tr.querySelector(`.ft-outline [data-goto="${CSS.escape(here)}"]`);
  if (!row) return;
  row.classList.add('here');
  if (row.offsetTop < tr.scrollTop + 24 || row.offsetTop > tr.scrollTop + tr.clientHeight - 48) {
    tr.scrollTop = row.offsetTop - tr.clientHeight / 3;
  }
}

let spyQueued = false;
window.addEventListener('scroll', () => {
  if (spyQueued) return;
  spyQueued = true;
  requestAnimationFrame(() => { spyQueued = false; spyOutline(); });
}, { passive: true });

// ---------------------------------------------------------------------------------------------
// Search

function searchDecls(q) {
  const t = q.trim().toLowerCase();
  if (!t) return [];
  const scored = [];
  for (const d of DB.decls) {
    if (d.kind === 'field' || d.kind === 'constructor') continue;
    const s = shortName(d.name).toLowerCase();
    const last = s.split('.').pop();
    let score = 0;
    if (last === t) score = 100;
    else if (last.startsWith(t)) score = 60;
    else if (s.includes(t)) score = 40;
    else if (d.doc.toLowerCase().includes(t)) score = 10;
    if (score) scored.push([score + (d.kind === 'theorem' ? 2 : 0) - s.length / 100, d]);
  }
  return scored.sort((a, b) => b[0] - a[0]).slice(0, 30).map((x) => x[1]);
}

function setupSearch() {
  const input = $('#search');
  const box = $('#search-results');
  let hits = [];
  let sel = 0;
  const draw = () => {
    box.innerHTML = hits.length
      ? hits.map((d, i) => `<button type="button" data-i="${i}" class="${i === sel ? 'sel' : ''}"><div class="r-name">${esc(shortName(d.name))} ${kindBadge(d)}</div><div class="r-doc">${esc((d.doc || '').split('\n')[0].slice(0, 140))}</div></button>`).join('')
      : '<div class="empty" style="padding:10px 12px">Nothing matches.</div>';
    box.hidden = !input.value.trim();
  };
  input.addEventListener('input', () => { hits = searchDecls(input.value); sel = 0; draw(); });
  input.addEventListener('keydown', (e) => {
    if (e.key === 'ArrowDown') { sel = Math.min(sel + 1, hits.length - 1); draw(); e.preventDefault(); }
    else if (e.key === 'ArrowUp') { sel = Math.max(sel - 1, 0); draw(); e.preventDefault(); }
    else if (e.key === 'Enter' && hits[sel]) { openDrawer(hits[sel].name); box.hidden = true; }
    else if (e.key === 'Escape') { box.hidden = true; input.blur(); }
  });
  box.addEventListener('click', (e) => {
    const b = e.target.closest('[data-i]');
    if (b) { openDrawer(hits[+b.dataset.i].name); box.hidden = true; }
  });
  document.addEventListener('click', (e) => { if (!e.target.closest('.search')) box.hidden = true; });
}

// ---------------------------------------------------------------------------------------------
// Wiring

// Pages that were merged into others, by their old names.
const MOVED = { deviations: 'scope', missing: 'scope' };

function route() {
  const hash = location.hash.slice(1);
  const slash = hash.indexOf('/');
  const head = slash < 0 ? hash : hash.slice(0, slash);
  const id = MOVED[head] || head;
  const page = id === 'map' || PAGES.find((p) => p.id === id) ? id : 'overview';
  if (page === 'explorer') parseExplorerRoute(slash < 0 ? null : hash.slice(slash + 1));
  $('#nav').dataset.open = 'false';
  showPage(page);
}

document.addEventListener('click', (e) => {
  const act = e.target.closest('[data-act]');
  if (act) {
    const drawer = $('#drawer');
    if (act.dataset.act === 'close') closeDrawer();
    else if (act.dataset.act === 'back') drawerBack();
    else if (act.dataset.act === 'module') {
      const d = DB.byName.get(drawer.dataset.current);
      closeDrawer();
      if (d) openModule(d.module, undefined, d.name);
    }
    return;
  }
  // the page list's headings, and the file tree: folders, the outline, and its button
  const toc = e.target.closest('[data-scroll]');
  if (toc) { navHeadings[+toc.dataset.scroll]?.scrollIntoView({ behavior: 'smooth', block: 'start' }); return; }
  const folder = e.target.closest('#ftree [data-folder]');
  if (folder) { toggleRow(folder); return; }
  const chev = e.target.closest('#ftree .ft-file.active > .chev');
  if (chev) { e.preventDefault(); toggleRow(chev.parentElement); return; }
  const go = e.target.closest('[data-goto]');
  if (go) { e.preventDefault(); goTo(go.dataset.goto); $('#nav').dataset.open = 'false'; return; }
  if (e.target.closest('[data-ft="collapse"]')) {
    explorer.open.clear();
    localSet('ex-open', '[]');
    renderTree();
    return;
  }
  const mod = e.target.closest('[data-module]');
  if (mod) { e.preventDefault(); openModule(mod.dataset.module, mod.dataset.spec ? true : undefined); return; }
  const ref = e.target.closest('[data-decl]');
  if (ref && DB.byName.has(ref.dataset.decl)) { e.preventDefault(); openDrawer(ref.dataset.decl); }
});
document.addEventListener('keydown', (e) => {
  const typing = ['INPUT', 'TEXTAREA'].includes(document.activeElement?.tagName);
  // Escape closes the help panel first, if it is open over the drawer
  if (e.key === 'Escape' && !$('#drawer').hidden && $('#help-pop').hidden) closeDrawer();
  if (e.key === 'ArrowLeft' && !$('#drawer').hidden && !typing && !e.altKey && !e.metaKey && !e.ctrlKey) {
    e.preventDefault();
    drawerBack();
  }
  if (e.key === '/' && !typing) { e.preventDefault(); $('#search').focus(); }
});
// The theme: the system's, until the reader picks one with the button of the top bar or `t`. The
// choice is kept in this browser, and `index.html` applies it before the page paints.
const darkQuery = window.matchMedia('(prefers-color-scheme: dark)');

function currentTheme() {
  return document.documentElement.dataset.theme || (darkQuery.matches ? 'dark' : 'light');
}

function showThemeButton() {
  const btn = $('#theme-btn');
  const dark = currentTheme() === 'dark';
  const label = dark ? 'Switch to light mode' : 'Switch to dark mode';
  btn.dataset.shows = dark ? 'dark' : 'light';
  btn.setAttribute('aria-label', label);
  btn.title = `${label} (t)`;
}

function toggleTheme() {
  const next = currentTheme() === 'dark' ? 'light' : 'dark';
  document.documentElement.dataset.theme = next;
  try { localStorage.setItem('theme', next); } catch (e) { /* not kept: private window */ }
  showThemeButton();
}

$('#theme-btn').addEventListener('click', toggleTheme);
darkQuery.addEventListener('change', showThemeButton);
document.addEventListener('keydown', (e) => {
  const typing = ['INPUT', 'TEXTAREA'].includes(document.activeElement?.tagName);
  if (e.key === 't' && !typing && !e.metaKey && !e.ctrlKey && !e.altKey) toggleTheme();
});
showThemeButton();

// The help panel: `pages/help.md`, opened from the `?` button of the top bar, on any page.
async function toggleHelp(open) {
  const pop = $('#help-pop');
  const btn = $('#help-btn');
  const show = open ?? pop.hidden;
  if (show && !pop.innerHTML) pop.innerHTML = md(preprocess(await pageText('help')));
  pop.hidden = !show;
  btn.setAttribute('aria-expanded', String(show));
}
$('#help-btn').addEventListener('click', (e) => { e.stopPropagation(); toggleHelp(); });
document.addEventListener('click', (e) => {
  const pop = $('#help-pop');
  if (pop.hidden) return;
  // a link inside the panel closes it once followed; a click outside closes it too
  if (!e.target.closest('#help-pop') || e.target.closest('a')) toggleHelp(false);
});
document.addEventListener('keydown', (e) => { if (e.key === 'Escape') toggleHelp(false); });
$('#menu-btn').addEventListener('click', () => {
  const nav = $('#nav');
  nav.dataset.open = nav.dataset.open === 'true' ? 'false' : 'true';
});
window.addEventListener('hashchange', route);

loadData().then(() => { setupSearch(); route(); }).catch((err) => {
  $('#main').innerHTML = `<div class="prose"><h1>The data did not load</h1><p>${esc(err.message)}</p></div>`;
});
