(function () {
  'use strict';

  const LABEL = {
    'infinite-grid': 'infinite grid', 'finite-grid': 'finite grid', 'torus': 'torus', 'cuboid': 'cuboid',
    'with-chirality': 'chirality', 'without-chirality': 'no chirality',
    'fsync': 'FSYNC', 'ssync': 'SSYNC', 'async': 'ASYNC',
    'perpetual-exploration': 'perpetual exploration',
    'human-only': 'Human only', 'human-led-ai-assisted': 'Human-led, AI helps', 'joint': 'Joint',
    'ai-led-human-guided': 'AI-led, human guides', 'ai-only': 'AI only, human prompts',
    'complete': 'complete', 'partial': 'partial', 'sketch': 'sketch', 'none': 'none',
  };
  const LEVELS = ['human-only', 'human-led-ai-assisted', 'joint', 'ai-led-human-guided', 'ai-only'];
  const lab = (v) => LABEL[v] || v;
  const esc = (s) => String(s == null ? '' : s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const $ = (s, el) => (el || document).querySelector(s);
  const SVG = 'http://www.w3.org/2000/svg';

  let DATA = [];
  let REPO = '';

  fetch('results.json', { cache: 'no-cache' }).then((r) => r.json()).then((d) => {
    const rank = { solved: 0, partial: 1, open: 2 };
    const saved = (r) => (r.bounds || []).reduce((s, b) => s + b.before.upper - b.after.upper, 0);
    DATA = d.results.sort((a, b) => (rank[a.status] - rank[b.status]) || (saved(b) - saved(a)));
    REPO = d.repo;
    if (REPO) { const a = $('#gh-link'); a.href = REPO; a.hidden = false; }
    tiles();
    sign();
    fillSelects();
    render();
    charts();
    $('#filters').addEventListener('input', render);
  }).catch(() => {
    $('#list').innerHTML = '<li class="empty">Could not load results.json. Build the site with <code>python tools/build_site.py</code>.</li>';
  });

  // ---------- helpers
  const proofLevel = (s) => (s === 'complete' ? 'full' : (s === 'partial' || s === 'sketch') ? 'half' : '');
  const fileUrl = (r, p) => 'results/' + r.id + '/' + p;
  const shortName = (r) => r.model.robots + ' robots · ' + lab(r.model.topology) + ' · ' + lab(r.model.chirality);
  const needs = (r) => ({
    human: r.proofs.human_readable.status !== 'complete',
    reader: !r.proofs.human_readable.reviewed_by_human,
    formal: r.proofs.formal.status !== 'complete',
  });

  // ---------- tiles
  function tiles() {
    const n = DATA.length;
    const solved = DATA.filter((r) => r.status === 'solved').length;
    const open = DATA.filter((r) => r.status === 'open').length;
    const formal = DATA.filter((r) => r.proofs.formal.status === 'complete').length;
    const read = DATA.filter((r) => r.proofs.human_readable.reviewed_by_human).length;
    // "saved": for each quantity, the sum over solved results of (upper bound before) - (upper bound after)
    const saved = (q) => DATA.filter((r) => r.status === 'solved')
      .reduce((s, r) => s + (r.bounds || []).filter((b) => b.quantity === q)
        .reduce((t, b) => t + b.before.upper - b.after.upper, 0), 0);
    const items = [
      [n, 'results', ''], [solved, 'solved', ''], [open, 'open problems', ''],
      [saved('colors'), 'colors saved', 'accent'], [saved('robots'), 'robots saved', 'accent'], [formal, 'formal proofs', ''], [read, 'proofs read by a human', ''],
    ];
    $('#tiles').innerHTML = items.map(([v, l, c]) =>
      '<div class="tile"><div class="n ' + c + '">' + v + '</div><div class="l">' + l + '</div></div>').join('');
  }

  // ---------- "days since the last new result" sign
  // A new result is any solved or partial result; its date is the `date` field of result.yml.
  // The count uses the visitor's clock, so it goes up every day without a rebuild.
  function sign() {
    const day = (d) => { const [y, m, dd] = String(d).split('-').map(Number); return Date.UTC(y, m - 1, dd) / 864e5; };
    const now = new Date();
    const today = Date.UTC(now.getFullYear(), now.getMonth(), now.getDate()) / 864e5;
    const found = DATA.filter((r) => r.status !== 'open' && /^\d{4}-\d{2}-\d{2}$/.test(r.date))
      .sort((a, b) => day(a.date) - day(b.date));
    if (!found.length) return;
    const last = found[found.length - 1];
    const days = Math.max(0, today - day(last.date));
    // record: the longest wait between two new results, or since the last one
    let record = days;
    for (let i = 1; i < found.length; i++) record = Math.max(record, day(found[i].date) - day(found[i - 1].date));
    const str = String(days).padStart(3, '0');
    const firstReal = str.length - String(days).length;
    $('#sign-digits').innerHTML = [...str].map((c, i) => '<span' + (i < firstReal ? ' class="lead"' : '') + '>' + c + '</span>').join('');
    const when = new Date(day(last.date) * 864e5).toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'UTC' });
    $('#sign-foot').innerHTML = 'Last: <a href="#' + esc(last.id) + '">' + esc(last.model.robots + ' robots, ' + last.model.colors + ' colors') + '</a>, ' + esc(when) +
      '<br>Record: ' + record + ' day' + (record === 1 ? '' : 's');
    const el = $('#sign');
    el.setAttribute('aria-label', days + ' days since the last new result by AI');
    el.hidden = false;
  }

  // ---------- filters
  function fillSelects() {
    const f = $('#filters');
    for (const key of ['topology', 'chirality']) {
      const vals = [...new Set(DATA.map((r) => r.model[key]))].sort();
      f.elements[key].insertAdjacentHTML('beforeend', vals.map((v) => '<option value="' + esc(v) + '">' + esc(lab(v)) + '</option>').join(''));
    }
  }

  function current() {
    const f = $('#filters').elements;
    return { status: f.status.value, topology: f.topology.value, chirality: f.chirality.value, needs: f.needs.value, q: f.q.value.trim().toLowerCase() };
  }

  function match(r, c) {
    if (c.status && r.status !== c.status) return false;
    if (c.topology && r.model.topology !== c.topology) return false;
    if (c.chirality && r.model.chirality !== c.chirality) return false;
    if (c.needs && !needs(r)[c.needs]) return false;
    if (c.q && !(r.title + ' ' + r.summary + ' ' + r.statement).toLowerCase().includes(c.q)) return false;
    return true;
  }

  // ---------- list
  function render() {
    const c = current();
    const rows = DATA.filter((r) => match(r, c));
    $('#count').textContent = rows.length + ' of ' + DATA.length + ' results';
    $('#empty').hidden = rows.length > 0;
    $('#list').innerHTML = rows.map(item).join('');
  }

  function item(r) {
    const m = r.model;
    const chips = [
      ['key', m.robots + ' robots'], ['key', m.colors + ' colors'], ['', lab(m.topology)], ['', lab(m.chirality)],
      ['', lab(m.synchrony)], ['', 'range ' + m.range],
    ].map(([k, t]) => '<span class="chip ' + k + '">' + esc(t) + '</span>').join('');
    const b = (r.bounds || [])[0];
    let bound = '';
    if (b) {
      bound = r.status === 'open'
        ? '<div class="big">' + b.after.lower + '–' + b.after.upper + '</div><div class="small">' + esc(b.quantity) + ', still open</div>'
        : '<div class="big"><s>' + b.before.upper + '</s><b>' + b.after.upper + '</b></div><div class="small">' + esc(b.quantity) + ', before → after</div>';
    }
    const p = r.proofs;
    const pf = (s, t) => '<span class="pf"><i class="box ' + proofLevel(s) + '"></i>' + t + '</span>';
    const proofrow = [
      pf(p.human_readable.status, 'Human-readable proof: ' + lab(p.human_readable.status)),
      pf(p.human_readable.reviewed_by_human ? 'complete' : 'none', p.human_readable.reviewed_by_human ? 'Read by a human' : 'Not yet read by a human'),
      pf(p.computer_check.status, 'Computer check: ' + lab(p.computer_check.status)),
      pf(p.formal.status, 'Formal proof: ' + (p.formal.status === 'complete' ? esc(p.formal.system) : lab(p.formal.status))),
    ].join('');
    return '<li class="item" id="' + esc(r.id) + '"><details><summary>' +
      '<span class="status ' + esc(r.status) + '">' + esc(r.status) + '</span>' +
      '<div><h3 class="title">' + esc(r.title) + '</h3><p class="summary">' + esc(r.summary) + '</p><div class="chips">' + chips + '</div>' + meta(r) + '</div>' +
      '<div class="bound">' + bound + '</div>' +
      '<div class="proofrow">' + proofrow + '</div>' +
      '<span class="more">Details</span>' +
      '</summary>' + detail(r) + '</details></li>';
  }

  function meta(r) {
    const models = (r.ai && r.ai.models) || [];
    const people = (r.people || []).map((x) => esc(x.name) + (x.role ? ' <span class="role">(' + esc(x.role) + ')</span>' : ''));
    const parts = [];
    if (models.length) parts.push('<span>' + esc(models.join(', ')) + '</span>');
    if (people.length) parts.push('<span>' + people.join(', ') + '</span>');
    parts.push('<span>' + esc(lab(r.human_involvement.level)) + '</span>');
    return '<p class="meta">' + parts.join('<i aria-hidden="true">·</i>') + '</p>';
  }

  function detail(r) {
    const m = r.model, p = r.proofs, q = r.question;
    const kv = (pairs) => '<dl class="kv">' + pairs.filter((x) => x[1] !== undefined && x[1] !== null && x[1] !== '')
      .map(([k, v]) => '<dt>' + esc(k) + '</dt><dd>' + esc(v) + '</dd>').join('') + '</dl>';
    const links = [];
    if (r.simulator_url) links.push('<a class="btn primary" href="' + esc(r.simulator_url) + '" target="_blank" rel="noopener">Run it in the simulator</a>');
    if (r.files && r.files.algorithm) links.push('<a class="btn" href="' + esc(fileUrl(r, r.files.algorithm)) + '">Rules</a>');
    if (p.human_readable.path) links.push('<a class="btn" href="' + esc(fileUrl(r, p.human_readable.path)) + '">Proof</a>');
    if (p.formal.path && !p.formal.path.endsWith('/')) {
      links.push('<a class="btn" href="' + esc(fileUrl(r, p.formal.path)) + '">Formal proof</a>');
    }
    if (REPO) links.push('<a class="btn" href="' + esc(REPO + '/tree/main/results/' + r.id) + '">Folder on GitHub</a>');
    const people = (r.people || []).map((x) => x.name + (x.role ? ' (' + x.role + ')' : '')).join(', ');
    const scale = LEVELS.map((l) => l === r.human_involvement.level ? '<b>' + esc(lab(l)) + '</b>' : esc(lab(l))).join(' · ');
    return '<div class="detail"><div>' +
      '<h4>Statement</h4><p class="statement">' + esc(r.statement) + '</p>' +
      '<h4>The question</h4><p>' + esc(q.asks || '') + '</p><p><small>' + esc(q.source) + '</small></p>' +
      (q.before ? kv([['Before', q.before], ['After', q.after]]) : '') +
      '<h4>Help wanted</h4><ul>' + (r.help_wanted || []).map((h) => '<li>' + esc(h) + '</li>').join('') + '</ul>' +
      '<div class="links">' + links.join('') + '</div>' +
      '</div><div>' +
      '<h4>Model</h4>' + kv([['task', lab(m.task)], ['synchrony', lab(m.synchrony)], ['topology', lab(m.topology)], ['chirality', lab(m.chirality)],
        ['opacity', m.opacity], ['colors', m.colors + ' (' + (m['colors-mode'] || '') + ')'], ['range', m.range], ['robots', m.robots],
        ['exclusive', m.exclusive === undefined ? '' : (m.exclusive ? 'yes' : 'no')],
        ['adversary rules', m.adversary_rules]]) +
      '<h4>Who did what</h4>' + kv([['found by', r.human_involvement.found_by], ['checked by', (r.human_involvement.checked_by || []).join(', ')],
        ['AI', (r.ai.models || []).join(', ')], ['tools', (r.ai.tools || []).join(', ')], ['people', people]]) +
      '<p style="font-size:13px;color:var(--muted);margin-top:8px">' + scale + '</p>' +
      '<h4>Proofs</h4>' + kv([['human-readable', lab(p.human_readable.status) + (p.human_readable.reviewed_by_human ? ', read by a human' : ', not yet read by a human')],
        ['computer check', lab(p.computer_check.status)], ['run', p.computer_check.command],
        ['formal', p.formal.status === 'complete' ? p.formal.system + ', axioms: ' + p.formal.axioms : lab(p.formal.status)],
        ['run formal proof', p.formal.command]]) +
      '<p style="font-size:13px;color:var(--muted);margin-top:8px">Authors of the original question informed: ' + (r.authors_informed ? 'yes' : 'not yet') + '</p>' +
      '</div></div>';
  }

  // ---------- tooltip
  const tip = $('#tip');
  function showTip(e, html) {
    tip.innerHTML = html; tip.hidden = false;
    const x = Math.min(e.clientX + 14, window.innerWidth - tip.offsetWidth - 8);
    const y = e.clientY + 16 + tip.offsetHeight > window.innerHeight ? e.clientY - tip.offsetHeight - 10 : e.clientY + 16;
    tip.style.left = x + 'px'; tip.style.top = y + 'px';
  }
  const hideTip = () => { tip.hidden = true; };

  function el(tag, attrs, parent) {
    const n = document.createElementNS(SVG, tag);
    for (const k in attrs) n.setAttribute(k, attrs[k]);
    if (parent) parent.appendChild(n);
    return n;
  }

  // ---------- charts
  function charts() {
    boundsChart();
    proofsChart();
    whoChart();
  }

  function boundsChart() {
    const rows = [];
    DATA.forEach((r) => (r.bounds || []).forEach((b) => rows.push({ r, b })));
    const W = 940, rowH = 46, top = 8, left = 260, right = 90;
    const H = top + rows.length * rowH + 28;
    const maxV = Math.max(...rows.map((x) => x.b.before.upper)) + 1;
    const x = (v) => left + (v / maxV) * (W - left - right);
    const svg = el('svg', { viewBox: '0 0 ' + W + ' ' + H, role: 'img', 'aria-label': 'Colors needed before and after each result' });
    const grid = el('g', { class: 'grid' }, svg), axis = el('g', { class: 'axis' }, svg);
    for (let v = 0; v <= maxV; v += 2) {
      el('line', { x1: x(v), x2: x(v), y1: top, y2: H - 22 }, grid);
      el('text', { x: x(v), y: H - 6, 'text-anchor': 'middle' }, axis).textContent = v;
    }
    rows.forEach(({ r, b }, i) => {
      const cy = top + i * rowH + rowH / 2;
      const g = el('g', {}, svg);
      el('text', { x: 0, y: cy + 4, 'font-size': 13.5, fill: 'var(--ink)' }, g).textContent = shortName(r) + (b.quantity === 'colors' ? '' : ' (' + b.quantity + ')');
      // open gap between lower and upper bound
      if (b.after.upper > b.after.lower) {
        el('rect', { x: x(b.after.lower), y: cy - 6, width: x(b.after.upper) - x(b.after.lower), height: 12, rx: 3, fill: 'var(--accent-soft)' }, g);
      }
      if (b.before.upper !== b.after.upper) {
        el('line', { x1: x(b.after.upper) + 8, x2: x(b.before.upper) - 8, y1: cy, y2: cy, stroke: 'var(--gray-mark)', 'stroke-width': 2, 'stroke-dasharray': '3 3' }, g);
        el('circle', { cx: x(b.before.upper), cy, r: 6, fill: 'var(--panel)', stroke: 'var(--gray-mark)', 'stroke-width': 2 }, g);
      }
      el('line', { x1: x(b.after.lower), x2: x(b.after.lower), y1: cy - 10, y2: cy + 10, stroke: 'var(--ink)', 'stroke-width': 2, 'stroke-linecap': 'round' }, g);
      el('circle', { cx: x(b.after.upper), cy, r: 6.5, fill: 'var(--accent)', stroke: 'var(--panel)', 'stroke-width': 2 }, g);
      const lbl = r.status === 'open' ? b.after.lower + '–' + b.after.upper + ', open'
        : (b.before.upper !== b.after.upper ? b.before.upper + ' → ' + b.after.upper : String(b.after.upper));
      el('text', { x: W - right + 14, y: cy + 4, 'font-size': 13, fill: 'var(--ink-2)' }, g).textContent = lbl;
      const hit = el('rect', { class: 'hit', x: 0, y: cy - rowH / 2, width: W, height: rowH }, svg);
      const html = '<b>' + esc(r.title) + '</b><br>Before: ' + b.before.lower + ' to ' + b.before.upper + ' ' + esc(b.quantity) + '<br>After: ' +
        b.after.lower + ' to ' + b.after.upper + ' ' + esc(b.quantity) + (b.source ? '<br><span style="opacity:.75">Before: ' + esc(b.source) + '</span>' : '');
      hit.addEventListener('mousemove', (e) => showTip(e, html));
      hit.addEventListener('mouseleave', hideTip);
    });
    const fig = $('#chart-bounds');
    fig.appendChild(svg);
    fig.insertAdjacentHTML('beforeend', '<div class="legend">' +
      '<span><svg width="14" height="14"><circle cx="7" cy="7" r="5" fill="none" stroke="#8a857c" stroke-width="2"/></svg>best algorithm before</span>' +
      '<span><svg width="14" height="14"><circle cx="7" cy="7" r="5.5" fill="#c2410c"/></svg>best algorithm now</span>' +
      '<span><svg width="10" height="14"><line x1="5" x2="5" y1="2" y2="12" stroke="#1c1b19" stroke-width="2" stroke-linecap="round"/></svg>proved lower bound</span>' +
      '<span><svg width="18" height="14"><rect x="1" y="4" width="16" height="6" rx="2" fill="#f6e3d6"/></svg>still open</span></div>');
  }

  function proofsChart() {
    const cols = [
      ['Human proof', (r) => r.proofs.human_readable.status],
      ['Read by a human', (r) => (r.proofs.human_readable.reviewed_by_human ? 'complete' : 'none')],
      ['Computer', (r) => r.proofs.computer_check.status],
      ['Formal', (r) => r.proofs.formal.status],
    ];
    const head = '<tr><th scope="col"><span class="vh">Result</span></th>' + cols.map((c) => '<th scope="col">' + c[0] + '</th>').join('') + '</tr>';
    const body = DATA.map((r) => '<tr><th scope="row"><a href="#' + esc(r.id) + '">' + esc(r.model.robots + ' robots, ' + r.model.colors + ' colors') +
      '</a><small>' + esc(lab(r.model.topology)) + '</small></th>' +
      cols.map((c) => { const s = c[1](r); return '<td><i class="box ' + proofLevel(s) + '" title="' + esc(lab(s)) + '"></i><span class="vh">' + esc(lab(s)) + '</span></td>'; }).join('') + '</tr>').join('');
    $('#chart-proofs').insertAdjacentHTML('beforeend', '<table class="matrix">' + head + body + '</table>' +
      '<div class="legend"><span><i class="box full"></i>done</span><span><i class="box half"></i>partial or sketch</span><span><i class="box"></i>missing</span></div>');
  }

  function whoChart() {
    const counts = LEVELS.map((l) => DATA.filter((r) => r.human_involvement.level === l).length);
    const W = 440, H = 190, top = 18, bottom = 44, max = Math.max(1, ...counts);
    const bw = (W - 20) / LEVELS.length;
    const svg = el('svg', { viewBox: '0 0 ' + W + ' ' + H, role: 'img', 'aria-label': 'Number of results by human involvement' });
    el('line', { x1: 0, x2: W, y1: H - bottom, y2: H - bottom, stroke: 'var(--rule-2)' }, svg);
    LEVELS.forEach((l, i) => {
      const h = (counts[i] / max) * (H - top - bottom);
      const cx = 10 + i * bw + bw / 2;
      if (counts[i] > 0) {
        el('rect', { x: cx - 18, y: H - bottom - h, width: 36, height: h, rx: 4, fill: 'var(--accent)' }, svg);
        el('rect', { x: cx - 18, y: H - bottom - Math.min(4, h), width: 36, height: Math.min(4, h), fill: 'var(--accent)' }, svg);
      }
      el('text', { x: cx, y: H - bottom - h - 6, 'text-anchor': 'middle', 'font-size': 13, fill: 'var(--ink)' }, svg).textContent = counts[i];
      const words = lab(l).split(', ');
      words.forEach((w, k) => { el('text', { x: cx, y: H - bottom + 16 + k * 14, 'text-anchor': 'middle', 'font-size': 11.5, fill: 'var(--muted)' }, svg).textContent = w + (k < words.length - 1 ? ',' : ''); });
      const hit = el('rect', { class: 'hit', x: cx - bw / 2, y: 0, width: bw, height: H }, svg);
      hit.addEventListener('mousemove', (e) => showTip(e, '<b>' + esc(lab(l)) + '</b><br>' + counts[i] + ' result' + (counts[i] === 1 ? '' : 's')));
      hit.addEventListener('mouseleave', hideTip);
    });
    $('#chart-who').appendChild(svg);
  }
})();
