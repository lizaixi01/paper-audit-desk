(async () => {
  const D = window.DESK;
  D.mount();
  const d = await D.load(['findings', 'lean_queue', 'claims', 'tasks', 'papers', 'overview']);
  if (!d.findings || !d.lean_queue) { D.fail(); return; }
  const ctx = D.setContext(d);
  const findings = d.findings || [];
  const queue = d.lean_queue || [];
  const updated = document.getElementById('updated');
  if (updated) updated.textContent = (d.overview || {}).updated || '—';
  const dispute = document.getElementById('dispute');
  if (dispute) dispute.href = D.NEW_ISSUE + '?title=' + encodeURIComponent('[异议] ') + '&body=' + encodeURIComponent('对哪一条（论文编号 + 结论编号）有异议，理由和依据：\n\n');

  const LEAN = {
    queued: ['排队等 Lean 核实', 'warning'],
    in_progress: ['Lean 核实中', 'warning'],
    lean_confirmed: ['Lean 确认', 'danger'],
    claim_holds: ['原结论成立，线索不成立', 'neutral'],
    formalisations_disagree: ['两份形式化不一致，待人工看', 'warning'],
    formalisation_gap: ['反例落在论文没打算覆盖的情形', 'neutral'],
    unformalisable: ['暂时无法形式化', 'neutral'],
    not_formalised: ['未能形式化', 'neutral'],
  };
  const STEPS = [['lean', 'Lean 证伪'], ['python', 'Python 独立重算'], ['version', '核对 arXiv 最新版'], ['human', '人工核实'], ['author', '联系作者']];
  const progress = checks => '<p class="steps">' + STEPS.map(([k, n]) => {
    const on = checks && checks[k];
    return '<span class="' + (on ? 'ok' : 'no') + '">' + (on ? '✓' : '○') + ' ' + n + '</span>';
  }).join('') + '</p>';

  const confirmedMap = new Map();
  findings.forEach(f => confirmedMap.set(f.paper, f));
  const leanConfirmed = queue.filter(x => x.lean && x.lean.status === 'lean_confirmed' && !confirmedMap.has(x.paper));
  const confirmed = [
    ...findings.map(f => ({ kind: 'finding', paper: f.paper, title: f.title, text: f.text, checks: f.checks, script: f.script })),
    ...leanConfirmed.map(x => ({ kind: 'lean', paper: x.paper, title: ctx.titles[x.paper] || '', label: x.label, detail: x.lean.detail, checks: x.lean.checks, version: x.lean.version, users: x.users })),
  ];

  const row = f => {
    const body = f.kind === 'finding'
      ? '<p>' + D.esc(f.text || '') + '</p>' + progress(f.checks) +
        D.links(f.paper, f.script ? '<a href="scripts/' + encodeURIComponent(f.script) + '" target="_blank" rel="noopener">验算脚本</a>' : '')
      : '<p>' + D.esc(f.detail || '') + '</p>' + progress(f.checks) +
        '<p class="hint">线索来自 ' + (f.users || []).map(u => '@' + D.esc(u)).join('、') + '（交叉一致）' + (f.version ? ' · 核对版本 ' + D.esc(f.version) : '') + '</p>' + D.links(f.paper);
    return '<details class="f" id="p-' + D.esc(f.paper) + '"><summary><span class="mono">' + D.esc(f.paper) + '</span><span>' + D.esc(f.title || '') + (f.label ? ' · ' + D.esc(f.label) : '') + '</span>' + D.tag('Lean 确认', 'danger') + '</summary><div class="body">' + body + '</div></details>';
  };
  document.getElementById('found').innerHTML = confirmed.length ? confirmed.map(row).join('') : '<div class="empty">还没有经 Lean 确认的问题。</div>';
  document.getElementById('found-hint').textContent = confirmed.length + ' 篇 · 点一条展开看核实进度';

  const leads = queue.filter(x => ['queued', 'in_progress'].includes((x.lean || {}).status));
  const byPaper = new Map();
  leads.forEach(x => {
    let g = byPaper.get(x.paper);
    if (!g) { g = { paper: x.paper, items: [], users: new Set() }; byPaper.set(x.paper, g); }
    g.items.push(x);
    (x.users || []).forEach(u => g.users.add(u));
  });
  const groups = [...byPaper.values()].sort((a, b) => b.items.length - a.items.length || a.paper.localeCompare(b.paper));
  const leadRow = g => {
    const queued = g.items.filter(x => (x.lean || {}).status === 'queued').length;
    const running = g.items.filter(x => (x.lean || {}).status === 'in_progress').length;
    const badge = running ? (queued ? queued + ' 排队 · ' + running + ' 核实中' : running + ' 条核实中') : queued + ' 条排队';
    const items = g.items.map(x => {
      const [label, variant] = LEAN[(x.lean || {}).status] || LEAN.queued;
      const issues = x.issues && x.issues.length ? ' · ' + x.issues.map(n => '<a href="https://github.com/' + D.REPO + '/issues/' + encodeURIComponent(n) + '" target="_blank" rel="noopener">#' + D.esc(n) + '</a>').join('、') : '';
      return '<li>' + D.esc(x.label) + ' ' + D.tag(label, variant) + ' <span class="hint">参与者标注：' + D.esc(x.severity || '未标注') + issues + '</span></li>';
    }).join('');
    return '<details class="f peer"><summary><span class="mono">' + D.esc(g.paper) + '</span><span>' + D.esc(ctx.titles[g.paper] || '') + (g.items.length > 1 ? ' · ' + g.items.length + ' 条' : '') + '</span>' + D.tag(badge, 'warning') + '</summary>' +
      '<div class="body"><p class="hint">' + [...g.users].map(u => '@' + D.esc(u)).join('、') + ' 各自独立判 fail；这只是线索，不代表论文有错。</p><ul>' + items + '</ul>' + D.links(g.paper) + '</div></details>';
  };
  const leadBox = document.getElementById('leads');
  let leadShown = 10;
  const drawLeads = () => {
    if (!groups.length) { leadBox.innerHTML = '<div class="empty">还没有待核实的线索。</div>'; return; }
    const rest = groups.length - leadShown;
    leadBox.innerHTML = groups.slice(0, leadShown).map(leadRow).join('') +
      (rest > 0 ? '<div class="more-row"><button class="btn" type="button" id="leads-more">显示更多（还有 ' + rest + ' 篇）</button></div>' : '');
    const btn = document.getElementById('leads-more');
    if (btn) btn.addEventListener('click', () => { leadShown += 10; drawLeads(); });
  };
  drawLeads();
  const queued = leads.filter(x => (x.lean || {}).status === 'queued').length;
  const running = leads.filter(x => (x.lean || {}).status === 'in_progress').length;
  document.getElementById('leads-hint').textContent = groups.length + ' 篇 · ' + leads.length + ' 条 · 排队 ' + queued + ' · 核实中 ' + running;

  document.getElementById('kpis').innerHTML = [
    ['red', new Set(confirmed.map(f => f.paper)).size, '篇经 Lean 确认有问题'],
    ['', groups.length, '篇有待核实线索'],
    ['', leads.length, '条线索待 Lean 核实'],
    ['', running, '条 Lean 核实中'],
  ].map(([c, n, t]) => '<div class="kpi ' + c + '"><b>' + (n || 0) + '</b><span>' + t + '</span></div>').join('');

  D.tex(document.body);
  if (location.hash) {
    const el = document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (el && el.tagName === 'DETAILS') el.open = true;
  }
})();