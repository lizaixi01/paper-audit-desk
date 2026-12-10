(async () => {
  const D = window.DESK;
  D.mount();
  const $ = id => document.getElementById(id);

  const d = await D.load(['papers', 'submissions', 'tasks', 'claims', 'overview', 'directions']);
  if (!d.papers) { D.fail(); return; }
  const ctx = D.setContext(d);
  const papers = d.papers, subs = d.submissions || [], tasks = d.tasks || [], claims = d.claims || {};
  if ($('updated')) $('updated').textContent = (d.overview || {}).updated || '—';

  const SEV = { '实质性': 3, '轻微': 2, '笔误': 1 };
  const peerMap = {};
  subs.filter(x => x.status !== 'rejected' && (x.confirmed || []).length).forEach(x => {
    const g = peerMap[x.paper] || (peerMap[x.paper] = { paper: x.paper, users: new Set(), items: {} });
    g.users.add(x.user);
    x.confirmed.forEach(c => {
      const old = g.items[c.label];
      if (!old || (SEV[c.severity] || 0) < (SEV[old] || 0)) g.items[c.label] = c.severity;
    });
  });
  const peers = Object.values(peerMap).map(g => ({ ...g, users: [...g.users], top: Math.max(...Object.values(g.items).map(v => SEV[v] || 0)) }))
    .sort((a, b) => b.top - a.top || Object.keys(b.items).length - Object.keys(a.items).length);
  const peerOf = Object.fromEntries(peers.map(g => [g.paper, g]));

  const subsOf = {};
  subs.forEach(x => (subsOf[x.paper] = subsOf[x.paper] || []).push(x));
  const citeOf = Object.fromEntries([...tasks, ...papers].filter(t => t.citations != null).map(t => [t.id, t.citations]));

  const resRows = [
    ...papers.map(p => ({ id: p.id, title: p.title, kind: 'ours', p })),
    ...Object.keys(subsOf).filter(id => !papers.some(p => p.id === id) && subsOf[id].some(x => x.status !== 'rejected')).map(id => ({ id, title: ctx.titles[id] || '', kind: 'peer' })),
  ].map(r => ({ ...r, cites: citeOf[r.id] })).sort((a, b) => (b.cites == null ? -1 : b.cites) - (a.cites == null ? -1 : a.cites));

  const resTag = r => {
    if (r.kind === 'ours' && r.p.substantive) return D.tag('实质性问题', 'danger');
    if (peerOf[r.id]) return D.tag('线索 · 待核实', 'warning');
    if (r.kind === 'ours') return r.p.pending ? D.tag(r.p.pending + ' 条待复核', 'warning') : D.tag('已审计', 'neutral');
    const ss = (subsOf[r.id] || []).filter(x => x.status !== 'rejected');
    if (ss.some(x => x.status === 'needs_check') || (claims[r.id] || {}).status === 'check') return D.tag('等交叉复核', 'warning');
    return ss.some(x => x.fails) ? D.tag('fail 未获第二人一致', 'neutral') : D.tag('未发现问题', 'success');
  };
  const isBad = r => (r.kind === 'ours' && r.p.substantive) || !!peerOf[r.id];
  const FILTERS = [['all', '全部'], ['bad', '有问题或线索'], ['ours', '内部审计'], ['peer', '参与者提交']];
  const pass = (k, r) => k === 'all' || (k === 'bad' ? isBad(r) : r.kind === k);

  let tab = 'all', q = '', shown = 50;
  const list = $('res'), filterBox = $('res-filters'), count = $('res-count'), moreRow = $('res-more-row'), more = $('res-more');
  const row = r => '<button class="prow" type="button" data-paper="' + D.esc(r.id) + '"><span class="mono">' + D.esc(r.id) + '</span><span class="t">' + D.esc(r.title || '（标题待补）') + '</span><span class="cites">引用 ' + (r.cites == null ? '?' : r.cites) + '</span>' + resTag(r) + '</button>';

  function render() {
    const hits = resRows.filter(r => pass(tab, r) && [r.id, r.title || '', ...(subsOf[r.id] || []).map(x => x.user)].join(' ').toLowerCase().includes(q));
    list.innerHTML = hits.length ? hits.slice(0, shown).map(row).join('') : '<div class="empty">没有匹配的论文。</div>';
    filterBox.innerHTML = FILTERS.map(([k, n]) => '<button class="chip" type="button" data-filter="' + k + '" aria-pressed="' + (k === tab) + '">' + n + ' ' + resRows.filter(r => pass(k, r)).length + '</button>').join('');
    count.textContent = '共 ' + hits.length + ' 篇' + (hits.length > shown ? '，显示前 ' + shown + ' 篇' : '');
    moreRow.hidden = hits.length <= shown;
    more.textContent = '显示更多（还有 ' + (hits.length - shown) + ' 篇）';
    D.tex(list);
  }

  $('res-search').addEventListener('input', e => {
    q = String(e.target.value || '').trim().toLowerCase().replace(/^@/, '');
    shown = 50;
    render();
  });
  filterBox.addEventListener('click', e => {
    const b = e.target.closest('[data-filter]');
    if (!b) return;
    tab = b.dataset.filter;
    shown = 50;
    render();
  });
  more.addEventListener('click', () => { shown += 50; render(); });
  render();
  D.deepLink();

  /* 定理库：打开标签页时才加载 */
  const K = { proved: ['证明', 'ok'], disproved: ['证伪', 'red'], definition: ['定义', ''] };
  const LIB_FILTERS = [['all', '全部', () => true], ['proved', '证明', r => r.kind === 'proved'], ['disproved', '证伪', r => r.kind === 'disproved'], ['definition', '定义', r => r.kind === 'definition'], ['paper', '来自论文', r => !!r.paper]];
  let lib = null, libKind = 'all', libQ = '';

  const libRow = r => {
    const kindName = (K[r.kind] || [r.kind, ''])[0], kindCls = (K[r.kind] || [r.kind, ''])[1] || '';
    return '<details class="librow"><summary><span class="n">' + D.esc(r.name) + '</span>' +
      (r.origin && r.origin !== kindName ? '<span class="tag">' + D.esc(r.origin) + '</span>' : '<span></span>') +
      '<span class="tag ' + kindCls + '">' + D.esc(kindName) + '</span></summary>' +
      '<div class="b">' + (r.informal ? '<div>' + D.esc(r.informal) + '</div>' : '') + '<pre>' + D.esc(r.statement) + '</pre>' +
      (r.paper ? '<button class="linkbtn" type="button" data-paper="' + D.esc(r.paper) + '">论文 ' + D.esc(r.paper) + '</button> · ' : '') +
      '<a class="linkbtn" href="https://github.com/' + D.LIB_REPO + '/blob/main/lean/Mathlib2/Shard/' + encodeURIComponent(r.shard) + '.lean" target="_blank" rel="noopener">Lean 源码（' + D.esc(r.shard) + '）</a> · 入库 ' + D.esc(r.at) + '</div></details>';
  };
  function renderLib() {
    const cur = LIB_FILTERS.find(x => x[0] === libKind) || LIB_FILTERS[0];
    const hits = lib.filter(r => cur[2](r) && (!libQ || [r.name, r.statement, r.informal, r.paper].join(' ').toLowerCase().includes(libQ)));
    $('lib').innerHTML = hits.length ? hits.slice(0, 200).map(libRow).join('') + (hits.length > 200 ? '<div class="empty">共 ' + hits.length + ' 条，只显示前 200 条，用搜索缩小范围。</div>' : '') : '<div class="empty">没有匹配的定理。</div>';
    $('lib-filters').innerHTML = LIB_FILTERS.map(([k, n, g]) => '<button class="chip" type="button" data-libfilter="' + k + '" aria-pressed="' + (k === libKind) + '">' + n + ' ' + lib.filter(g).length + '</button>').join('');
    $('lib-count').textContent = '共 ' + hits.length + ' 条';
  }
  async function ensureLib() {
    if (lib) { renderLib(); return; }
    $('lib').innerHTML = '<div class="empty">正在加载…</div>';
    lib = (await D.get('library')) || [];
    renderLib();
  }
  $('lib-filters').addEventListener('click', e => {
    const b = e.target.closest('[data-libfilter]');
    if (!b) return;
    libKind = b.dataset.libfilter;
    renderLib();
  });
  $('lib-search').addEventListener('input', e => { libQ = String(e.target.value || '').trim().toLowerCase(); renderLib(); });
  $('tabs').addEventListener('wa-tab-show', e => { if (e.detail && e.detail.name === 'lib') ensureLib(); });
})();