(() => {
  const D = window.DESK;
  const $ = id => document.getElementById(id);

  D.start(['papers', 'submissions', 'tasks', 'claims', 'overview', 'directions'], ['papers', 'submissions', 'tasks', 'claims'], () => {
    const ctx = D.ctx, papers = ctx.papers, subs = ctx.subs, tasks = ctx.tasks, claims = ctx.claims;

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
    const knownIds = new Set([...tasks, ...papers].map(t => t.id));

    const resRows = [
      ...papers.map(p => ({ id: p.id, title: p.title, kind: 'ours', p })),
      ...Object.keys(subsOf).filter(id => !papers.some(p => p.id === id) && subsOf[id].some(x => x.status !== 'rejected')).map(id => ({ id, title: ctx.titles[id] || '', kind: 'peer' })),
    ].map(r => ({ ...r, cites: citeOf[r.id] })).sort((a, b) => (b.cites == null ? -1 : b.cites) - (a.cites == null ? -1 : a.cites));

    const resTag = r => {
      if (r.kind === 'ours' && r.p.substantive) return D.tag('实质性问题', 'danger');
      if (peerOf[r.id]) return D.tag('历史线索 · 待 Lean 形式化', 'warning');
      if (r.kind === 'ours') return r.p.pending ? D.tag(r.p.pending + ' 条待复核', 'warning') : D.tag('已审计', 'neutral');
      const ss = (subsOf[r.id] || []).filter(x => x.status !== 'rejected');
      if (ss.some(x => x.status === 'needs_check') || (claims[r.id] || {}).status === 'check') return D.tag('等交叉复核', 'warning');
      return ss.some(x => x.fails) ? D.tag('fail 未获第二人一致', 'neutral') : D.tag('未发现问题', 'success');
    };
    const isBad = r => (r.kind === 'ours' && r.p.substantive) || !!peerOf[r.id];
    const FILTERS = [['all', '全部'], ['bad', '有问题或历史线索'], ['ours', '内部审计'], ['peer', '参与者提交']];
    const pass = (k, r) => k === 'all' || (k === 'bad' ? isBad(r) : r.kind === k);

    let tab = 'all', q = '';
    const list = $('res'), filterBox = $('res-filters');
    const row = r => D.prow({ id: r.id, title: r.title, cites: r.cites == null ? '?' : r.cites, tail: resTag(r) });
    const pager = D.paginate(list, row, { unit: '篇' });

    function render() {
      const hits = resRows.filter(r => pass(tab, r) && [r.id, r.title || '', ...(subsOf[r.id] || []).map(x => x.user)].join(' ').toLowerCase().includes(q));
      pager.set(hits);
      D.chips(filterBox, FILTERS.map(([key, label]) => [key, label, resRows.filter(r => pass(key, r)).length]), tab, key => { tab = key; render(); });
    }

    D.input($('res-search'), v => { q = D.term(v); render(); }, 120);
    render();
    D.deepLink();

    /* 定理库：打开标签页时才加载 */
    const KIND = { proved: ['证明', 'success'], disproved: ['证伪', 'danger'], definition: ['定义', 'neutral'] };
    const LIB_FILTERS = [['all', '全部', () => true], ['proved', '证明', r => r.kind === 'proved'], ['disproved', '证伪', r => r.kind === 'disproved'], ['definition', '定义', r => r.kind === 'definition'], ['paper', '来自论文', r => !!r.paper]];
    let lib = null, libState = 'idle', libKind = 'all', libQ = '';

    const libRow = r => {
      const kind = KIND[r.kind] || [r.kind, 'neutral'];
      const paper = r.paper && knownIds.has(r.paper)
        ? '<button class="linkbtn" type="button" data-paper="' + D.esc(r.paper) + '">论文 ' + D.esc(r.paper) + '</button> · '
        : r.paper ? '<span class="mono">论文 ' + D.esc(r.paper) + '</span> · ' : '';
      return '<details class="librow"><summary><span class="n">' + D.esc(r.name) + '</span>' +
        (r.origin && r.origin !== kind[0] ? D.tag(r.origin, 'neutral') : '<span></span>') +
        D.tag(kind[0], kind[1]) + '</summary>' +
        '<div class="b">' + (r.informal ? '<div>' + D.esc(r.informal) + '</div>' : '') + '<pre>' + D.esc(r.statement) + '</pre>' +
        paper +
        '<a class="linkbtn" href="https://github.com/' + D.LIB_REPO + '/blob/main/lean/Mathlib2/Shard/' + encodeURIComponent(r.shard) + '.lean" target="_blank" rel="noopener">Lean 源码（' + D.esc(r.shard) + '）</a> · 入库 ' + D.esc(r.at) + '</div></details>';
    };
    let libPager = null;
    function renderLib() {
      if (!lib) return;
      if (!libPager) libPager = D.paginate($('lib'), libRow, { unit: '条', empty: '没有匹配的定理。' });
      const cur = LIB_FILTERS.find(x => x[0] === libKind) || LIB_FILTERS[0];
      const hits = lib.filter(r => cur[2](r) && (!libQ || [r.name, r.statement, r.informal, r.paper].join(' ').toLowerCase().includes(libQ)));
      libPager.set(hits);
      D.chips($('lib-filters'), LIB_FILTERS.map(([key, label, fn]) => [key, label, lib.filter(fn).length]), libKind, key => { libKind = key; renderLib(); });
    }
    const LIB_TIMEOUT = 15000;
    let libSeq = 0;
    async function ensureLib() {
      if (libState === 'ready') { renderLib(); return; }
      if (libState === 'loading') return;
      libState = 'loading';
      const seq = ++libSeq;
      const box = $('lib');
      if (libPager) libPager.set([]);
      box.innerHTML = '<div class="empty">正在加载…</div>';
      const timer = setTimeout(() => {
        if (seq !== libSeq || libState !== 'loading') return;
        libSeq++;
        libState = 'error';
        box.innerHTML = '<div class="empty">定理库加载超时。<button class="btn" type="button" data-libretry>重试</button></div>';
      }, LIB_TIMEOUT);
      const data = await D.get('library');
      clearTimeout(timer);
      if (seq !== libSeq) return;
      if (!Array.isArray(data)) {
        libState = 'error';
        if (libPager) libPager.set([]);
        box.innerHTML = '<div class="empty">定理库加载失败。<button class="btn" type="button" data-libretry>重试</button></div>';
        return;
      }
      lib = data; libState = 'ready'; renderLib();
    }
    $('lib').addEventListener('click', e => {
      if (!e.target.closest('[data-libretry]')) return;
      libState = 'idle'; lib = null; ensureLib();
    });
    D.input($('lib-search'), v => { libQ = D.term(v); if (libState === 'ready') renderLib(); }, 120);
    $('tabs').addEventListener('wa-tab-show', e => { if (e.detail && e.detail.name === 'lib') ensureLib(); });
    if (document.querySelector('wa-tab[panel="lib"]')?.active) ensureLib();
  });
})();