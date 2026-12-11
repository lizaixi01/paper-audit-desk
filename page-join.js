(() => {
  const D = window.DESK;

  // [data-copy] 已在 site-core.js 统一代理（所有页面共用），这里只填方向数字和 Lean 任务数
  D.start(['overview', 'directions', 'lean', 'tasks', 'claims'], ['directions'], d => {
    (d.directions || []).forEach(dir => {
      document.querySelectorAll('[data-open]').forEach(n => {
        if (n.dataset.open === dir.id) n.textContent = dir.open;
      });
    });
    const lc = (d.lean || {}).claims || {}, claims = Object.values(lc);
    const own = (a, b) => String((a || {}).user || '').toLowerCase() === String((b || {}).user || '').toLowerCase();
    const secondDone = c => (c.equiv || []).some(e => lc[e.other] && lc[e.other].status !== 'retired' && !own(lc[e.other], c));
    const counts = {
      second: claims.filter(c => c.status === 'refuted' && !secondDone(c)).length,
      // 冻结 7 天后才对所有人开放（之前只有形式化者能证明或证伪）
      frozen: claims.filter(c => c.status === 'frozen' && (!c.frozen_at || Date.now() - Date.parse(c.frozen_at) > 7 * 864e5)).length,
    };
    document.querySelectorAll('[data-lean]').forEach(n => { n.textContent = counts[n.dataset.lean]; });

    /* 赏金榜：和概览页同一排序（有历史线索的先，其次引用数） */
    const claimsBy = d.claims || {}, box = document.getElementById('bounty');
    const byFame = (d.tasks || []).filter(t => D.isOpen(t.id) && !t.skip_reports)
      .sort((a, b) => D.leadRank(a.id) - D.leadRank(b.id) || (b.citations || 0) - (a.citations || 0));
    if (box) box.innerHTML = byFame.length ? byFame.slice(0, 8).map(t => {
      const m = D.bountyOf(t.citations), c = claimsBy[t.id];
      const tail = c && (c.leads || []).length ? D.tag('历史线索 ' + c.leads.length + ' 条', 'danger') : m > 1 ? D.tag('赏金 ×' + m, 'warning') : D.tag('可领取', 'success');
      return D.prow({ id: t.id, title: t.title, cites: t.citations || 0, tail,
        act: '<button class="btn tiny" type="button" data-claim="' + D.esc(t.id) + '" aria-haspopup="dialog" title="拿到这题的领题 prompt，交给 AI 形式化">领题 prompt</button>' });
    }).join('') : '<div class="empty">待领池空了。</div>';
  });
})();
