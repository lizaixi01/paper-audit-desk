(() => {
  const D = window.DESK;

  // [data-copy] 已在 site-core.js 统一代理（所有页面共用），这里只填方向数字和 Lean 任务数
  D.start(['overview', 'directions', 'lean'], ['directions'], d => {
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
      frozen: claims.filter(c => c.status === 'frozen').length,
      pending: claims.filter(c => c.status === 'pending').length,
    };
    document.querySelectorAll('[data-lean]').forEach(n => { n.textContent = counts[n.dataset.lean]; });
  });
})();
