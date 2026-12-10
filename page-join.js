(() => {
  const D = window.DESK;

  // [data-copy] 已在 site-core.js 统一代理（所有页面共用），这里只填方向数字
  D.start(['overview', 'directions'], ['directions'], d => {
    (d.directions || []).forEach(dir => {
      document.querySelectorAll('[data-open]').forEach(n => {
        if (n.dataset.open === dir.id) n.textContent = dir.open;
      });
    });
  });
})();
