(() => {
  const D = window.DESK;

  document.addEventListener('click', e => {
    const btn = e.target.closest('[data-copy]');
    if (!btn) return;
    const source = document.querySelector(btn.dataset.copy);
    if (!source) return;
    D.copy(String(source.textContent || '').trim(), '已复制 prompt，粘贴给你的 AI');
  });

  D.start(['overview', 'directions'], ['directions'], d => {
    (d.directions || []).forEach(dir => {
      document.querySelectorAll('[data-open]').forEach(n => {
        if (n.dataset.open === dir.id) n.textContent = dir.open;
      });
    });
  });
})();
