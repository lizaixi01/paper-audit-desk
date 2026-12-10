(() => {
  const D = window.DESK;
  D.mount();

  document.addEventListener('click', e => {
    const btn = e.target.closest('[data-copy]');
    if (!btn) return;
    const source = document.querySelector(btn.dataset.copy);
    if (!source) return;
    D.copy(String(source.textContent || '').trim(), '已复制 prompt，粘贴给你的 AI');
  });

  D.load(['overview', 'directions']).then(d => {
    D.updated(d.overview);
    (d.directions || []).forEach(dir => {
      document.querySelectorAll('[data-open="' + dir.id + '"]').forEach(n => { n.textContent = dir.open; });
    });
  });
})();