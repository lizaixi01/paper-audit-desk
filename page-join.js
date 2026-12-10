(() => {
  const D = window.DESK;
  D.mount();

  const local = location.origin + location.pathname.replace(/[^/]*$/, '');
  const prod = 'https://lizaixi01.github.io/paper-audit-desk/';
  if (local !== prod) {
    document.querySelectorAll('.join-prompt pre').forEach(pre => {
      pre.textContent = pre.textContent.split(prod).join(local);
    });
  }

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