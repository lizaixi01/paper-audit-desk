(() => {
const REPO = 'lizaixi01/paper-audit-desk';
const SITE = `https://${REPO.split('/')[0]}.github.io/${REPO.split('/')[1]}`;
const PROMPT = `阅读 ${SITE}/join-zh.txt，按其中步骤领取一篇论文并审计，宁可漏报，不可误报。`;
const $ = s => document.querySelector(s);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const get = n => fetch(`data/${n}`, {cache: 'no-store'}).then(r => r.ok ? r.json() : null).catch(() => null);
const tex = el => { try { window.renderMathInElement && renderMathInElement(el, {delimiters: [{left: '$$', right: '$$', display: true}, {left: '$', right: '$', display: false}], throwOnError: false}); } catch {} };
const toast = t => { const e = $('#toast'); e.textContent = t; e.classList.add('on'); setTimeout(() => e.classList.remove('on'), 1600); };

$('#gh-link').href = `https://github.com/${REPO}`;
$('#prompt-line').textContent = PROMPT;
document.querySelectorAll('[data-copy]').forEach(b => b.addEventListener('click', async () => {
  try { await navigator.clipboard.writeText(PROMPT); toast('已复制，粘贴给你的 AI 助手'); } catch { toast('复制失败，请手动选中'); }
}));
const root = document.documentElement;
try { const t = localStorage.getItem('theme'); if (t) root.dataset.theme = t; } catch {}
$('#theme').addEventListener('click', () => {
  const dark = root.dataset.theme ? root.dataset.theme === 'dark' : matchMedia('(prefers-color-scheme: dark)').matches;
  root.dataset.theme = dark ? 'light' : 'dark';
  try { localStorage.setItem('theme', root.dataset.theme); } catch {}
});

const STATUS = {
  substantive: ['实质性问题', 'red'], pending_review: ['证伪待复核', 'amber'], ours: ['我们写错，已剔除', ''],
  misprint: ['论文笔误', ''], proved: ['已证明', 'ok'], disproved: ['已证伪', 'amber']
};

Promise.all(['overview.json', 'findings.json', 'papers.json', 'tasks.json', 'records.json', 'claims.json', 'submissions.json', 'leaderboard.json'].map(get))
.then(([ov, findings, papers, tasks, records, claims, subs, board]) => {
  ov = ov || {}; findings = findings || []; papers = papers || []; tasks = tasks || []; records = records || [];
  claims = claims || {}; subs = subs || []; board = board || [];
  const claimedN = Object.values(claims).filter(c => c.status === 'claimed' || c.status === 'submitted').length;
  const set = (id, v) => { const e = $(id); if (e) e.textContent = v; };
  set('#h-papers', ov.papers); set('#h-subst', ov.substantive); set('#h-open', tasks.length - claimedN); set('#h-claimed', claimedN);
  set('#s-statements', ov.statements); set('#s-proved', ov.proved); set('#s-disproved', ov.disproved_total); set('#s-subst', ov.substantive);
  set('#s-ours', ov.ours); set('#s-misprint', ov.misprint); set('#s-pending', ov.pending_review); set('#updated', ov.updated);
  const total = papers.length + tasks.length;
  set('#pool-num', `${papers.length} / ${total}`); $('#pool-bar').style.width = `${100 * papers.length / total}%`;
  const last = records.find(r => r.kind === 'disproved' || r.kind === 'proved');
  if (last) $('#latest').textContent = `${last.paper} · ${last.name} · ${last.kind === 'proved' ? '已证明' : '已证伪'}`;

  // 发现
  $('#finding-list').innerHTML = findings.map(f => `<article class="finding">
    <div class="top"><span class="mono">arXiv:${esc(f.paper)}</span><span class="tag red">${esc(f.sev)}</span></div>
    <h3>${esc(f.title)}</h3><p>${esc(f.text)}</p>
    <div class="links"><a href="https://arxiv.org/abs/${esc(f.paper)}" target="_blank" rel="noopener">论文</a>
    <a href="#lemmas" data-open="${esc(f.paper)}">审计报告</a>
    <a href="scripts/${esc(f.script)}" target="_blank">验算脚本</a></div></article>`).join('');

  // 贡献榜
  $('#rank-list').innerHTML = board.length ? board.slice(0, 20).map((b, i) => `<div class="rank"><span class="n">${i + 1}</span>
    <img src="https://github.com/${esc(b.user)}.png?size=72" alt="" loading="lazy"><span><a href="https://github.com/${esc(b.user)}">@${esc(b.user)}</a><br><small class="note">审完 ${b.papers} 篇 · 确认问题 ${b.issues} 处</small></span>
    <span class="pts">+${b.points}<small>分</small></span></div>`).join('')
    : '<div class="empty">还没有人上榜。第一篇通过复核的审计会出现在这里。</div>';

  // 地图
  const items = [
    ...papers.map(p => ({...p, kind: 'audited'})),
    ...tasks.map(t => ({...t, kind: 'open'}))
  ];
  const state = c => c && (c.status === 'claimed' || c.status === 'submitted') ? c.status : null;
  const label = it => {
    if (it.kind === 'open') {
      const c = claims[it.id], s = state(c);
      return s === 'claimed' ? `<span class="tag amber">@${esc(c.user)} 审计中</span>` : s === 'submitted' ? '<span class="tag amber">待复核</span>' : '<span class="tag ok">可领取</span>';
    }
    if (it.substantive) return '<span class="tag red">实质性问题</span>';
    if (it.pending) return `<span class="tag amber">${it.pending} 条证伪待复核</span>`;
    return '<span class="tag">已审计</span>';
  };
  let page = 0, cur = null;
  const PER = 14;
  const filtered = () => {
    const q = $('#q').value.trim().toLowerCase(), f = $('#filter').value;
    return items.filter(it => {
      if (q && !`${it.id} ${it.title} ${it.field || ''}`.toLowerCase().includes(q)) return false;
      if (f === 'open') return it.kind === 'open' && !state(claims[it.id]);
      if (f === 'claimed') return it.kind === 'open' && state(claims[it.id]);
      if (f === 'issue') return it.substantive;
      if (f === 'pending') return it.pending > 0;
      if (f === 'audited') return it.kind === 'audited';
      return true;
    });
  };
  const render = () => {
    const list = filtered(), n = Math.max(1, Math.ceil(list.length / PER));
    page = Math.min(page, n - 1);
    $('#rows').innerHTML = list.length ? list.slice(page * PER, page * PER + PER).map(it => `<button class="trow" type="button" data-id="${esc(it.id)}" aria-current="${it.id === cur}">
      <span class="mono">${esc(it.id)}</span><span class="t">${esc(it.title || '（标题待补）')}</span><span class="st">${label(it)}</span></button>`).join('')
      : '<div class="empty">没有匹配的论文。</div>';
    const pages = [];
    for (let i = 0; i < n; i++) if (i < 2 || i >= n - 2 || Math.abs(i - page) <= 1) pages.push(i); else if (pages[pages.length - 1] !== '…') pages.push('…');
    tex($('#rows'));
    $('#pages').innerHTML = pages.map(i => i === '…' ? '<span>…</span>' : `<button type="button" data-p="${i}" aria-current="${i === page}">${i + 1}</button>`).join('');
  };
  const detail = async id => {
    cur = id; render();
    const it = items.find(x => x.id === id); if (!it) return;
    const d = $('#detail');
    const link = `<a href="https://arxiv.org/abs/${esc(id)}" target="_blank" rel="noopener">arXiv:${esc(id)}</a>`;
    if (it.kind === 'open') {
      const c = claims[id], s = state(c);
      d.innerHTML = `<span class="note">${link}${it.year ? ' · ' + it.year : ''}${it.field ? ' · ' + esc(it.field) : ''}</span><h3>${esc(it.title)}</h3>
        <dl><dt>状态</dt><dd>${label(it)}</dd>${s ? `<dt>领取人</dt><dd>@${esc(c.user)}</dd><dt>领取时间</dt><dd>${esc(c.at)}</dd>` : ''}</dl>
        ${s ? '' : `<p>领取命令：</p><p class="mono">python3 tools/desk.py claim ${esc(id)}</p><button class="btn primary" type="button" data-copy-cmd="python3 tools/desk.py claim ${esc(id)}">复制领取命令</button>`}`;
      tex(d); return;
    }
    const sub = subs.filter(s => s.paper === id);
    d.innerHTML = `<span class="note">${link}</span><h3>${esc(it.title)}</h3>
      <dl><dt>结论</dt><dd>${label(it)}</dd><dt>形式化命题</dt><dd>${it.statements} 条</dd><dt>Lean 证明</dt><dd>${it.proved} 条</dd>
      <dt>Lean 证伪</dt><dd>${it.disproved} 条${it.pending ? `（${it.pending} 条待复核）` : ''}</dd>
      ${it.ours ? `<dt>我们写错</dt><dd>${it.ours} 条，已剔除</dd>` : ''}${it.misprint ? `<dt>论文笔误</dt><dd>${it.misprint} 条</dd>` : ''}
      ${sub.length ? `<dt>社区提交</dt><dd>${sub.length} 份</dd>` : ''}</dl>
      <div class="report" id="report">正在加载审计报告…</div>`;
    try {
      const r = await fetch(`reports/${encodeURIComponent(id)}.md`);
      const md = r.ok ? await r.text() : '';
      $('#report').innerHTML = md && window.marked ? marked.parse(md.replace(/</g, '&lt;')) : '暂无报告。';
      tex(d);
    } catch { $('#report').textContent = '报告加载失败。'; }
  };
  $('#q').addEventListener('input', () => { page = 0; render(); });
  $('#filter').addEventListener('change', () => { page = 0; render(); });
  $('#pages').addEventListener('click', e => { const p = e.target.dataset.p; if (p) { page = +p; render(); } });
  $('#rows').addEventListener('click', e => { const b = e.target.closest('.trow'); if (b) detail(b.dataset.id); });
  $('#detail').addEventListener('click', async e => { const c = e.target.dataset.copyCmd; if (c) { try { await navigator.clipboard.writeText(c); toast('已复制'); } catch {} } });
  document.addEventListener('click', e => { const o = e.target.closest('[data-open]'); if (o) { $('#filter').value = 'all'; $('#q').value = o.dataset.open; page = 0; detail(o.dataset.open); } });
  render();
  if (findings[0]) detail(findings[0].paper);

  // 动态：领取 + 提交
  const acts = [
    ...Object.entries(claims).map(([p, c]) => ({at: c.at, text: `@${c.user} 领取了 ${p}`, sub: (tasks.find(t => t.id === p) || {}).title})),
    ...subs.map(s => ({at: s.at, text: `@${s.user} 提交了 ${s.paper} 的审计（${s.n} 条，fail ${s.fails}）`, sub: s.status === 'accepted' ? `复核通过，+${s.points} 分` : '等待维护者复核'}))
  ].sort((a, b) => (b.at || '').localeCompare(a.at || '')).slice(0, 12);
  $('#activity').innerHTML = acts.length ? acts.map(a => `<li><time>${esc((a.at || '').slice(5, 16).replace('T', ' '))}</time><div class="what">${esc(a.text)}<span>${esc(a.sub || '')}</span></div></li>`).join('')
    : '<li><time>—</time><div class="what">还没有社区领取。<span>复制提示词，第一个开始吧。</span></div></li>';

  // 验证日志
  let rp = 0; const RPER = 8;
  const rrender = () => {
    const n = Math.max(1, Math.ceil(records.length / RPER));
    $('#record-list').innerHTML = records.slice(rp * RPER, rp * RPER + RPER).map(r => {
      const [t, cls] = STATUS[r.status] || STATUS[r.kind] || [r.kind, ''];
      return `<li><time>${esc(r.at.slice(5))}</time><div class="what"><span class="tag ${cls}">${t}</span> <a href="#lemmas" data-open="${esc(r.paper)}" class="mono">${esc(r.paper)}</a><span>${esc(r.informal || r.name)}</span></div></li>`;
    }).join('');
    $('#record-pages').innerHTML = `<button type="button" data-rp="-1" ${rp ? '' : 'disabled'}>‹</button><span class="note">${rp + 1} / ${n}</span><button type="button" data-rp="1" ${rp < n - 1 ? '' : 'disabled'}>›</button>`;
  };
  $('#record-pages').addEventListener('click', e => { const d = e.target.dataset.rp; if (d) { rp += +d; rrender(); } });
  rrender();
});
})();
