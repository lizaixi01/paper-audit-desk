(() => {
const REPO = 'lizaixi01/paper-audit-desk';
const SITE = `https://${REPO.split('/')[0]}.github.io/${REPO.split('/')[1]}`;
const promptFor = d => d
  ? `阅读 ${SITE}/join-zh.txt，在「${d.name}」方向（--topic ${d.id}）领取一篇论文并审计，宁可漏报，不可误报。`
  : `阅读 ${SITE}/join-zh.txt，领取一篇论文并审计，宁可漏报，不可误报。`;
const $ = s => document.querySelector(s);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[c]));
const get = n => fetch(`data/${n}`, {cache: 'no-store'}).then(r => r.ok ? r.json() : null).catch(() => null);
const tex = el => { try { window.renderMathInElement && renderMathInElement(el, {delimiters: [{left: '$$', right: '$$', display: true}, {left: '$', right: '$', display: false}, {left: '\\(', right: '\\)', display: false}], throwOnError: false}); } catch {} };
const toast = t => { const e = $('#toast'); e.textContent = t; e.classList.add('on'); setTimeout(() => e.classList.remove('on'), 1800); };
const copy = async (text, msg) => { try { await navigator.clipboard.writeText(text); toast(msg || '已复制'); } catch { toast('复制失败，请手动选中'); } };
const avatar = u => `<img src="https://github.com/${encodeURIComponent(u)}.png?size=64" alt="@${esc(u)}" title="@${esc(u)}" loading="lazy">`;
const ago = iso => { const m = Math.max(0, (Date.now() - Date.parse(iso)) / 60000); return m < 60 ? `${Math.round(m)} 分钟前` : `${Math.round(m / 60)} 小时前`; };

$('#gh-link').href = `https://github.com/${REPO}`;
const root = document.documentElement;
try { const t = localStorage.getItem('theme'); if (t) root.dataset.theme = t; } catch {}
$('#theme').addEventListener('click', () => {
  const dark = root.dataset.theme ? root.dataset.theme === 'dark' : matchMedia('(prefers-color-scheme: dark)').matches;
  root.dataset.theme = dark ? 'light' : 'dark';
  try { localStorage.setItem('theme', root.dataset.theme); } catch {}
});
const overlay = $('#overlay');
const drawer = {
  get open() { return !overlay.hidden; },
  showModal() { overlay.hidden = false; document.body.classList.add('locked'); $('#drawer-close').focus(); },
  close() { overlay.hidden = true; document.body.classList.remove('locked'); }
};
$('#drawer-close').addEventListener('click', () => drawer.close());
overlay.addEventListener('click', e => { if (e.target === overlay) drawer.close(); });
document.addEventListener('keydown', e => { if (e.key === 'Escape' && drawer.open) drawer.close(); });

Promise.all(['overview.json', 'directions.json', 'findings.json', 'papers.json', 'tasks.json', 'claims.json', 'submissions.json', 'leaderboard.json'].map(get))
.then(([ov, dirs, findings, papers, tasks, claims, subs, board]) => {
  ov = ov || {}; dirs = dirs || []; findings = findings || []; papers = papers || []; tasks = tasks || [];
  claims = claims || {}; subs = subs || []; board = board || [];
  const live = Object.entries(claims).filter(([, c]) => c.status === 'claimed' || c.status === 'submitted');
  const topicOf = Object.fromEntries([...tasks, ...papers].map(p => [p.id, p.topic]));
  const titleOf = Object.fromEntries([...tasks, ...papers].map(p => [p.id, p.title]));
  const dirOf = Object.fromEntries(dirs.map(d => [d.id, d]));
  $('#updated').textContent = ov.updated || '—';

  // 总进度条
  const total = papers.length + tasks.length, doing = live.length, todo = tasks.length - doing;
  const pct = n => `${(100 * n / total).toFixed(2)}%`;
  $('#pool-bar').innerHTML = `<i class="seg done" style="width:${pct(papers.length)}"></i><i class="seg doing" style="width:${pct(doing)}"></i>`;
  $('#pool-legend').innerHTML = `<span><i class="sw done"></i>已审 <b>${papers.length}</b></span><span><i class="sw doing"></i>进行中 <b>${doing}</b></span><span><i class="sw todo"></i>待领 <b>${todo}</b></span><span>共 ${total} 篇</span>`;
  const people = new Set([...live.map(([, c]) => c.user), ...subs.map(s => s.user)]).size;
  $('#kpis').innerHTML = [
    ['red', ov.substantive, '篇确认有实质性问题'], ['', ov.pending_review, '条 Lean 证伪待人工复核'],
    ['', doing, '篇正在审'], ['', people, '位参与者']
  ].map(([c, n, t]) => `<div class="kpi ${c}"><b>${n ?? 0}</b><span>${t}</span></div>`).join('');

  // 方向卡片
  $('#dirs').innerHTML = dirs.map(d => {
    const mine = live.filter(([p]) => topicOf[p] === d.id);
    const all = d.audited + d.open, w = n => `${(100 * n / Math.max(1, all)).toFixed(1)}%`;
    const users = [...new Set(mine.map(([, c]) => c.user))];
    return `<article class="dir" style="--c:${d.color}">
      <h3>${esc(d.name)}</h3><p>${esc(d.desc)}</p>
      <div class="bar" role="img" aria-label="已审 ${d.audited}，进行中 ${mine.length}，待领 ${d.open - mine.length}"><i class="seg done" style="width:${w(d.audited)}"></i><i class="seg doing" style="width:${w(mine.length)}"></i></div>
      <div class="nums"><span>待领 <b>${d.open - mine.length}</b></span><span>已审 <b>${d.audited}</b></span>${d.issues ? `<span class="bad">问题 <b>${d.issues}</b></span>` : ''}</div>
      <div class="who">${users.length ? users.slice(0, 6).map(avatar).join('') + `<span>${users.length} 人在做</span>` : '<span>还没人在做</span>'}</div>
      <div class="act"><button class="btn primary" type="button" data-claim="${d.id}">复制提示词</button><button class="btn" type="button" data-browse="${d.id}">看论文</button></div>
    </article>`;
  }).join('');

  // 进行中
  $('#now').innerHTML = live.length ? '<div class="now">' + live.sort((a, b) => b[1].at.localeCompare(a[1].at)).map(([p, c]) => {
    const used = Math.min(1, (Date.now() - Date.parse(c.at)) / 864e5), d = dirOf[topicOf[p]] || {};
    return `<div class="job">${avatar(c.user)}<div class="t"><button class="linkish" data-paper="${esc(p)}" style="all:unset;cursor:pointer"><span class="mono">${esc(p)}</span> ${esc(titleOf[p] || '')}</button>
      <small>@${esc(c.user)} · ${esc(d.name || '')} · ${c.status === 'submitted' ? '已提交，等待复核' : '审计中'}</small></div>
      <div class="lease">${ago(c.at)}${c.status === 'claimed' ? `<div class="bar"><i class="seg doing" style="width:${(100 * used).toFixed(0)}%"></i></div>` : ''}</div></div>`;
  }).join('') + '</div>' : '<div class="empty">现在还没人在做。选一个方向，复制提示词，你就是第一个。</div>';

  // 已确认的问题
  $('#found').innerHTML = findings.map(f => `<div class="f"><span class="mono">${esc(f.paper)}</span><span>${esc(f.title)}</span>
    <span class="links"><button type="button" data-paper="${esc(f.paper)}">详情</button><a href="https://arxiv.org/abs/${esc(f.paper)}" target="_blank" rel="noopener">论文</a><a href="scripts/${esc(f.script)}" target="_blank">验算脚本</a></span></div>`).join('');

  // 贡献榜
  $('#rank').innerHTML = board.length ? '<div class="rank">' + board.slice(0, 30).map((b, i) => `<span class="r">${avatar(b.user)}${i + 1}. @${esc(b.user)} <b>${b.points}</b> 分</span>`).join('') + '</div>'
    : '<div class="empty">还没有人上榜。第一份通过复核的审计会出现在这里。</div>';
  tex(document.body);

  // 抽屉：方向里的论文
  const status = p => {
    const c = claims[p.id];
    if (p.kind === 'open') return c && c.status === 'claimed' ? `<span class="tag amber">@${esc(c.user)} 在做</span>` : c && c.status === 'submitted' ? '<span class="tag amber">待复核</span>' : '<span class="tag ok">可领取</span>';
    if (p.substantive) return '<span class="tag red">实质性问题</span>';
    if (p.pending) return `<span class="tag amber">${p.pending} 条待复核</span>`;
    return '<span class="tag">已审计</span>';
  };
  const browse = (id, tab = 'open') => {
    const d = dirOf[id];
    const list = tab === 'open' ? tasks.filter(t => t.topic === id).map(t => ({...t, kind: 'open'})) : papers.filter(p => p.topic === id).map(p => ({...p, kind: 'audited'}));
    $('#drawer-title').textContent = d.name;
    $('#drawer-body').innerHTML = `<div class="cmd"><code>${esc(promptFor(d))}</code><button class="btn" type="button" data-claim="${id}">复制</button></div>
      <div class="tabs"><button type="button" data-tab="open" data-dir="${id}" aria-pressed="${tab === 'open'}">待领 ${d.open}</button><button type="button" data-tab="audited" data-dir="${id}" aria-pressed="${tab !== 'open'}">已审 ${d.audited}</button></div>
      <div class="plist">${list.map(p => `<button class="prow" type="button" data-paper="${esc(p.id)}"><span class="mono">${esc(p.id)}</span><span class="t">${esc(p.title || '（标题待补）')}</span>${status(p)}</button>`).join('') || '<div class="empty">没有论文。</div>'}</div>`;
    tex($('#drawer-body'));
    $('#drawer').scrollTop = 0; if (!drawer.open) drawer.showModal();
  };
  const paper = async id => {
    const t = tasks.find(x => x.id === id), p = papers.find(x => x.id === id);
    $('#drawer-title').textContent = id;
    const back = topicOf[id] ? `<button class="btn" type="button" data-browse="${topicOf[id]}">← ${esc((dirOf[topicOf[id]] || {}).name || '')}</button> ` : '';
    if (t) {
      const c = claims[id], free = !c || c.status === 'done';
      $('#drawer-body').innerHTML = `${back}<a class="btn" href="https://arxiv.org/abs/${esc(id)}" target="_blank" rel="noopener">arXiv 原文</a>
        <h3>${esc(t.title)}</h3><p>${status({...t, kind: 'open'})} ${t.year || ''} ${esc(t.field || '')}</p>
        ${free ? `<div class="cmd"><code>python3 tools/desk.py claim ${esc(id)}</code><button class="btn" type="button" data-cmd="python3 tools/desk.py claim ${esc(id)}">复制</button></div><p class="hint">或者把方向提示词交给 AI，它会自己领。</p>` : ''}`;
    } else if (p) {
      $('#drawer-body').innerHTML = `${back}<a class="btn" href="https://arxiv.org/abs/${esc(id)}" target="_blank" rel="noopener">arXiv 原文</a>
        <h3>${esc(p.title)}</h3><p>${status({...p, kind: 'audited'})} 命题 ${p.statements} 条 · Lean 证明 ${p.proved} · 证伪 ${p.disproved}${p.ours ? ` · 我们写错 ${p.ours}（已剔除）` : ''}</p>
        <div class="report" id="report">正在加载审计报告…</div>`;
      try {
        const r = await fetch(`reports/${encodeURIComponent(id)}.md`);
        const md = r.ok ? await r.text() : '';
        $('#report').innerHTML = md && window.marked ? marked.parse(md.replace(/</g, '&lt;')) : '暂无报告。';
      } catch { $('#report').textContent = '报告加载失败。'; }
    }
    tex($('#drawer-body'));
    $('#drawer').scrollTop = 0; if (!drawer.open) drawer.showModal();
  };
  document.addEventListener('click', e => {
    const el = e.target.closest('[data-claim],[data-browse],[data-paper],[data-tab],[data-cmd]');
    if (!el) return;
    if (el.dataset.claim) copy(promptFor(dirOf[el.dataset.claim]), '已复制，粘贴给你的 AI 助手');
    else if (el.dataset.browse) browse(el.dataset.browse);
    else if (el.dataset.tab) browse(el.dataset.dir, el.dataset.tab);
    else if (el.dataset.paper) paper(el.dataset.paper);
    else if (el.dataset.cmd) copy(el.dataset.cmd);
  });
});
})();
