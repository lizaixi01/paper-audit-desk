(async () => {
  const D = window.DESK;
  const box = id => document.getElementById(id);
  D.mount();

  const d = await D.load(['overview', 'directions', 'tasks', 'claims', 'findings', 'leaderboard']);
  if (!d.tasks || !d.directions) { D.fail(); return; }
  const ctx = D.setContext(d);
  const ov = d.overview || {}, dirs = d.directions, tasks = d.tasks, claims = d.claims || {};
  const findings = d.findings || [], board = d.leaderboard || [];

  const updated = box('updated');
  if (updated) updated.textContent = ov.updated || '—';

  const live = Object.entries(claims).filter(([, c]) => c.status === 'claimed' || c.status === 'check');
  const peerDone = tasks.filter(t => claims[t.id] && !['claimed', 'check'].includes(claims[t.id].status)).length;
  const total = (ov.papers || 0) + tasks.length;
  const doing = live.length;
  const todo = Math.max(0, tasks.length - doing - peerDone);
  const done = (ov.papers || 0) + peerDone;
  const pct = n => total ? (100 * n / total).toFixed(2) + '%' : '0%';

  box('pool-bar').innerHTML = '<i class="seg done" style="width:' + pct(done) + '"></i><i class="seg doing" style="width:' + pct(doing) + '"></i>';
  box('pool-legend').innerHTML = '<span><i class="sw done"></i>已审 <b>' + done + '</b></span><span><i class="sw doing"></i>进行中 <b>' + doing + '</b></span><span><i class="sw todo"></i>待领 <b>' + todo + '</b></span><span>共 ' + total + ' 篇</span>';

  const people = new Set([...live.map(([, c]) => c.user), ...board.map(b => b.user)]).size;
  const confirmed = new Set(findings.map(f => f.paper)).size;
  const checking = Object.values(claims).filter(c => c.status === 'check').length;
  box('kpis').innerHTML = [
    ['red', confirmed, '篇经 Lean 确认有问题'],
    ['', checking, '篇等交叉复核'],
    ['', doing, '篇正在审'],
    ['', people, '位参与者'],
  ].map(([c, n, t]) => '<div class="kpi ' + c + '"><b>' + (n || 0) + '</b><span>' + t + '</span></div>').join('');

  const topicOf = id => ctx.topics[id] || '';
  const titleOf = id => ctx.titles[id] || '';

  /* 方向卡 */
  box('dirs').innerHTML = dirs.map(dd => {
    const mine = live.filter(([p]) => topicOf(p) === dd.id);
    const all = dd.audited + dd.open, w = n => (100 * n / Math.max(1, all)).toFixed(1) + '%';
    const users = [...new Set(mine.filter(([, c]) => c.status === 'claimed').map(([, c]) => c.user))];
    return '<article class="dir" style="--c:' + dd.color + '">' +
      '<h3>' + D.esc(dd.name) + '</h3><p>' + D.esc(dd.desc) + '</p>' +
      '<div class="bar" role="img" aria-label="已审 ' + dd.audited + '，进行中 ' + mine.length + '，待领 ' + (dd.open - mine.length) + '"><i class="seg done" style="width:' + w(dd.audited) + '"></i><i class="seg doing" style="width:' + w(mine.length) + '"></i></div>' +
      '<div class="nums"><span>待领 <b>' + (dd.open - mine.length) + '</b></span><span>已审 <b>' + dd.audited + '</b></span>' + (dd.issues ? '<span class="bad">问题 <b>' + dd.issues + '</b></span>' : '') + '</div>' +
      '<div class="who">' + (users.length ? users.slice(0, 6).map(D.avatar).join('') + '<span>' + users.length + ' 人在做</span>' : '<span>还没人在做</span>') + '</div>' +
      '<div class="act"><button class="btn primary" type="button" data-next="' + dd.id + '">领一篇</button><button class="btn" type="button" data-browse="' + dd.id + '">看论文</button></div>' +
      '<button class="linkbtn" type="button" data-claim="' + dd.id + '">有能跑命令的 AI 助手（Claude Code、Codex 等）？复制一句话，让它自己领</button>' +
      '</article>';
  }).join('');

  /* 赏金榜 */
  const openTasks = tasks.filter(t => !claims[t.id] || claims[t.id].status === 'check');
  const byFame = openTasks.slice().sort((a, b) => (b.citations || 0) - (a.citations || 0));
  const bountyRow = t => {
    const m = D.bountyOf(t.citations), c = claims[t.id];
    return '<button class="prow" type="button" data-paper="' + D.esc(t.id) + '"><span class="mono">' + D.esc(t.id) + '</span><span class="t">' + D.esc(t.title || '（标题待补）') + '</span><span class="cites">引用 ' + (t.citations || 0) + '</span>' +
      (m > 1 ? D.tag('赏金 ×' + m, 'warning') : c && c.status === 'check' ? D.tag('待交叉复核', 'warning') : D.tag('可领取', 'success')) + '</button>';
  };
  box('bounty').innerHTML = byFame.length ? byFame.slice(0, 5).map(bountyRow).join('') : '<div class="empty">待领池空了。去「社区」推荐几篇吧。</div>';
  const bountyBtn = box('bounty-all');
  bountyBtn.textContent = '查看全部 ' + byFame.length + ' 篇';
  bountyBtn.addEventListener('click', () => {
    D.drawerList('赏金榜 · ' + byFame.length + ' 篇待领', '', byFame, bountyRow,
      t => [t.id, t.title || ''].join(' ').toLowerCase(), '搜索论文编号或标题', 'bounty');
  });

  /* 最新确认 */
  box('found').innerHTML = findings.length
    ? findings.slice(0, 3).map(f => '<a class="prow" href="findings.html#' + encodeURIComponent(f.paper) + '"><span class="mono">' + D.esc(f.paper) + '</span><span class="t">' + D.esc(f.title || '') + '</span>' + D.tag('Lean 确认', 'danger') + '</a>').join('')
    : '<div class="empty">还没有经 Lean 确认的问题。</div>';

  /* 方向抽屉：“看论文”只列待领，已审在结果页 */
  D.browse = id => {
    const dd = D.dirOf(id);
    const list = tasks.filter(t => t.topic === id);
    const open = list.filter(t => !claims[t.id] || claims[t.id].status === 'check');
    D.drawerList(dd.name || '方向',
      '<div class="cmd"><code>' + D.esc(D.promptFor(dd)) + '</code><button class="btn" type="button" data-claim="' + D.esc(id) + '">复制</button></div>' +
      '<p class="hint">这个方向还有 ' + open.length + ' 篇待领；已审的论文在「审计结果」页。</p>',
      open, t => '<button class="prow" type="button" data-paper="' + D.esc(t.id) + '"><span class="mono">' + D.esc(t.id) + '</span><span class="t">' + D.esc(t.title || '（标题待补）') + '</span>' + D.tag('可领取', 'success') + '</button>',
      t => [t.id, t.title || ''].join(' ').toLowerCase(), '搜索论文编号或标题');
  };
  D.next = id => {
    const t = tasks.find(x => x.topic === id && claims[x.id] && claims[x.id].status === 'check') ||
      tasks.find(x => x.topic === id && !claims[x.id]);
    if (t) D.openPaper(t.id); else D.toast('这个方向暂时没有可领取的论文');
  };

  D.tex(document.body);
})();