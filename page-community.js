(async () => {
  const D = window.DESK;
  D.mount();
  const $ = id => document.getElementById(id);

  const d = await D.load(['leaderboard', 'overview', 'tasks', 'claims', 'submissions']);
  if (!d.leaderboard || !d.tasks) { D.fail(); return; }
  const ctx = D.setContext(d);
  const board = d.leaderboard || [], tasks = d.tasks, claims = d.claims || {}, subs = d.submissions || [];
  if ($('updated')) $('updated').textContent = (d.overview || {}).updated || '—';
  if ($('add-paper')) $('add-paper').href = D.addURL();

  /* 贡献榜 */
  const sevOf = b => Object.keys(b.sev || {}).filter(k => b.sev[k]).map(k => k + ' ' + b.sev[k]).join('、');
  const rankRow = b => {
    const sev = sevOf(b), L = b.lean || {};
    const lean = b.lean_points ? 'Lean ' + b.lean_points + ' 分（' + [['formalise', '形式化', '篇'], ['review', '审核', '篇'], ['prove', '证明', '条'], ['refute', '确认问题', '篇'], ['refute_misprint', '笔误', '篇'], ['correct', '更正', '条']].filter(([k]) => L[k]).map(([k, n, u]) => n + ' ' + L[k] + ' ' + u).join('、') + '）' : '';
    const clue = (b.clue_points != null ? b.clue_points : b.points) ? '线索 ' + (b.clue_points != null ? b.clue_points : b.points) + ' 分（已定 ' + (b.reviewed || 0) + ' 篇' + (sev ? '：' + sev : '') + ' · 等交叉复核 ' + (b.pending || 0) + ' 篇' + (b.recommended ? ' · 推荐命中 ' + b.recommended + ' 篇' : '') + '）' : '';
    return '<div class="rrow"><span class="pos">' + b.rank + '</span>' + D.avatar(b.user) + '<a class="name" href="https://github.com/' + encodeURIComponent(b.user) + '" target="_blank" rel="noopener">@' + D.esc(b.user) + '</a><b class="pts">' + b.points + ' 分</b><span class="cnt">' + [lean, clue].filter(Boolean).join(' · ') + '</span></div>';
  };
  const all = board.map((b, i) => ({ ...b, rank: i + 1 }));
  const drawRank = () => {
    const q = String(($('rank-search') || {}).value || '').trim().toLowerCase();
    const hits = all.filter(b => !q || b.user.toLowerCase().includes(q));
    $('rank').innerHTML = hits.length ? hits.map(rankRow).join('') : '<div class="empty">没有匹配的用户。</div>';
    $('rank-count').textContent = all.length + ' 人上榜';
  };
  $('rank-search').addEventListener('input', drawRank);
  drawRank();

  /* 现在谁在做什么 */
  const byNewest = (a, b) => Date.parse(b[1].submitted_at || b[1].at) - Date.parse(a[1].submitted_at || a[1].at);
  const stageRows = s => Object.entries(claims).filter(([, c]) => c.status === s).sort(byNewest);
  const doneRows = subs.filter(s => s.status === 'accepted').map(s => [s.paper, { user: s.user, status: 'done', at: s.accepted_at || s.submitted_at || s.at }]).sort(byNewest);
  const sorted = [...stageRows('claimed'), ...stageRows('check'), ...doneRows];
  const jobRow = ([p, c]) => {
    const d0 = ctx.dirs[ctx.topics[p]] || {};
    const used = Math.min(1, (Date.now() - Date.parse(c.at)) / 864e5);
    const label = c.status === 'claimed' ? (c.check_for ? '交叉复核中' : '审计中') : c.status === 'check' ? '等另一个人交叉复核，可以领' : '已定';
    return '<div class="job">' + D.avatar(c.user) + '<div class="t"><a class="paper-link" href="results.html?paper=' + encodeURIComponent(p) + '"><span class="mono">' + D.esc(p) + '</span> ' + D.esc(ctx.titles[p] || '') + '</a><small>@' + D.esc(c.user) + ' · ' + D.esc(d0.name || '') + ' · ' + label + '</small></div>' +
      '<div class="lease">' + D.rel(c.at) + (c.status === 'claimed' ? '<div class="bar"><i class="seg doing" style="width:' + (100 * used).toFixed(0) + '%"></i></div>' : '') + '</div></div>';
  };
  $('now').innerHTML = sorted.length ? '<div class="now">' + sorted.slice(0, 5).map(jobRow).join('') + '</div>' : '<div class="empty">现在还没人在做。去首页选一个方向，你就是第一个。</div>';
  const nowBtn = $('now-all');
  nowBtn.textContent = '查看全部 ' + sorted.length + ' 条';
  nowBtn.addEventListener('click', () => {
    D.drawerList('现在谁在做什么 · ' + sorted.length + ' 条', '', sorted, jobRow,
      ([p, c], q) => [c.user, ctx.titles[p] || '', p].join(' ').toLowerCase().includes(q), '搜索用户名或论文', 'now');
  });

  /* 一起来做 */
  const HELPS = [
    ['审计论文', '选一个方向领一篇，把审计提示词交给任何 AI，再把它的 JSON 贴回来。赏金榜上的知名论文分数翻倍。', 'index.html', '去选方向', false],
    ['推荐论文', '把还没人审过的数学、理论计算机论文加进待领池：开一个标题为 add <arXiv 编号> 的 issue，机器人自动查重登记。推荐的论文被两人一致判为实质性问题，推荐人 +5 分。', D.addURL(), '推荐一篇', true],
    ['完善评分规则', '觉得计分不公平、能被刷分，或者想加新的奖励（比如交叉复核、找出误报）？提建议，讨论后写进规则。', D.helpURL('[规则建议] ', '现在的规则哪里不合理，建议怎么改：\n\n'), '提建议', true],
    ['开发与维护', '网站、机器人和审计提示词在本仓库，Lean 流水线和定理库在 AI4math，都开源。修 bug、加功能、改文档都欢迎。', 'https://github.com/' + D.REPO + '/issues', '看 issue', true],
    ['服务器与稳定性', '缺能长时间跑 Lean 的机器（32 GB 内存以上），也缺人帮忙盯 GitHub Actions、Pages 和机器人故障。', D.helpURL('[帮忙] 服务器与稳定性', '我能提供 / 我能帮忙：\n\n'), '我能帮忙', true],
    ['宣传推广', '把审计台分享给数学、计算机方向的同学和老师；写介绍、做视频、在群里拉人都算。', D.helpURL('[帮忙] 宣传推广', '我打算在哪里、怎么宣传：\n\n'), '报名', true],
  ];
  $('helps').innerHTML = HELPS.map(([t, text, href, btn, ext]) => '<article class="help"><h3>' + D.esc(t) + '</h3><p>' + D.esc(text) + '</p><a class="btn' + (t === '推荐论文' ? ' primary' : '') + '" href="' + D.esc(href) + '"' + (ext ? ' target="_blank" rel="noopener"' : '') + '>' + D.esc(btn) + '</a></article>').join('');

  D.tex(document.body);
})();