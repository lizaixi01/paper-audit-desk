(() => {
  const D = window.DESK;
  const $ = id => document.getElementById(id);

  D.start(['leaderboard', 'overview', 'tasks', 'claims', 'submissions', 'directions', 'badges'], ['leaderboard', 'tasks', 'claims'], d => {
    const ctx = D.ctx, board = ctx.board, claims = ctx.claims, subs = ctx.subs, badges = d.badges || [];
    const pioneer = Object.fromEntries(badges.filter(b => b.badge === 'pioneer').map(b => [b.user, b]));
    const pioneerMark = u => pioneer[u] ? '<img class="badge-mini" src="badges/pioneer.svg" alt="审计先驱者" title="审计先驱者 No.' + String(pioneer[u].no).padStart(3, '0') + '">' : '';
    if ($('add-paper')) $('add-paper').href = D.addURL();

    /* 贡献榜 */
    const sevOf = b => Object.keys(b.sev || {}).filter(k => b.sev[k]).map(k => k + ' ' + b.sev[k]).join('、');
    const LEAN_PARTS = [['formalise', '形式化', '份'], ['review', '审核', '份'], ['equiv', '等价', '对'], ['prove', '证明', '条'], ['refute', '确认问题', '篇'], ['refute_misprint', '笔误', '篇'], ['correct', '更正', '条']];
    let scoreSeq = 0;
    const rankRow = b => {
      const L = b.lean || {};
      const leanPoints = b.lean_points || 0;
      const cluePoints = b.clue_points != null ? b.clue_points : b.points;
      const leanParts = LEAN_PARTS.filter(([k]) => L[k]).map(([k, n, u]) => n + ' ' + L[k] + ' ' + u);
      const sev = sevOf(b);
      const clueParts = ['Python 时期已定 ' + (b.reviewed || 0) + ' 篇' + (sev ? '：' + D.esc(sev) : '')];
      if (b.recommended) clueParts.push('推荐命中 ' + b.recommended + ' 篇');
      const compact = [leanPoints ? 'Lean ' + leanPoints : '', cluePoints ? '线索 ' + cluePoints : ''].filter(Boolean).join(' · ') || '暂无明细';
      const detail = [
        leanPoints ? '<b>Lean ' + leanPoints + ' 分</b><span>' + (leanParts.join('、') || '暂无明细') + '</span>' : '',
        cluePoints ? '<b>线索 ' + cluePoints + ' 分</b><span>' + clueParts.join(' · ') + '</span>' : '',
      ].filter(Boolean).join('') || '<span>暂无得分构成</span>';
      const aria = '总分 ' + b.points + ' 分，' + (leanPoints ? 'Lean ' + leanPoints + ' 分，' : '') + (cluePoints ? '线索 ' + cluePoints + ' 分' : '');
      const sid = 'score-detail-' + (++scoreSeq);
      return '<div class="rrow"><span class="pos">' + b.rank + '</span>' + D.avatar(b.user) +
        '<a class="name" href="https://github.com/' + encodeURIComponent(b.user) + '" target="_blank" rel="noopener">@' + D.esc(b.user) + pioneerMark(b.user) + '</a>' +
        '<div class="score" tabindex="0" aria-label="' + D.esc(aria) + '" aria-describedby="' + sid + '"><b class="pts">' + b.points + ' 分</b><span class="cnt">' + D.esc(compact) + '</span>' +
        '<div class="score-detail" id="' + sid + '" role="tooltip">' + detail + '</div></div></div>';
    };
    const all = board.map((b, i) => ({ ...b, rank: i + 1 }));
    let rankQ = '';
    const rankAll = $('rank-all');
    const drawRank = () => {
      const hits = all.filter(b => !rankQ || b.user.toLowerCase().includes(rankQ));
      const visible = rankQ ? hits : hits.slice(0, 5);
      $('rank').innerHTML = visible.length ? visible.map(rankRow).join('') : '<div class="empty">没有匹配的用户。</div>';
      $('rank-count').textContent = rankQ ? hits.length + ' 条匹配' : all.length + ' 人上榜';
      rankAll.hidden = all.length <= 5;
      rankAll.textContent = '查看全部 ' + all.length + ' 人';
    };
    D.input($('rank-search'), v => { rankQ = D.term(v); drawRank(); });
    rankAll.addEventListener('click', () => D.drawerList({
      title: '贡献榜 · ' + all.length + ' 人', items: all, row: rankRow,
      match: (b, q) => b.user.toLowerCase().includes(q),
      placeholder: '搜索 GitHub 用户名', cls: 'rank', unit: '人', empty: '没有匹配的用户。',
    }));
    drawRank();
    $('pioneers').innerHTML = badges.filter(b => b.badge === 'pioneer').sort((a, b) => a.no - b.no).map(b =>
      '<a class="pioneer" href="https://github.com/' + encodeURIComponent(b.user) + '" target="_blank" rel="noopener" title="' + D.esc(b.note || '') + '">' + D.avatar(b.user) +
      '<span class="no">No.' + String(b.no).padStart(3, '0') + '</span><span class="who">@' + D.esc(b.user) + '</span></a>').join('');

    /* 历史领取记录（Python 时期已停收） */
    const stamp = c => { const t = Date.parse(c.submitted_at || c.at); return Number.isFinite(t) ? t : 0; };
    const byNewest = (a, b) => stamp(b[1]) - stamp(a[1]);
    const stageRows = s => Object.entries(claims).filter(([, c]) => c.status === s);
    const doneRows = subs.filter(s => s.status === 'accepted').map(s => [s.paper, { user: s.user, status: 'done', at: s.accepted_at || s.submitted_at || s.at }]);
    const activeRows = [...stageRows('claimed'), ...stageRows('check')].sort(byNewest);
    const sorted = [...activeRows, ...doneRows.slice().sort(byNewest)];
    const jobRow = ([p, c]) => {
      const dir = ctx.dirs[ctx.topics[p]] || {};
      const used = Math.min(1, (Date.now() - Date.parse(c.at)) / 864e5);
      const label = c.status === 'claimed' ? (c.check_for ? '交叉复核中' : '审计中') : c.status === 'check' ? '等另一个人交叉复核，可以领' : '已定';
      const meta = ['@' + c.user, dir.name || '', label].filter(Boolean).map(x => D.esc(x)).join(' · ');
      return '<div class="job">' + D.avatar(c.user) + '<div class="t"><a class="paper-link" href="results.html?paper=' + encodeURIComponent(p) + '"><span class="mono">' + D.esc(p) + '</span> ' + D.esc(ctx.titles[p] || '') + '</a><small>' + meta + '</small></div>' +
        '<div class="lease">' + D.rel(c.at) + (c.status === 'claimed' ? '<div class="bar"><i class="seg doing" style="width:' + (100 * used).toFixed(0) + '%"></i></div>' : '') + '</div></div>';
    };
    $('now').innerHTML = sorted.length ? '<div class="now">' + sorted.slice(0, 5).map(jobRow).join('') + '</div>' : '<div class="empty">还没有历史领取记录。去加入页把论文结论写成 Lean 命题吧。</div>';
    const nowBtn = $('now-all');
    nowBtn.textContent = '查看全部 ' + sorted.length + ' 条';
    nowBtn.addEventListener('click', () => D.drawerList({
      title: '历史领取记录 · ' + sorted.length + ' 条', items: sorted, row: jobRow,
      match: ([p, c], q) => [c.user, ctx.titles[p] || '', p].join(' ').toLowerCase().includes(q),
      placeholder: '搜索用户名或论文', cls: 'now', unit: '条', empty: '没有匹配的记录。',
    }));

    /* 一起来做 */
    const HELPS = [
      ['形式化论文', '选一个方向领一篇，把 Lean 提示词交给任何 AI，让它把论文的结论忠实写成 Lean 命题并提交。赏金榜上的知名论文分数翻倍。', 'join.html', '去加入', false],
      ['Lean 形式化', '把论文的结论写成 Lean 命题（不写证明），开 formalise <arXiv 编号> 的 issue；或审核别人的形式化、证明两份形式化等价。Lean 确认的问题按篇 30 分起。', 'prompt/lean-zh.md', '看 Lean 提示词', true],
      ['推荐论文', '把还没人审过的数学、理论计算机论文加进待领池：开一个标题为 add <arXiv 编号> 的 issue，机器人自动查重登记。推荐的论文被两人一致判为实质性问题，推荐人 +5 分。', D.addURL(), '推荐一篇', true],
      ['完善评分规则', '觉得计分不公平、能被刷分，或者想加新的奖励（比如交叉复核、找出误报）？提建议，讨论后写进规则。', D.helpURL('[规则建议] ', '现在的规则哪里不合理，建议怎么改：\n\n'), '提建议', true],
      ['开发与维护', '网站、机器人和审计提示词在本仓库，Lean 流水线和定理库在 AI4math，都开源。修 bug、加功能、改文档都欢迎。', 'https://github.com/' + D.REPO + '/issues', '看 issue', true],
      ['服务器与稳定性', '缺能长时间跑 Lean 的机器（32 GB 内存以上），也缺人帮忙盯 GitHub Actions、Pages 和机器人故障。', D.helpURL('[帮忙] 服务器与稳定性', '我能提供 / 我能帮忙：\n\n'), '我能帮忙', true],
      ['宣传推广', '把审计台分享给数学、计算机方向的同学和老师；写介绍、做视频、在群里拉人都算。', D.helpURL('[帮忙] 宣传推广', '我打算在哪里、怎么宣传：\n\n'), '报名', true],
    ];
    $('helps').innerHTML = HELPS.map(([t, text, href, btn, ext]) => '<article class="help"><h3>' + D.esc(t) + '</h3><p>' + D.esc(text) + '</p><a class="btn' + (t === '推荐论文' ? ' primary' : '') + '" href="' + D.esc(href) + '"' + (ext ? ' target="_blank" rel="noopener"' : '') + '>' + D.esc(btn) + '</a></article>').join('');

    D.tex(document.body);
  });
})();