(() => {
  const D = window.DESK;
  const box = id => document.getElementById(id);

  D.start(['overview', 'directions', 'tasks', 'claims', 'findings', 'leaderboard'], ['tasks', 'directions'], () => {
    const ctx = D.ctx, ov = ctx.overview, dirs = ctx.directions, tasks = ctx.tasks, claims = ctx.claims;
    const findings = ctx.findings, board = ctx.board;

    const live = Object.entries(claims).filter(([id]) => D.isDoing(id));
    const peerDone = tasks.filter(t => claims[t.id] && !D.isDoing(t.id)).length;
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
    D.kpis(box('kpis'), [
      ['red', confirmed, '篇经 Lean 确认有问题'],
      ['', checking, '篇等交叉复核'],
      ['', doing, '篇正在审'],
      ['', people, '位参与者'],
    ]);

    /* 方向卡 */
    box('dirs').innerHTML = dirs.length ? dirs.map(dd => {
      const mine = live.filter(([p]) => D.topicOf(p) === dd.id);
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
    }).join('') : '<div class="empty">方向数据缺失。</div>';

    /* 赏金榜 */
    const byFame = tasks.filter(t => D.isOpen(t.id)).sort((a, b) => (b.citations || 0) - (a.citations || 0));
    const bountyRow = t => {
      const m = D.bountyOf(t.citations), c = claims[t.id];
      const tail = m > 1 ? D.tag('赏金 ×' + m, 'warning') : c && c.status === 'check' ? D.tag('待交叉复核', 'warning') : D.tag('可领取', 'success');
      return D.prow({ id: t.id, title: t.title, cites: t.citations || 0, tail });
    };
    box('bounty').innerHTML = byFame.length ? byFame.slice(0, 5).map(bountyRow).join('') : '<div class="empty">待领池空了。去「社区」推荐几篇吧。</div>';
    const bountyBtn = box('bounty-all');
    bountyBtn.textContent = '查看全部 ' + byFame.length + ' 篇';
    bountyBtn.addEventListener('click', () => D.drawerList({
      title: '赏金榜 · ' + byFame.length + ' 篇待领', items: byFame, row: bountyRow,
      match: (t, q) => [t.id, t.title || ''].join(' ').toLowerCase().includes(q),
      placeholder: '搜索论文编号或标题', cls: 'bounty',
    }));

    /* 最新确认 */
    box('found').innerHTML = findings.length
      ? findings.slice(0, 3).map(f => D.prow({ id: f.paper, title: f.title, href: 'findings.html#p-' + encodeURIComponent(f.paper), tail: D.tag('Lean 确认', 'danger') })).join('')
      : '<div class="empty">还没有经 Lean 确认的问题。</div>';

    /* 方向抽屉：“看论文”只列待领，已审在结果页 */
    D.browse = id => {
      const dd = D.dirOf(id);
      const open = tasks.filter(t => t.topic === id && D.isOpen(t.id));
      D.drawerList({
        title: dd.name || '方向',
        intro: '<div class="cmd"><code>' + D.esc(D.promptFor(dd)) + '</code><button class="btn" type="button" data-claim="' + D.esc(id) + '">复制</button></div>' +
          '<p class="hint">这个方向还有 ' + open.length + ' 篇待领；已审的论文在「审计结果」页。</p>',
        items: open,
        row: t => D.prow({ id: t.id, title: t.title, tail: D.tag('可领取', 'success') }),
        match: (t, q) => [t.id, t.title || ''].join(' ').toLowerCase().includes(q),
        placeholder: '搜索论文编号或标题',
      });
    };
    D.next = id => {
      const t = tasks.find(x => x.topic === id && claims[x.id] && claims[x.id].status === 'check') ||
        tasks.find(x => x.topic === id && D.isOpen(x.id));
      if (t) D.openPaper(t.id); else D.toast('这个方向暂时没有可领取的论文');
    };

    D.tex(document.body);
  });
})();