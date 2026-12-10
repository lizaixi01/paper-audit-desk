(() => {
  const D = window.DESK;
  const box = id => document.getElementById(id);

  D.start(['overview', 'directions', 'tasks', 'claims', 'findings', 'leaderboard'], ['tasks', 'directions', 'claims', 'overview'], () => {
    const ctx = D.ctx, ov = ctx.overview, dirs = ctx.directions, tasks = ctx.tasks, claims = ctx.claims;
    const findings = ctx.findings, board = ctx.board;

    const live = Object.entries(claims).filter(([id]) => D.isDoing(id));
    const peerDoneBy = {};
    tasks.forEach(t => {
      if (!claims[t.id] || D.isDoing(t.id)) return;
      const topic = D.topicOf(t.id);
      peerDoneBy[topic] = (peerDoneBy[topic] || 0) + 1;
    });
    const peerDone = Object.values(peerDoneBy).reduce((a, b) => a + b, 0);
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

    /* 方向概览：只展示进度，领取动作统一在加入页 */
    box('dirs').innerHTML = dirs.length ? dirs.map(dd => {
      const mine = live.filter(([p]) => D.topicOf(p) === dd.id);
      const peer = peerDoneBy[dd.id] || 0;
      const doneDir = dd.audited + peer, todoDir = Math.max(0, dd.open - mine.length - peer);
      const all = dd.audited + dd.open, w = n => (100 * n / Math.max(1, all)).toFixed(1) + '%';
      const users = [...new Set(mine.filter(([, c]) => c.status === 'claimed').map(([, c]) => c.user))];
      return '<article class="dir" style="--c:' + D.esc(dd.color) + '">' +
        '<h3>' + D.esc(dd.name) + '</h3><p>' + D.esc(dd.desc) + '</p>' +
        '<div class="bar" role="img" aria-label="已审 ' + doneDir + '，进行中 ' + mine.length + '，待领 ' + todoDir + '"><i class="seg done" style="width:' + w(doneDir) + '"></i><i class="seg doing" style="width:' + w(mine.length) + '"></i></div>' +
        '<div class="nums"><span>待领 <b>' + todoDir + '</b></span><span>已审 <b>' + doneDir + '</b></span>' + (dd.issues ? '<span class="bad">问题 <b>' + dd.issues + '</b></span>' : '') + '</div>' +
        '<div class="who">' + (users.length ? users.slice(0, 6).map(D.avatar).join('') + '<span>' + users.length + ' 人在做</span>' : '<span>还没人在做</span>') + '</div>' +
        '<div class="act"><a class="btn" href="join.html#branch-' + encodeURIComponent(dd.id) + '">去加入这个方向</a></div>' +
        '</article>';
    }).join('') : '<div class="empty">方向数据缺失。</div>';

    /* 赏金榜：只展示，领取在加入页 */
    const byFame = tasks.filter(t => D.isOpen(t.id)).sort((a, b) => (b.citations || 0) - (a.citations || 0));
    const bountyRow = t => {
      const m = D.bountyOf(t.citations), c = claims[t.id];
      const tail = m > 1 ? D.tag('赏金 ×' + m, 'warning') : c && c.status === 'check' ? D.tag('待交叉复核', 'warning') : D.tag('可领取', 'success');
      return '<div class="prow static"><span class="mono">' + D.esc(t.id) + '</span><span class="t">' + D.esc(t.title || '（标题待补）') + '</span><span class="cites">引用 ' + (t.citations || 0) + '</span>' + tail + '</div>';
    };
    box('bounty').innerHTML = byFame.length ? byFame.slice(0, 5).map(bountyRow).join('') : '<div class="empty">待领池空了。去「社区」推荐几篇吧。</div>';

    /* 最新确认 */
    box('found').innerHTML = findings.length
      ? findings.slice(0, 3).map(f => D.prow({ id: f.paper, title: f.title, href: 'findings.html#p-' + encodeURIComponent(f.paper), tail: D.tag('Lean 确认', 'danger') })).join('')
      : '<div class="empty">还没有经 Lean 确认的问题。</div>';

    D.tex(document.body);
  });
})();