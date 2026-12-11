(() => {
  const D = window.DESK;
  const box = id => document.getElementById(id);

  D.start(['overview', 'directions', 'tasks', 'claims', 'findings', 'leaderboard', 'lean', 'badges'], ['tasks', 'directions', 'claims', 'overview'], d => {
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
    const pioneers = (d.badges || []).filter(b => b.badge === 'pioneer').length;
    D.kpis(box('kpis'), [
      ['red', confirmed, '篇经 Lean 确认有问题'],
      ['', pioneers, '位审计先驱者'],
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

    /* 赏金榜：行尾「领题 prompt」把这一题交给 AI 形式化（走 DESK.prow + data-claim） */
    const byFame = tasks.filter(t => D.isOpen(t.id) && !t.skip_reports).sort((a, b) => D.leadRank(a.id) - D.leadRank(b.id) || (b.citations || 0) - (a.citations || 0));
    const bountyRow = t => {
      const m = D.bountyOf(t.citations), c = claims[t.id];
      const tail = c && (c.leads || []).length ? D.tag('历史线索 ' + c.leads.length + ' 条', 'danger') : m > 1 ? D.tag('赏金 ×' + m, 'warning') : c && c.status === 'check' ? D.tag('待交叉复核', 'warning') : D.tag('可领取', 'success');
      return D.prow({
        id: t.id, title: t.title, cites: t.citations || 0, tail,
        act: '<button class="btn tiny" type="button" data-claim="' + D.esc(t.id) + '" aria-haspopup="dialog"' +
          ' aria-label="领题 prompt：' + D.esc(t.id + ' ' + (t.title || '')) + '" title="拿到这题的领题 prompt，交给 AI 形式化">领题 prompt</button>',
      });
    };
    box('bounty').innerHTML = byFame.length ? byFame.slice(0, 5).map(bountyRow).join('') : '<div class="empty">待领池空了。去「社区」推荐几篇吧。</div>';

    /* 最新确认 */
    box('found').innerHTML = findings.length
      ? findings.slice(0, 3).map(f => D.prow({ id: f.paper, title: f.title, href: 'findings.html#p-' + encodeURIComponent(f.paper), tail: D.tag('Lean 确认', 'danger') })).join('')
      : '<div class="empty">还没有经 Lean 确认的问题。</div>';

    /* Lean 命题：参与者形式化（data/lean.json） */
    const lean = d.lean || {}, forms = Object.values(lean.forms || {}), leanClaims = Object.values(lean.claims || {}), lc = lean.claims || {};
    const isConfirmed = c => c.status === 'refuted' && (c.equiv || []).some(e => lc[e.other] && lc[e.other].status !== 'retired' && String(lc[e.other].user || '').toLowerCase() !== String(c.user || '').toLowerCase());
    const openReport = c => (c.reports || []).some(r => r.status === 'open');
    const nowIso = new Date().toISOString().slice(0, 19) + 'Z';
    const leanDone = c => isConfirmed(c) && !openReport(c) && (c.checked || (c.judge && c.judge.passed && c.judge.publish_at <= nowIso));
    const LEAN_ST = {
      pending: ['待审核', 'neutral'], disputed: ['有争议', 'warning'],
      frozen: ['已冻结 · 可证明或证伪', 'warning'], proved: ['Lean 证明成立', 'success'],
      refuted: ['Lean 证伪 · 待第二版等价', 'warning'], retired: ['已作废', 'neutral'],
      second: ['审计台 AI 第二版 · 只用来证等价', 'neutral'],
    };
    const leanTag = c => {
      if (leanDone(c)) return D.tag('Lean 确认有问题', 'danger');
      if (isConfirmed(c)) {
        const j = c.judge || {};
        if (openReport(c)) return D.tag('Lean 确认 · 有异议，公示暂停', 'warning');
        if (j.passed) return D.tag('Lean 确认 · 公示中，' + String(j.publish_at || '').slice(0, 10) + ' 进展示厅', 'warning');
        if (j.version && j.version.corrected_in) return D.tag('已在 ' + j.version.corrected_in + ' 改正', 'neutral');
        if (c.judge) return D.tag('Lean 确认 · 自动关卡没通过', 'neutral');
        return D.tag('Lean 确认 · 等自动关卡', 'warning');
      }
      const st = LEAN_ST[c.status];
      return st ? D.tag(st[0], st[1]) : '';
    };
    const issueLink = (title, body) => '<a href="' + D.NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body) + '" target="_blank" rel="noopener">' + D.esc(title.split(' ')[0]) + '</a>';
    const leanBody = goal => '正文放一个 Lean 文件（lean 代码块）：\n\ntheorem solution : ' + goal + ' := by\n  sorry\n\n规则见 docs/LEAN_PROCESS.md\n';
    const leanRow = c => {
      const actions = (c.status === 'frozen' ? issueLink('prove ' + c.id, leanBody('Audit.' + c.id)) + issueLink('refute ' + c.id, leanBody('¬ Audit.' + c.id)) : '') +
        (c.status !== 'retired' ? issueLink('misformal ' + c.id, '形式化哪里和原文不一致（最好附一个很短的 Lean 证明说明它变空洞或变义了）：\n\n') : '');
      return '<li><span class="mono">' + D.esc(c.id) + '</span> ' + D.esc(c.label) + ' ' + leanTag(c) +
        (c.plain ? '<br><span class="hint">' + D.esc(c.plain) + '</span>' : '') + '<span class="links">' + actions + '</span></li>';
    };
    const skipRow = f => '<details class="f"><summary><span class="mono">#' + D.esc(f.issue || f.id) + '</span><span>' + D.esc(f.paper) + ' ' + D.esc(f.version) + ' · ' + D.esc(ctx.titles[f.paper] || '') + '</span>' + D.tag('暂时没法形式化 · @' + f.user, 'neutral') + '</summary>' +
      '<div class="body"><ul>' + (f.skipped || []).map(k => '<li>' + D.esc(k.label) + '：' + D.esc(k.why) + '</li>').join('') + '</ul>' +
      '<p class="links">' + issueLink('formalise ' + f.paper, '觉得上面的理由不成立：照 prompt/lean-zh.md 独立形式化这篇论文。格式见 docs/LEAN_PROCESS.md。\n') + D.links(f.paper) + '</p></div></details>';
    const formRow = f => {
      if (f.all_skipped) return skipRow(f);
      const mine = leanClaims.filter(c => c.form === f.id);
      return '<details class="f"><summary><span class="mono">#' + D.esc(f.issue || f.id) + '</span><span>' + D.esc(f.paper) + ' ' + D.esc(f.version) + ' · ' + D.esc(ctx.titles[f.paper] || '') + '</span>' + D.tag(mine.length + ' 条 · @' + f.user, 'neutral') + '</summary>' +
        '<div class="body"><ul>' + mine.map(leanRow).join('') + '</ul>' +
        '<p class="links"><a href="https://github.com/' + D.REPO + '/blob/main/lean/Audit/' + encodeURIComponent(f.id) + '.lean" target="_blank" rel="noopener">Lean 文件</a>' +
        issueLink('review ' + f.id, '按清单逐条审核，见 docs/LEAN_PROCESS.md「第二段」。') +
        issueLink('formalise ' + f.paper, '独立再形式化一遍（不要看别人的 Lean 文件），之后可以用 equiv 证明两版等价。格式见 docs/LEAN_PROCESS.md。\n正文放不下时把 .json 和 Lean 文件拖进来作附件：GitHub 不收 .lean，先改名成 claims.lean.txt。\n') + D.links(f.paper) + '</p></div></details>';
    };
    D.kpis(box('lean-kpis'), [
      ['', forms.filter(f => !f.all_skipped).length, '份形式化'],
      ['', leanClaims.filter(c => c.status === 'frozen').length, '条已冻结待证'],
      ['', leanClaims.filter(c => c.status === 'proved').length, '条 Lean 证明成立'],
      ['red', leanClaims.filter(leanDone).length, '条 Lean 确认有问题'],
    ]);
    box('lean-forms').innerHTML = forms.length
      ? forms.slice().sort((a, b) => (b.issue || 0) - (a.issue || 0)).map(formRow).join('')
      : '<div class="empty">还没有 Lean 命题。看「一起来做」里的 Lean 提示词，交第一份形式化。</div>';

    D.tex(document.body);
  });
})();