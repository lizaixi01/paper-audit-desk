(() => {
  const D = window.DESK;
  const $ = id => document.getElementById(id);
  const DAY = 864e5;
  const PARTS = [['formalise', '形式化', '份'], ['review', '审核', '份'], ['prove', '证明', '条'], ['problem', '确认问题', '篇'], ['problem_misprint', '笔误', '篇'], ['refute', '证伪确认', '篇'], ['second', '第二版', '篇'], ['equiv', '等价', '对'], ['refute_misprint', '笔误证伪', '篇'], ['second_misprint', '笔误第二版', '篇'], ['correct', '更正', '条']];
  const fmt = v => (Math.round(v * 100) / 100).toString();
  const WEEK = ['周一', '周二', '周三', '周四', '周五', '周六', '周日'];

  /* 北京时间的「今天」，用 UTC 日期运算，避开本机时区 */
  const cnToday = () => { const t = new Date(Date.now() + 8 * 36e5); return Date.UTC(t.getUTCFullYear(), t.getUTCMonth(), t.getUTCDate()); };
  const ymd = t => new Date(t).toISOString().slice(0, 10);
  const cnDate = t => { const d = new Date(t); return d.getUTCFullYear() + '年' + (d.getUTCMonth() + 1) + '月' + d.getUTCDate() + '日'; };

  D.start(['activity', 'leaderboard', 'overview', 'tasks', 'claims', 'directions', 'badges'], ['activity'], d => {
    const ctx = D.ctx, act = (d.activity || {}).users || {}, board = ctx.board || [], badges = d.badges || [];
    const pioneer = Object.fromEntries(badges.filter(b => b.badge === 'pioneer').map(b => [b.user.toLowerCase(), b]));
    const boardOf = Object.fromEntries(board.filter(b => b.points > 0).map((b, i) => [b.user.toLowerCase(), { ...b, rank: i + 1 }]));
    /* 所有出现过的人：有得分记录的，加上贡献榜上的 */
    const names = new Map();
    Object.keys(act).forEach(u => names.set(u.toLowerCase(), u));
    board.forEach(b => { if (!names.has(b.user.toLowerCase())) names.set(b.user.toLowerCase(), b.user); });
    const people = [...names.values()].map(u => {
      const days = act[u] || {};
      return { user: u, days, points: Object.values(days).reduce((n, v) => n + v, 0) };
    }).sort((a, b) => b.points - a.points || a.user.localeCompare(b.user));
    const find = u => people.find(p => p.user.toLowerCase() === String(u || '').toLowerCase());

    /* 没指定 ?u= 时默认显示「我」：在自己的页面点一次「这是我」，记在本机浏览器里（网站是静态的，认不出登录的 GitHub 账号） */
    const ME = 'desk-me';
    const store = { get: () => { try { return localStorage.getItem(ME) || ''; } catch (e) { return ''; } },
                    set: u => { try { localStorage.setItem(ME, u); } catch (e) { /* 隐私模式存不了，就算了 */ } } };
    let current = find(new URLSearchParams(location.search).get('u')) || find(store.get());
    let q = '';

    const pickRow = p => '<button class="user-pick" type="button" data-user="' + D.esc(p.user) + '"' + (current && current.user === p.user ? ' aria-pressed="true"' : '') + '>' +
      D.avatar(p.user) + '<span class="who">@' + D.esc(p.user) + '</span><span class="n">' + fmt(p.points) + ' 分</span></button>';
    const drawPicks = () => {
      const hits = people.filter(p => !q || p.user.toLowerCase().includes(q));
      $('user-picks').innerHTML = hits.length ? hits.map(pickRow).join('') : '<div class="empty">没有匹配的用户。</div>';
      $('pick-count').textContent = q ? hits.length + ' 人匹配' : people.length + ' 人';
    };
    D.input($('user-search'), v => { q = D.term(v); drawPicks(); });
    $('user-picks').addEventListener('click', e => {
      const b = e.target.closest('[data-user]');
      if (!b) return;
      current = find(b.dataset.user);
      const url = new URL(location.href);
      url.searchParams.set('u', current.user);
      history.replaceState(null, '', url);
      drawPicks(); drawUser();
      $('profile-block').scrollIntoView({ behavior: 'smooth', block: 'start' });
    });

    /* 热力图：53 周 × 7 天，每列一周，周一在最上面，最右一列是本周 */
    const drawHeat = p => {
      const today = cnToday();
      const dow = (new Date(today).getUTCDay() + 6) % 7;            // 周一=0
      const start = today - (dow + 52 * 7) * DAY;                    // 53 列中第一列的周一
      const cells = [];
      let total = 0, active = 0, max = 0;
      for (let t = start; t <= today; t += DAY) {
        const v = p.days[ymd(t)] || 0;
        cells.push({ t, v });
        total += v; if (v) active++; if (v > max) max = v;
      }
      /* 对数刻度：几百分的大日子不会把几分的日子压成最浅一档 */
      const level = v => !v ? 0 : Math.max(1, Math.min(4, Math.ceil(4 * Math.log1p(v) / Math.log1p(max))));
      const label = c => cnDate(c.t) + ' ' + WEEK[(new Date(c.t).getUTCDay() + 6) % 7] + '：' + (c.v ? '得 ' + fmt(c.v) + ' 分' : '没有得分');
      /* 月份标签：某月 1 日落在哪一列，就把「N月」放在那一列上方 */
      const months = [];
      cells.forEach((c, i) => {
        const dt = new Date(c.t);
        if (dt.getUTCDate() === 1 || i === 0) {
          const col = Math.floor(i / 7);
          if (i === 0 && dt.getUTCDate() > 7) return;              // 开头残月太窄，不标
          if (!months.length || col - months[months.length - 1][0] >= 3) months.push([col, (dt.getUTCMonth() + 1) + '月']);
        }
      });
      $('heat').innerHTML =
        '<div class="heat-months" aria-hidden="true">' + months.map(([col, m]) => '<span style="grid-column:' + (col + 1) + '">' + m + '</span>').join('') + '</div>' +
        '<div class="heat-days" aria-hidden="true"><span>周一</span><span></span><span>周三</span><span></span><span>周五</span><span></span><span></span></div>' +
        '<div class="heat-grid" role="img" aria-label="' + D.esc('@' + p.user + ' 过去一年得分热力图，共 ' + fmt(total) + ' 分') + '">' +
        cells.map(c => '<i class="l' + level(c.v) + '" data-tip="' + D.esc(label(c)) + '"></i>').join('') + '</div>';
      $('heat-title').textContent = '过去一年得 ' + fmt(total) + ' 分';
      $('heat-note').textContent = '得分 ' + active + ' 天' + (max ? '，单日最高 ' + fmt(max) + ' 分' : '') + ' · 鼠标移到格子上（手机点一下）看当天得分';
      const sc = $('heat-scroll'); sc.scrollLeft = sc.scrollWidth;
      return max;
    };

    const drawUser = () => {
      const p = current;
      ['profile-block', 'heat-block', 'doing-block'].forEach(id => { $(id).hidden = !p; });
      if (!p) return;
      const key = p.user.toLowerCase(), b = boardOf[key], pin = pioneer[key];
      document.title = '@' + p.user + ' · 用户 · 论文审计台';
      $('profile').innerHTML = D.avatar(p.user) +
        '<div><h2 id="profile-name">@' + D.esc(p.user) + (pin ? '<img class="badge-mini" src="badges/pioneer.svg" alt="审计先驱者" title="审计先驱者 No.' + String(pin.no).padStart(3, '0') + '">' : '') + '</h2>' +
        '<p class="hint">' + (b ? '贡献榜第 ' + b.rank + ' 名 · ' : '') + (pin ? '审计先驱者 No.' + String(pin.no).padStart(3, '0') + ' · ' : '') +
        '<a href="https://github.com/' + encodeURIComponent(p.user) + '" target="_blank" rel="noopener">GitHub 主页</a> · ' +
        '<a href="https://github.com/' + D.REPO + '/issues?q=' + encodeURIComponent('author:' + p.user) + '" target="_blank" rel="noopener">全部 issue</a> · ' +
        (store.get().toLowerCase() === key ? '<span>这是你，打开「用户」默认显示</span>'
          : '<button class="link-btn" type="button" id="set-me">这是我（以后默认显示）</button>') + '</p></div>';
      const setMe = $('set-me');
      if (setMe) setMe.onclick = () => { store.set(p.user); drawUser(); };
      const max = drawHeat(p);
      D.kpis($('user-kpis'), [['', fmt(b ? b.points : p.points), '总分（Lean）'], ['', b ? '第 ' + b.rank + ' 名' : '未上榜', '贡献榜'],
        ['', Object.keys(p.days).length, '得分天数'], ['', fmt(max || 0), '单日最高']]);
      const L = (b || {}).lean || {};
      const parts = PARTS.filter(([k]) => L[k]).map(([k, n, unit]) => n + ' ' + L[k] + ' ' + unit);
      $('user-parts').textContent = parts.length ? '得分构成：' + parts.join(' · ') : '还没有 Lean 得分：形式化要有人审核冻结才算分。';

      const mine = Object.entries(ctx.claims || {}).filter(([, c]) => (c.status === 'claimed' || c.status === 'check') && String(c.user || '').toLowerCase() === key)
        .sort((x, y) => Date.parse(y[1].at) - Date.parse(x[1].at));
      const jobRow = ([pid, c]) => '<div class="job no-av"><div class="t"><a class="paper-link" href="results.html?paper=' + encodeURIComponent(pid) + '"><span class="mono">' + D.esc(pid) + '</span> ' + D.esc(ctx.titles[pid] || '') + '</a><small>' + (c.status === 'check' ? '等交叉复核' : c.check_for ? '交叉复核中' : '审计中') + '</small></div><div class="lease">' + D.rel(c.at) + '</div></div>';
      $('doing').innerHTML = mine.length ? '<div class="now">' + mine.slice(0, 5).map(jobRow).join('') + '</div>' : '<div class="empty">现在手上没有领着的论文。</div>';
      const more = $('doing-all');
      more.hidden = mine.length <= 5;
      more.textContent = '查看全部 ' + mine.length + ' 篇';
      more.onclick = () => D.drawerList({
        title: '@' + p.user + ' 正在领的论文 · ' + mine.length + ' 篇', items: mine, row: jobRow,
        match: ([pid], q2) => (pid + ' ' + (ctx.titles[pid] || '')).toLowerCase().includes(q2),
        placeholder: '搜索编号或标题', cls: 'now', unit: '篇', empty: '没有匹配的论文。',
      });
    };

    /* 热力图格子的提示：浏览器自带的 title 要停一秒多才出，手机上不出，所以自己画一个，鼠标移上去或点一下就显示 */
    const tip = document.createElement('div');
    tip.className = 'heat-tip';
    tip.hidden = true;
    document.body.appendChild(tip);
    const showTip = cell => {
      if (!cell || !cell.dataset.tip) { tip.hidden = true; return; }
      tip.textContent = cell.dataset.tip;
      tip.hidden = false;
      const r = cell.getBoundingClientRect(), w = tip.offsetWidth;
      tip.style.left = Math.max(4, Math.min(window.innerWidth - w - 4, r.left + r.width / 2 - w / 2)) + 'px';
      tip.style.top = (r.top - tip.offsetHeight - 6 < 0 ? r.bottom + 6 : r.top - tip.offsetHeight - 6) + 'px';
    };
    $('heat').addEventListener('mouseover', e => showTip(e.target.closest('[data-tip]')));
    $('heat').addEventListener('mouseleave', () => { tip.hidden = true; });
    $('heat').addEventListener('click', e => showTip(e.target.closest('[data-tip]')));
    $('heat-scroll').addEventListener('scroll', () => { tip.hidden = true; });

    drawPicks();
    drawUser();
    if (!current && people.length) $('pick-count').textContent = people.length + ' 人 · 找到你自己，点「这是我」，以后打开就默认显示你的热力图';
  });
})();
