(() => {
  const REPO = 'lizaixi01/paper-audit-desk';
  const SITE = 'https://' + REPO.split('/')[0] + '.github.io/' + REPO.split('/')[1];
  const NEW_ISSUE = 'https://github.com/' + REPO + '/issues/new';
  const LIB_REPO = 'dabuliudi/RSI-Math';
  const REPORTS = 'reports/';

  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => Array.from(r.querySelectorAll(s));
  const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const get = n => fetch('data/' + n + '.json', { cache: 'no-store' })
    .then(r => r.ok ? r.json() : null).catch(() => null);
  const term = v => String(v == null ? '' : v).trim().toLowerCase().replace(/^@/, '');
  const debounce = (fn, wait) => {
    let t;
    return () => { clearTimeout(t); t = setTimeout(fn, wait); };
  };
  const input = (el, fn, wait = 0) => {
    if (!el) return;
    const run = () => fn(el.value);
    el.addEventListener('input', wait ? debounce(run, wait) : run);
  };
  const tex = el => {
    if (!window.renderMathInElement || !el) return;
    try {
      renderMathInElement(el, {
        delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false },
          { left: '\\(', right: '\\)', display: false }],
        throwOnError: false,
      });
    } catch (e) { /* 公式渲染失败不影响正文 */ }
  };

  let toastEl;
  const fallbackToast = t => {
    let f = document.getElementById('toast-fallback');
    if (!f) {
      f = document.createElement('div');
      f.id = 'toast-fallback';
      f.className = 'toast-fallback';
      f.setAttribute('role', 'status');
      f.setAttribute('aria-live', 'polite');
      document.body.appendChild(f);
    }
    f.textContent = t; f.classList.add('on');
    clearTimeout(f._t); f._t = setTimeout(() => f.classList.remove('on'), 1800);
  };
  const toast = t => {
    toastEl = toastEl || document.getElementById('toast');
    if (toastEl && typeof toastEl.create === 'function') {
      try {
        Promise.resolve(toastEl.create(String(t), { duration: 2400 })).catch(() => fallbackToast(t));
        return;
      } catch (e) { /* 用兜底 */ }
    }
    fallbackToast(t);
  };
  const legacyCopy = text => {
    const t = document.createElement('textarea');
    t.value = text; t.setAttribute('readonly', ''); t.style.cssText = 'position:fixed;top:0;left:0;opacity:0';
    document.body.appendChild(t); t.select(); t.setSelectionRange(0, text.length);
    let ok = false; try { ok = document.execCommand('copy'); } catch (e) { /* ignore */ }
    t.remove(); return ok;
  };
  const copy = async (text, msg) => {
    try { await navigator.clipboard.writeText(text); toast(msg || '已复制'); return; } catch (e) { /* fallback */ }
    if (legacyCopy(text)) { toast(msg || '已复制'); return; }
    manualCopy(text);
  };
  function manualCopy(text) {
    openDrawer('请手动复制', '<p class="hint">浏览器不允许网页直接写剪贴板。文字已全部选中，按 Ctrl+C（Mac 上 ⌘+C）复制。</p><textarea class="manual" readonly></textarea>');
    const ta = $('#drawer-body textarea');
    if (!ta) return;
    ta.value = text;
    setTimeout(() => { ta.focus(); ta.select(); }, 60);
  }

  const promptFor = d => d
    ? '阅读 ' + SITE + '/join-zh.txt，在「' + d.name + '」方向（--topic ' + d.id + '）领取一篇论文并审计，宁可漏报，不可误报。'
    : '阅读 ' + SITE + '/join-zh.txt，领取一篇论文并审计，宁可漏报，不可误报。';
  const claimURL = id => NEW_ISSUE + '?title=' + encodeURIComponent('claim ' + id) + '&body=' + encodeURIComponent('领取 https://arxiv.org/abs/' + id + ' 进行审计。（直接点 Create / Submit new issue 即可，机器人会自动登记）');
  const addURL = () => NEW_ISSUE + '?title=' + encodeURIComponent('add ') + '&body=' + encodeURIComponent('标题里 add 后面写 arXiv 编号（例如 add 2501.01234），这里写一句为什么值得审（可以不写）：\n\n');
  const helpURL = (title, body) => NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body);
  const bountyOf = c => (c || 0) >= 100 ? 3 : (c || 0) >= 50 ? 2 : 1;
  const TEMPLATE = id => JSON.stringify({ paper: id, title: '', version_checked: '', global_assumptions: [], claims: [{ label: 'Theorem 1', quote: '', status: 'pass', instances_tested: '', counterexample: '', false_positive_check: '', severity: '无', script: "print('CHECK pass ...')" }], summary: '' }, null, 1);
  const submitURL = id => NEW_ISSUE + '?title=' + encodeURIComponent('submit ' + id) + '&body=' + encodeURIComponent('把 AI 输出的完整 JSON 粘贴到下面的代码块里（替换示例），然后点 Create。\n如果提示正文超过 65536 字：删掉整个代码块，把 JSON 文件直接拖进这个输入框作附件（.json 或 .txt），或放进你自己的 Gist 后贴链接。\n\n\`\`\`json\n' + TEMPLATE(id) + '\n\`\`\`\n');

  let AUDIT_P = null;
  const auditPrompt = id => {
    if (!AUDIT_P) {
      AUDIT_P = fetch('prompt/audit-zh.md').then(r => {
        if (!r.ok) throw new Error('prompt ' + r.status);
        return r.text();
      });
    }
    return AUDIT_P.then(text => {
      if (!text) throw new Error('empty prompt');
      const c = (DESK.ctx.claims || {})[id] || {}, check = c.check || c.check_for;
      return text.replaceAll('{ARXIV_ID}', id) + (check && check.length
        ? '\n\n## 这是交叉复核\n\n之前有人认为下面这些结论有错。照常独立审计全文；对下面每一条都必须在 claims 里给出 pass 或 fail，label 照抄，脚本按原文定义自己重写，不要照搬别人的：\n\n' + check.map(l => '- ' + l).join('\n') + '\n'
        : '');
    }).catch(err => { AUDIT_P = null; throw err; });
  };

  const avatar = u => '<img src="https://github.com/' + encodeURIComponent(u) + '.png?size=64" alt="@' + esc(u) + '" title="@' + esc(u) + '" loading="lazy">';
  const rel = iso => '<wa-relative-time date="' + esc(iso) + '"></wa-relative-time>';
  const tag = (text, variant) => '<wa-badge' + (variant ? ' variant="' + variant + '"' : '') + '>' + esc(text) + '</wa-badge>';

  const DESK = window.DESK = {};
  Object.assign(DESK, {
    $, $$, esc, get, term, tex, toast, copy, promptFor, avatar, rel, tag, input, debounce,
    bountyOf, claimURL, addURL, helpURL, submitURL, TEMPLATE, auditPrompt,
    REPO, SITE, NEW_ISSUE, LIB_REPO,
    ctx: {},
  });

  DESK.load = names => Promise.all(names.map(get)).then(list => {
    const out = {};
    names.forEach((n, i) => { out[n] = list[i]; });
    return out;
  });

  DESK.updated = ov => {
    const el = document.getElementById('updated');
    if (el) el.textContent = (ov || {}).updated || '—';
  };

  DESK.setContext = d => {
    const ctx = DESK.ctx;
    ctx.overview = d.overview || {};
    ctx.directions = d.directions || [];
    ctx.tasks = d.tasks || [];
    ctx.papers = d.papers || [];
    ctx.claims = d.claims || {};
    ctx.subs = d.submissions || [];
    ctx.findings = d.findings || [];
    ctx.lean = d.lean_queue || d.leanQueue || [];
    ctx.board = d.leaderboard || d.board || [];
    ctx.titles = {};
    ctx.topics = {};
    [...ctx.tasks, ...ctx.papers].forEach(p => { ctx.titles[p.id] = p.title || ''; ctx.topics[p.id] = p.topic; });
    ctx.dirs = Object.fromEntries(ctx.directions.map(dd => [dd.id, dd]));
    return ctx;
  };

  DESK.titleOf = id => DESK.ctx.titles[id] || '';
  DESK.topicOf = id => DESK.ctx.topics[id] || '';
  DESK.dirOf = id => DESK.ctx.dirs[id] || {};
  DESK.isOpen = id => { const c = DESK.ctx.claims[id]; return !c || c.status === 'check'; };
  DESK.isDoing = id => { const s = (DESK.ctx.claims[id] || {}).status; return s === 'claimed' || s === 'check'; };

  DESK.start = async (names, required, render) => {
    DESK.mount();
    const data = await DESK.load(names);
    DESK.updated(data.overview);
    if ((required || []).some(k => !data[k])) { DESK.fail(); return; }
    DESK.setContext(data);
    try { render(data); } catch (e) { console.error(e); DESK.fail('页面渲染失败'); }
  };

  DESK.kpis = (el, rows) => {
    if (!el) return;
    el.innerHTML = rows.map(([cls, n, label]) => '<div class="kpi ' + (cls || '') + '"><b>' + (n || 0) + '</b><span>' + esc(label) + '</span></div>').join('');
  };

  DESK.prow = ({ id, title, cites, tail, href }) => {
    const inner = '<span class="mono">' + esc(id) + '</span><span class="t">' + esc(title || '（标题待补）') + '</span>' +
      (cites == null ? '' : '<span class="cites">引用 ' + esc(cites) + '</span>') + (tail || '');
    return href
      ? '<a class="prow" href="' + esc(href) + '">' + inner + '</a>'
      : '<button class="prow" type="button" data-paper="' + esc(id) + '">' + inner + '</button>';
  };

  DESK.chips = (box, items, active, pick) => {
    if (!box) return;
    const keys = items.map(x => x[0]).join('|');
    if (!box._bound) {
      box._bound = true;
      box.addEventListener('click', e => {
        const b = e.target.closest('[data-chip]');
        if (b && box._pick) box._pick(b.dataset.chip);
      });
    }
    if (box.dataset.keys !== keys) {
      box.dataset.keys = keys;
      box.innerHTML = items.map(([key, label, count]) =>
        '<button class="chip" type="button" data-chip="' + esc(key) + '">' + esc(label) + ' <span class="n">' + (count || 0) + '</span></button>').join('');
    }
    box._pick = pick;
    $$('[data-chip]', box).forEach(b => {
      const key = b.dataset.chip, item = items.find(x => x[0] === key), n = b.querySelector('.n');
      b.setAttribute('aria-pressed', String(key === active));
      if (item && n) n.textContent = String(item[2] || 0);
    });
  };

  DESK.paged = (box, row, opts = {}) => {
    const step = opts.step || 50, unit = opts.unit || '篇', empty = opts.empty || '没有匹配的论文。';
    let items = [], shown = step;
    const draw = () => {
      const rest = Math.max(0, items.length - shown);
      box.innerHTML = items.length
        ? items.slice(0, shown).map(row).join('') + (rest > 0 ? '<div class="more-row"><button class="btn" type="button" data-more>显示更多（还有 ' + rest + ' ' + unit + '）</button></div>' : '')
        : '<div class="empty">' + esc(empty) + '</div>';
      const btn = box.querySelector('[data-more]');
      if (btn) btn.addEventListener('click', () => { shown += step; draw(); });
    };
    return { set(next) { items = next; shown = step; draw(); } };
  };

  /* ── drawer ─────────────────────────────────────────────── */
  let drawerEl, drawerBody, lastTrigger = null, closingByPop = false, hideSettled = false, closeTimer = null;

  function openDrawer(title, html) {
    if (!drawerEl) return;
    if (!drawerEl.open) lastTrigger = document.activeElement;
    hideSettled = false;
    drawerEl.label = title;
    drawerBody.innerHTML = html;
    drawerEl.open = true;
    drawerEl.scrollTop = 0;
    setTimeout(() => { try { drawerBody.scrollTop = 0; } catch (e) { /* ignore */ } }, 0);
  }
  function afterHidden() {
    if (hideSettled) return;
    hideSettled = true;
    if (closingByPop) closingByPop = false;
    else if (document.body.dataset.page === 'results' && new URLSearchParams(location.search).has('paper')) setPaperParam(null, true);
    if (lastTrigger && document.contains(lastTrigger)) { try { lastTrigger.focus(); } catch (e) { /* ignore */ } }
    lastTrigger = null;
  }
  function closeDrawer(byPop) {
    if (!drawerEl) return;
    closingByPop = !!byPop;
    if (!drawerEl.open) { closingByPop = false; return; }
    if (typeof drawerEl.requestClose === 'function') {
      drawerEl.requestClose();
      clearTimeout(closeTimer);
      closeTimer = setTimeout(() => {
        if (hideSettled) return;
        // 后台标签页里 hide 动画可能不结束，兜底直接关内部 dialog
        if (drawerEl.drawer && drawerEl.drawer.open) drawerEl.drawer.close();
        drawerEl.open = false;
        afterHidden();
      }, 700);
    } else {
      drawerEl.open = false;
      afterHidden();
    }
  }

  const setPaperParam = (id, push) => {
    if (document.body.dataset.page !== 'results') return;
    const u = new URL(location.href);
    if (id) u.searchParams.set('paper', id); else u.searchParams.delete('paper');
    if (u.pathname + u.search === location.pathname + location.search) return;
    if (push) history.pushState({ paper: id || null }, '', u);
    else history.replaceState({ paper: id || null }, '', u);
  };

  const STATUS_TAG = id => {
    const c = (DESK.ctx.claims || {})[id];
    if (!c) return tag('可领取', 'success');
    if (c.status === 'claimed') return tag('@' + c.user + ' 在做', 'warning');
    if (c.status === 'check') return tag('待交叉复核，可领取', 'warning');
    return tag('已审完', 'neutral');
  };

  const links = (id, extra) => '<span class="links"><a href="results.html?paper=' + encodeURIComponent(id) + '">详情</a><a href="https://arxiv.org/abs/' + esc(id) + '" target="_blank" rel="noopener">论文</a>' + (extra || '') + '</span>';

  DESK.subsBlock = id => {
    const ss = (DESK.ctx.subs || []).filter(x => x.paper === id).sort((a, b) => Date.parse(b.at) - Date.parse(a.at));
    if (!ss.length) return '';
    const STATUS = { accepted: '已通过', needs_check: '等交叉复核', rejected: '已退回' };
    return '<div class="subs"><h4>参与者审计记录 · ' + ss.length + ' 份</h4>' + ss.map(x =>
      '<details><summary>@' + esc(x.user) + ' · ' + (STATUS[x.status] || esc(x.status)) + ' · ' + (x.n != null ? x.n : (x.claims || []).length) + ' 条结论，fail ' + (x.fails != null ? x.fails : 0) + ((x.confirmed || []).length ? ' · 与他人一致判 fail ' + x.confirmed.length + ' 条（待核实）' : '') + ' · <a href="https://github.com/' + REPO + '/issues/' + encodeURIComponent(x.issue) + '" target="_blank" rel="noopener">issue #' + esc(x.issue) + '</a></summary>' +
      '<div class="sbody"><p>' + esc(x.summary || '') + '</p>' + ((x.claims || []).length ? '<table><tr><th>结论</th><th>判断</th><th>严重程度</th><th>复跑</th></tr>' + x.claims.map(c => '<tr><td>' + esc(c.label) + '</td><td>' + esc(c.status) + '</td><td>' + esc(c.severity || '') + '</td><td>' + (c.agrees === false ? '不一致' : c.agrees ? '一致' : '') + '</td></tr>').join('') + '</table>' : '') + '</div></details>').join('') + '</div>';
  };

  const reportBox = id => {
    const box = document.getElementById('report');
    if (!box) return;
    fetch(REPORTS + encodeURIComponent(id) + '.md').then(r => r.ok ? r.text() : '').then(md => {
      box.innerHTML = md && window.marked ? marked.parse(md.replace(/</g, '&lt;')) : '暂无报告。';
      tex(box);
    }).catch(() => { box.textContent = '报告加载失败。'; });
  };

  const paperHTML = id => {
    const ctx = DESK.ctx;
    const t = (ctx.tasks || []).find(x => x.id === id);
    const p = (ctx.papers || []).find(x => x.id === id);
    const back = ctx.topics[id]
      ? (document.body.dataset.page === 'index'
        ? '<button class="btn" type="button" data-browse="' + esc(ctx.topics[id]) + '">← ' + esc((ctx.dirs[ctx.topics[id]] || {}).name || '') + '</button> '
        : '<a class="btn" href="index.html#dir-title">← 全部方向</a> ')
      : '';
    const arxiv = '<a class="btn" href="https://arxiv.org/abs/' + esc(id) + '" target="_blank" rel="noopener">arXiv 原文</a>';
    if (t) {
      const free = DESK.isOpen(id);
      return back + arxiv + '<h3>' + esc(t.title) + '</h3>' +
        '<p class="meta">' + STATUS_TAG(id) + ' ' + esc(t.year || '') + ' ' + esc(t.field || '') + (t.citations ? ' · 引用 ' + t.citations : '') +
        (bountyOf(t.citations) > 1 ? ' ' + tag('赏金 ×' + bountyOf(t.citations) + '：两人一致的问题按 ' + bountyOf(t.citations) + ' 倍计分', 'warning') : '') +
        (t.added_by ? ' · @' + esc(t.added_by) + ' 推荐' : '') + '</p>' +
        (t.why ? '<p class="hint">' + esc(t.why) + '</p>' : '') +
        '<ol class="howto">' +
        '<li><b>领取</b>' + (free ? '' : '（已被领取，可以换一篇）') + '：<a class="btn primary" href="' + claimURL(id) + '" target="_blank" rel="noopener">在 GitHub 上领取</a><span class="hint">打开后点一下 Create 就行，需要登录 GitHub。</span></li>' +
        '<li><b>审计</b>：<button class="btn" type="button" data-audit="' + esc(id) + '">复制审计提示词</button><span class="hint">粘贴给 DeepSeek、Claude、ChatGPT 等任何 AI，它会输出一段 JSON。</span></li>' +
        '<li><b>提交</b>：<a class="btn" href="' + submitURL(id) + '" target="_blank" rel="noopener">在 GitHub 上提交结果</a><span class="hint">把 AI 输出的 JSON 粘贴进去，点 Create。机器人会复跑脚本并回复。</span></li>' +
        '</ol>' + (ctx.subs ? DESK.subsBlock(id) : '<p class="hint">参与者记录在「审计结果」页的同一篇论文里。</p>');
    }
    if (p) {
      return back + arxiv + '<h3>' + esc(p.title) + '</h3>' +
        '<p class="meta">' + STATUS_TAG(id) + ' 命题 ' + p.statements + ' 条 · Lean 证明 ' + p.proved + ' · 证伪 ' + p.disproved + (p.ours ? ' · 我们写错 ' + p.ours + '（已剔除）' : '') + '</p>' +
        '<div class="report" id="report">正在加载审计报告…</div>' + (ctx.subs ? DESK.subsBlock(id) : '');
    }
    return arxiv + '<div class="empty">没有找到 ' + esc(id) + ' 的记录。</div>';
  };

  function openPaper(id, opts) {
    if (!drawerEl) return;
    const ctx = DESK.ctx;
    const known = (ctx.tasks || []).some(x => x.id === id) || (ctx.papers || []).some(x => x.id === id);
    if (!known) {
      openDrawer('找不到这篇论文', '<div class="empty">没有找到 ' + esc(id) + ' 的记录。<a href="results.html">返回审计结果</a></div>');
      setPaperParam(null, false);
      return;
    }
    const wasOpen = drawerEl.open;
    openDrawer(id, paperHTML(id));
    if (!opts || opts.updateUrl !== false) setPaperParam(id, !wasOpen);
    const p = (ctx.papers || []).find(x => x.id === id);
    if (p) reportBox(id);
  }

  function setupDrawer() {
    drawerEl = document.getElementById('drawer');
    if (!drawerEl) return;
    drawerBody = document.getElementById('drawer-body');
    drawerEl.addEventListener('wa-after-hide', afterHidden);
  }

  DESK.links = links;
  DESK.openDrawer = openDrawer;
  DESK.closeDrawer = closeDrawer;
  DESK.openPaper = openPaper;
  DESK.setPaperParam = setPaperParam;

  DESK.deepLink = () => {
    if (document.body.dataset.page !== 'results') return;
    const id = new URLSearchParams(location.search).get('paper');
    if (id) openPaper(id, { updateUrl: false });
    window.addEventListener('popstate', () => {
      const cur = new URLSearchParams(location.search).get('paper');
      if (cur) openPaper(cur, { updateUrl: false }); else closeDrawer(true);
    });
  };

  DESK.drawerList = ({ title, intro, items, row, match, placeholder, cls, unit, empty }) => {
    openDrawer(title, (intro || '') + '<wa-input id="dl-q" type="search" with-clear label="' + esc(placeholder || '搜索') + '" placeholder="' + esc(placeholder || '搜索') + '"></wa-input>' +
      '<div class="plist ' + (cls || '') + '" id="dl"></div>');
    const box = $('#dl');
    const pager = DESK.paged(box, row, { unit: unit || '篇', empty: empty || '没有匹配的论文。' });
    const apply = () => {
      const q = term($('#dl-q').value);
      pager.set(items.filter(it => !q || (match ? match(it, q) : true)));
    };
    input($('#dl-q'), apply, 100);
    apply();
    setTimeout(() => { const el = $('#dl-q'); if (el && el.focus) el.focus(); }, 400);
  };

  DESK.fail = (msg) => {
    $$('wa-skeleton').forEach(n => n.remove());
    const main = document.querySelector('main');
    if (!main || document.querySelector('.errorbar')) return;
    const box = document.createElement('div');
    box.className = 'errorbar';
    box.innerHTML = '<span>' + esc(msg || '数据加载失败') + '，请检查网络后重试。</span><button class="btn" type="button" data-retry>重试</button>';
    main.prepend(box);
  };

  /* ── global events ───────────────────────────────────────── */
  function onClick(e) {
    const el = e.target.closest('[data-claim],[data-browse],[data-paper],[data-cmd],[data-audit],[data-next],[data-retry]');
    if (!el) return;
    const page = document.body.dataset.page;
    if (el.dataset.retry != null) { location.reload(); return; }
    if (el.dataset.claim) { copy(promptFor(DESK.dirOf(el.dataset.claim)), '已复制，粘贴给你的 AI 助手'); return; }
    if (el.dataset.cmd) { copy(el.dataset.cmd); return; }
    if (el.dataset.browse) { if (DESK.browse) DESK.browse(el.dataset.browse); return; }
    if (el.dataset.paper) {
      const id = el.dataset.paper;
      if (page === 'results' || page === 'index') { e.preventDefault(); openPaper(id); }
      else { location.href = 'results.html?paper=' + encodeURIComponent(id); }
      return;
    }
    if (el.dataset.audit) {
      auditPrompt(el.dataset.audit)
        .then(t => copy(t, '已复制审计提示词，粘贴给你的 AI'))
        .catch(() => toast('提示词加载失败，请重试'));
      return;
    }
    if (el.dataset.next && DESK.next) DESK.next(el.dataset.next);
  }

  DESK.mount = () => {
    const root = document.documentElement;
    const themeBtn = document.getElementById('theme');
    if (themeBtn) themeBtn.addEventListener('click', () => {
      const dark = root.dataset.theme === 'dark';
      root.dataset.theme = dark ? 'light' : 'dark';
      root.classList.toggle('wa-dark', !dark);
      try { localStorage.setItem('theme', root.dataset.theme); } catch (e) { /* ignore */ }
    });
    const page = document.body.dataset.page;
    $$('[data-nav]').forEach(a => { if (a.dataset.nav === page) a.setAttribute('aria-current', 'page'); });
    setupDrawer();
    document.addEventListener('click', onClick);
    const tags = $$(':not(:defined)').map(el => el.tagName.toLowerCase()).filter(t => t.startsWith('wa-'));
    const done = () => root.classList.remove('wa-cloak');
    Promise.all(tags.map(t => customElements.whenDefined(t))).then(done, done);
    setTimeout(done, 2500);
  };
})();