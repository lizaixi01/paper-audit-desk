(() => {
  const REPO = 'lizaixi01/paper-audit-desk';
  const NEW_ISSUE = 'https://github.com/' + REPO + '/issues/new';
  const REPORTS = 'reports/';
  // 站点公开地址：prompt 里固定写线上地址，本地预览复制到的也是这一份
  const SITE = 'https://' + REPO.split('/')[0] + '.github.io/' + REPO.split('/')[1];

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

  const addURL = () => NEW_ISSUE + '?title=' + encodeURIComponent('add ') + '&body=' + encodeURIComponent('标题里 add 后面写 arXiv 编号（例如 add 2501.01234），这里写一句为什么值得审（可以不写）：\n\n');
  const helpURL = (title, body) => NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body);
  const bountyOf = c => (c || 0) >= 100 ? 3 : (c || 0) >= 50 ? 2 : 1;

  const avatar = u => '<img src="https://github.com/' + encodeURIComponent(u) + '.png?size=64" alt="@' + esc(u) + '" title="@' + esc(u) + '" loading="lazy">';
  const rel = iso => '<wa-relative-time date="' + esc(iso) + '"></wa-relative-time>';
  const tag = (text, variant) => '<wa-badge' + (variant ? ' variant="' + variant + '"' : '') + '>' + esc(text) + '</wa-badge>';

  const DESK = window.DESK = {};
  Object.assign(DESK, {
    $, esc, get, term, tex, toast, copy, avatar, rel, tag, input,
    bountyOf, addURL, helpURL,
    REPO, NEW_ISSUE,
    ctx: {},
  });

  /* ── 数据：页面 <head> 里的内联脚本已经提前发出请求（window.__deskPre），
     并读出上次存在浏览器 Cache Storage 里的副本。先用副本立即渲染，网络结果到了再换成最新的。 */
  const DATA_CACHE = 'desk-data-v1';
  const dataURL = n => 'data/' + n + '.json';
  const pre = window.__deskPre || {};
  const netText = n => {
    const p = pre[n] && pre[n].net;
    if (p) { delete pre[n].net; return p; }
    return fetch(dataURL(n), { cache: 'no-store' }).then(r => r.ok ? r.text() : null).catch(() => null);
  };
  const cachedText = n => {
    const p = pre[n] && pre[n].cached;
    if (p) return p;
    if (!window.caches) return Promise.resolve(null);
    return caches.open(DATA_CACHE).then(c => c.match(dataURL(n))).then(r => r ? r.text() : null).catch(() => null);
  };
  const storeText = (n, text) => {
    if (!window.caches || text == null) return;
    caches.open(DATA_CACHE)
      .then(c => c.put(dataURL(n), new Response(text, { headers: { 'content-type': 'application/json' } })))
      .catch(() => { /* 存不下就下次再从网络取 */ });
  };
  const parse = t => { if (t == null) return null; try { return JSON.parse(t); } catch (e) { return null; } };
  const toData = (names, texts) => {
    const out = {};
    names.forEach((n, i) => { out[n] = parse(texts[i]); });
    return out;
  };

  DESK.load = names => Promise.all(names.map(netText)).then(texts => {
    texts.forEach((t, i) => { if (parse(t) != null) storeText(names[i], t); });
    return toData(names, texts);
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

  DESK.topicOf = id => (DESK.ctx.topics || {})[id] || '';
  DESK.isOpen = id => { const c = DESK.ctx.claims[id]; return !c || c.status === 'check' || (c.status === 'done' && !!(c.leads || []).length); };
  /* 0 有实质性历史线索 · 1 有其他线索 · 2 没有（和 tools/ci.py 的 lead_rank 一致） */
  DESK.leadRank = id => { const l = ((DESK.ctx.claims || {})[id] || {}).leads || []; return l.some(x => x.severity === '实质性') ? 0 : l.length ? 1 : 2; };
  DESK.isDoing = id => { const s = (DESK.ctx.claims[id] || {}).status; return s === 'claimed' || s === 'check'; };

  DESK.start = async (names, required, render) => {
    DESK.mount();
    const main = document.getElementById('main');
    const blank = main ? main.innerHTML : '';
    // 用户开始操作（点击、输入、打开抽屉）之后，不再整页重画，免得丢掉搜索词、页码和打开的标签
    let touched = false;
    const touch = () => { touched = true; };
    ['pointerdown', 'keydown', 'input'].forEach(t => document.addEventListener(t, touch, { capture: true, once: true }));
    const missing = d => (required || []).some(k => !d[k]);
    const show = d => {
      DESK.updated(d.overview);
      DESK.setContext(d);
      try { render(d); } catch (e) { console.error(e); DESK.fail('页面渲染失败'); }
    };

    const net = Promise.all(names.map(netText));
    const cached = await Promise.all(names.map(cachedText));
    let shown = null;
    if (cached.every(t => parse(t) != null)) {
      const d = toData(names, cached);
      if (!missing(d)) { show(d); shown = cached; }
    }

    const fresh = await net;
    fresh.forEach((t, i) => { if (parse(t) != null) storeText(names[i], t); });
    if (!shown) {
      const d = toData(names, fresh);
      DESK.updated(d.overview);
      if (missing(d)) { DESK.fail(); return; }
      DESK.setContext(d);
      try { render(d); } catch (e) { console.error(e); DESK.fail('页面渲染失败'); }
      return;
    }
    // 已经用副本显示了：网络失败的文件沿用副本；有变化才换成最新数据
    const latest = fresh.map((t, i) => (parse(t) != null ? t : shown[i]));
    if (latest.every((t, i) => t === shown[i])) return;
    const d = toData(names, latest);
    if (missing(d)) return;
    const drawer = document.getElementById('drawer');
    if (touched || (drawer && drawer.open) || !main) { DESK.stale(); return; }
    main.innerHTML = blank;
    show(d);
  };

  // 副本已显示、用户也已经在操作时，最新数据到了：提示刷新（刷新时直接用已存好的最新数据，很快）
  DESK.stale = () => {
    const main = document.getElementById('main');
    if (!main || document.getElementById('stale-note')) return;
    const box = document.createElement('div');
    box.id = 'stale-note';
    box.className = 'errorbar';
    box.setAttribute('role', 'status');
    box.innerHTML = '<span>数据已有更新。</span><button class="btn" type="button" data-retry>刷新</button>';
    main.prepend(box);
  };

  DESK.kpis = (el, rows) => {
    if (!el) return;
    el.innerHTML = rows.map(([cls, n, label]) => '<div class="kpi ' + (cls || '') + '"><b>' + (n || 0) + '</b><span>' + esc(label) + '</span></div>').join('');
  };

  // 一行 = 编号 / 标题 / 引用数 / 徽标 /（可选）行尾操作。
  // 五个格子始终按顺序输出，列宽由 .prow 统一决定；标题被截断时用 title 属性给出全文。
  DESK.prow = ({ id, title, cites, tail, href, act }) => {
    const name = title || '（标题待补）';
    // 行尾有按钮时整行只能是 div（<a>/<button> 里不能再嵌按钮），此时 href 落到标题上
    const titleHTML = href && act
      ? '<a href="' + esc(href) + '">' + esc(name) + '</a>'
      : esc(name);
    const inner = '<span class="mono">' + esc(id) + '</span>' +
      '<span class="t" title="' + esc(name) + '">' + titleHTML + '</span>' +
      '<span class="cites">' + (cites == null ? '' : '引用 ' + esc(cites)) + '</span>' + (tail || '') +
      (act ? '<span class="act">' + act + '</span>' : '');
    if (act) return '<div class="prow static has-act' + (cites == null ? ' no-cites' : '') + '">' + inner + '</div>';
    if (href) return '<a class="prow' + (cites == null ? ' no-cites' : '') + '" href="' + esc(href) + '">' + inner + '</a>';
    return '<button class="prow' + (cites == null ? ' no-cites' : '') + '" type="button" data-paper="' + esc(id) + '">' + inner + '</button>';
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

  DESK.paginate = (box, row, opts = {}) => {
    const size = opts.size || 20, unit = opts.unit || '条', empty = opts.empty || '没有匹配的条目。';
    let items = [], page = 1;
    const nav = document.createElement('div');
    nav.className = 'pager';
    nav.setAttribute('role', 'navigation');
    nav.setAttribute('aria-label', '分页');
    nav.hidden = true;
    nav.innerHTML = '<span class="pager-info" aria-live="polite"></span><div class="pager-btns"><button class="btn" type="button" data-page="prev">上一页</button><button class="btn" type="button" data-page="next">下一页</button></div>';
    if (box && box.parentNode) box.parentNode.insertBefore(nav, box.nextSibling);
    const info = nav.querySelector('.pager-info');
    const prev = nav.querySelector('[data-page="prev"]');
    const next = nav.querySelector('[data-page="next"]');
    const pages = () => Math.max(1, Math.ceil(items.length / size));
    const draw = () => {
      if (!items.length) { box.innerHTML = '<div class="empty">' + esc(empty) + '</div>'; nav.hidden = true; return; }
      const total = pages();
      page = Math.min(Math.max(1, page), total);
      const start = (page - 1) * size;
      box.innerHTML = items.slice(start, start + size).map(row).join('');
      tex(box);
      info.textContent = '第 ' + page + ' / ' + total + ' 页 · 共 ' + items.length + ' ' + unit;
      prev.disabled = page <= 1;
      next.disabled = page >= total;
      nav.hidden = total <= 1;
    };
    prev.addEventListener('click', () => { if (page > 1) { page--; draw(); } });
    next.addEventListener('click', () => { if (page < pages()) { page++; draw(); } });
    return { set(nextItems) { items = nextItems; page = 1; draw(); } };
  };

  /* ── drawer ─────────────────────────────────────────────── */
  let drawerEl, drawerBody, lastTrigger = null, closingByPop = false, hideSettled = false;

  function openDrawer(title, html) {
    if (!drawerEl) return;
    const wasOpen = drawerEl.open;
    if (!wasOpen) lastTrigger = document.activeElement;
    hideSettled = false;
    closingByPop = false;
    drawerEl.label = title;
    drawerBody.innerHTML = html;
    tex(drawerBody);
    drawerEl.open = true;
    drawerEl.scrollTop = 0;
    setTimeout(() => { try { drawerBody.scrollTop = 0; } catch (e) { /* ignore */ } }, 0);
    if (wasOpen) {
      const target = drawerBody.querySelector('h3') || drawerBody;
      target.setAttribute('tabindex', '-1');
      try { target.focus(); } catch (e) { /* ignore */ }
    }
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
    if (!drawerEl || !drawerEl.open) return;
    closingByPop = !!byPop;
    // 直接关内部 dialog：requestClose 依赖动画结束，后台标签页/快速重开时会卡住
    if (drawerEl.drawer && drawerEl.drawer.open) drawerEl.drawer.close();
    drawerEl.open = false;
    // 直接关 dialog 绕过了组件的 requestClose，手动释放它的滚动锁标记
    document.documentElement.classList.remove('wa-scroll-lock');
    document.documentElement.style.removeProperty('--wa-scroll-lock-size');
    document.documentElement.style.removeProperty('--wa-scroll-lock-gutter');
    afterHidden();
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
    if (c.status === 'done' && (c.leads || []).length) return tag(c.leads.length + ' 条历史线索待形式化，可领取', 'warning');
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

  const safeReport = html => {
    const t = document.createElement('template');
    t.innerHTML = html;
    t.content.querySelectorAll('a[href],img[src]').forEach(el => {
      const a = el.hasAttribute('href') ? 'href' : 'src';
      let ok = false;
      try {
        const u = new URL((el.getAttribute(a) || '').trim(), location.href);
        ok = u.protocol === 'http:' || u.protocol === 'https:' || (el.tagName === 'A' && u.protocol === 'mailto:');
      } catch (e) { /* 非法 URL 一律移除 */ }
      if (!ok) el.removeAttribute(a);
    });
    t.content.querySelectorAll('*').forEach(el => Array.from(el.attributes).forEach(a => { if (/^on/i.test(a.name)) el.removeAttribute(a.name); }));
    return t.innerHTML;
  };
  const reportBox = id => {
    const box = document.getElementById('report');
    if (!box) return;
    fetch(REPORTS + encodeURIComponent(id) + '.md').then(r => r.ok ? r.text() : '').then(md => {
      box.innerHTML = md ? (window.marked ? safeReport(marked.parse(md.replace(/</g, '&lt;'))) : '<p class="hint">报告渲染组件未加载，请刷新重试。</p>') : '暂无报告。';
      tex(box);
    }).catch(() => { box.textContent = '报告加载失败。'; });
  };

  const paperHTML = id => {
    const ctx = DESK.ctx;
    const t = (ctx.tasks || []).find(x => x.id === id);
    const p = (ctx.papers || []).find(x => x.id === id);
    const back = ctx.topics[id] ? '<a class="btn" href="index.html#dir-title">← 全部方向</a> ' : '';
    const arxiv = '<a class="btn" href="https://arxiv.org/abs/' + esc(id) + '" target="_blank" rel="noopener">arXiv 原文</a>';
    if (t) {
      return back + arxiv + '<h3>' + esc(t.title) + '</h3>' +
        '<p class="meta">' + STATUS_TAG(id) + ' ' + esc(t.year || '') + ' ' + esc(t.field || '') + (t.citations ? ' · 引用 ' + t.citations : '') +
        (bountyOf(t.citations) > 1 ? ' ' + tag('赏金 ×' + bountyOf(t.citations) + '：两人一致的问题按 ' + bountyOf(t.citations) + ' 倍计分', 'warning') : '') +
        (t.added_by ? ' · @' + esc(t.added_by) + ' 推荐' : '') + '</p>' +
        (t.why ? '<p class="hint">' + esc(t.why) + '</p>' : '') +
        (ctx.subs ? DESK.subsBlock(id) : '<p class="hint">参与者记录在「审计结果」页的同一篇论文里。</p>') +
        '<p class="hint">把这篇论文的结论写成 Lean 命题并提交，请到 <a href="join.html">加入页</a>。</p>';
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

  /* ── 领题 prompt（赏金榜行尾按钮） ─────────────────────── */
  // 引用数 / 赏金 / 方向：抽屉与 prompt 共用同一段文案
  const claimMeta = t => {
    const m = bountyOf(t.citations);
    const dir = ((DESK.ctx || {}).dirs || {})[DESK.topicOf(t.id)];
    return [t.citations == null ? '' : '引用 ' + t.citations, m > 1 ? '赏金 ×' + m : '', dir ? dir.name : '']
      .filter(Boolean).join(' · ');
  };

  const claimPrompt = id => {
    const t = ((DESK.ctx || {}).tasks || []).find(x => x.id === id) || {};
    const head = [
      '我要把这篇论文的结论形式化成 Lean 命题，交给论文审计台。',
      '论文：' + id + ' 《' + (t.title || '（标题待补）') + '》',
      '原文：https://arxiv.org/abs/' + id,
    ];
    const meta = claimMeta(t);
    if (meta) head.push(meta);
    return head.concat([
      '',
      '请按 ' + SITE + '/join-zh.txt 的说明做，避免和别人撞车：',
      '1. 准备：curl -O ' + SITE + '/tools/desk.py（当前目录已有就跳过），并确认 gh auth status 已登录。',
      '2. 领取：python3 desk.py claim ' + id + '。',
      '3. 形式化：照 ' + SITE + '/prompt/lean-zh.md 把它最新 arXiv 版本的结论忠实地写成 Lean 命题——每条结论一个 def claim_k : Prop，只写命题不写证明；没有把握的结论放进 skipped，不要写弱化、空洞或换了意思的命题。',
      '4. 提交：先 python3 desk.py lean-check formalise meta.json claims.lean 跑一遍和 CI 一样的检查（在仓库 clone 里运行才会编译），通过后 python3 desk.py formalise ' + id + ' meta.json claims.lean --wait。',
      '5. 查结果：--wait 最后一行是 JSON，status 为 ok 时 id 就是编号 A<n>；之后随时可以 python3 desk.py status <issue 号> 复查。正文放不下时把 .json 和 Lean 文件改名成 .txt 拖进 issue 作附件（GitHub 不收 .lean）。',
    ]).join('\n');
  };

  const openClaim = id => {
    const ctx = DESK.ctx || {};
    const t = (ctx.tasks || []).find(x => x.id === id);
    if (!t) {
      openDrawer('找不到这道题', '<div class="empty">没有找到 ' + esc(id) + ' 的待领记录。<a href="results.html">去审计结果看看</a></div>');
      return;
    }
    const meta = claimMeta(t);
    openDrawer('领题 · ' + id,
      '<h3>' + esc(t.title || '（标题待补）') + '</h3>' +
      '<p class="meta">' + esc(id) + (meta ? ' · ' + esc(meta) : '') + ' ' + STATUS_TAG(id) + '</p>' +
      '<p class="hint">把下面整段 prompt 交给会用 Lean 的 AI 助手：它会先领取这篇论文，再把结论忠实地写成 Lean 命题提交。领取要用你自己的 GitHub 账号（先确认 gh auth status 已登录）。</p>' +
      '<pre class="prompt" id="claim-prompt-text" tabindex="0" role="region" aria-label="领题 prompt 全文">' + esc(claimPrompt(id)) + '</pre>' +
      '<p class="claim-actions"><button class="btn primary" type="button" data-copy="#claim-prompt-text">复制这段 prompt</button>' +
      '<a class="btn" href="https://arxiv.org/abs/' + esc(id) + '" target="_blank" rel="noopener">arXiv 原文</a>' +
      '<a class="btn" href="join.html">参与说明</a></p>');
  };

  DESK.claimPrompt = claimPrompt;
  DESK.openClaim = openClaim;
  DESK.links = links;
  DESK.openDrawer = openDrawer;
  DESK.closeDrawer = closeDrawer;
  DESK.openPaper = openPaper;
  DESK.setPaperParam = setPaperParam;

  DESK.deepLink = () => {
    if (document.body.dataset.page !== 'results' || DESK.deepLink.done) return;
    DESK.deepLink.done = true;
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
    const pager = DESK.paginate(box, row, { unit: unit || '篇', empty: empty || '没有匹配的论文。' });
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
    const hint = document.getElementById('found-hint');
    if (hint) hint.textContent = '数据不可用';
    const main = document.querySelector('main');
    if (!main || document.querySelector('.errorbar')) return;
    const box = document.createElement('div');
    box.className = 'errorbar';
    box.setAttribute('role', 'alert');
    box.innerHTML = '<span>' + esc(msg || '数据加载失败') + '，请检查网络后重试。</span><button class="btn" type="button" data-retry>重试</button>';
    main.prepend(box);
  };

  /* ── global events ───────────────────────────────────────── */
  // data-copy：复制选择器指向的元素文本（join 页的方向 prompt、抽屉里的领题 prompt）
  const copyFrom = btn => {
    let src = null;
    try { src = document.querySelector(btn.dataset.copy); } catch (e) { /* 非法选择器当没有 */ }
    if (!src) { toast('复制目标不存在，请刷新页面重试'); return; }
    copy(String(src.textContent || '').trim(), '已复制 prompt，粘贴给你的 AI');
  };

  // 先处理行内更具体的动作（复制 / 群号 / 领题），再处理整行打开论文，避免行尾按钮触发行点击
  function onClick(e) {
    const hit = sel => e.target.closest(sel);
    const copyEl = hit('[data-copy]');
    if (copyEl) { copyFrom(copyEl); return; }
    const cmdEl = hit('[data-cmd]');
    if (cmdEl) { copy(cmdEl.dataset.cmd); return; }
    const claimEl = hit('[data-claim]');
    if (claimEl) { e.preventDefault(); openClaim(claimEl.dataset.claim); return; }
    const el = hit('[data-paper],[data-retry]');
    if (!el) return;
    const page = document.body.dataset.page;
    if (el.dataset.retry != null) { location.reload(); return; }
    if (el.dataset.paper) {
      const id = el.dataset.paper;
      if (page === 'results' || page === 'index') { e.preventDefault(); openPaper(id); }
      else { location.href = 'results.html?paper=' + encodeURIComponent(id); }
    }
  }

  DESK.mount = () => {
    const root = document.documentElement;
    const themeBtn = document.getElementById('theme');
    if (themeBtn) {
      const syncTheme = () => themeBtn.setAttribute('aria-pressed', String(root.dataset.theme === 'dark'));
      syncTheme();
      themeBtn.addEventListener('click', () => {
        const dark = root.dataset.theme === 'dark';
        root.dataset.theme = dark ? 'light' : 'dark';
        root.classList.toggle('wa-dark', !dark);
        syncTheme();
        try { localStorage.setItem('theme', root.dataset.theme); } catch (e) { /* ignore */ }
      });
    }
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