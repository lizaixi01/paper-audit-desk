(() => {
const REPO = 'lizaixi01/paper-audit-desk';
const SITE = `https://${REPO.split('/')[0]}.github.io/${REPO.split('/')[1]}`;
const promptFor = d => d
  ? `阅读 ${SITE}/join-zh.txt，在「${d.name}」方向（--topic ${d.id}）领取一篇论文，把它的结论忠实地写成 Lean 命题并提交，宁可漏报，不可误报。`
  : `阅读 ${SITE}/join-zh.txt，领取一篇论文，把它的结论忠实地写成 Lean 命题并提交，宁可漏报，不可误报。`;
const $ = s => document.querySelector(s);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[c]));
const get = n => fetch(`data/${n}`, {cache: 'no-store'}).then(r => r.ok ? r.json() : null).catch(() => null);
const tex = el => { try { window.renderMathInElement && renderMathInElement(el, {delimiters: [{left: '$$', right: '$$', display: true}, {left: '$', right: '$', display: false}, {left: '\\(', right: '\\)', display: false}], throwOnError: false}); } catch {} };
const toast = t => { const e = $('#toast'); e.textContent = t; e.classList.add('on'); setTimeout(() => e.classList.remove('on'), 1800); };
const legacyCopy = text => {
  const t = document.createElement('textarea');
  t.value = text; t.setAttribute('readonly', ''); t.style.cssText = 'position:fixed;top:0;left:0;opacity:0';
  document.body.appendChild(t); t.select(); t.setSelectionRange(0, text.length);
  let ok = false; try { ok = document.execCommand('copy'); } catch {}
  t.remove(); return ok;
};
const copy = async (text, msg) => {
  try { await navigator.clipboard.writeText(text); toast(msg || '已复制'); return; } catch {}
  if (legacyCopy(text)) { toast(msg || '已复制'); return; }
  manualCopy(text);
};
function manualCopy(text) {
  $('#drawer-title').textContent = '请手动复制';
  $('#drawer-body').innerHTML = '<p class="hint">浏览器不允许网页直接写剪贴板。文字已全部选中，按 Ctrl+C（Mac 上 ⌘+C）复制。</p><textarea class="manual" readonly></textarea>';
  const ta = $('#drawer-body textarea'); ta.value = text;
  overlay.hidden = false; document.body.classList.add('locked');
  ta.focus(); ta.select();
}
const NEW_ISSUE = `https://github.com/${REPO}/issues/new`;
const claimURL = id => `${NEW_ISSUE}?title=${encodeURIComponent('claim ' + id)}&body=${encodeURIComponent('领取 https://arxiv.org/abs/' + id + ' 进行审计。（直接点 Create / Submit new issue 即可，机器人会自动登记）')}`;
const addURL = () => `${NEW_ISSUE}?title=${encodeURIComponent('add ')}&body=${encodeURIComponent('标题里 add 后面写 arXiv 编号（例如 add 2501.01234），这里写一句为什么值得审（可以不写）：\n\n')}`;
const helpURL = (title, body) => `${NEW_ISSUE}?title=${encodeURIComponent(title)}&body=${encodeURIComponent(body)}`;
const LIB_REPO = 'dabuliudi/RSI-Math';
const bountyOf = c => (c || 0) >= 100 ? 3 : (c || 0) >= 50 ? 2 : 1;
const formaliseURL = id => `${NEW_ISSUE}?title=${encodeURIComponent('formalise ' + id)}&body=${encodeURIComponent('把 AI 输出的 JSON 和 Lean 文件分别粘贴进下面两个代码块（替换示例），然后点 Create。规则见 docs/LEAN_PROCESS.md。\n正文超过 65536 字时：把 .json 和 .lean 文件拖进这个输入框作附件，或放进你自己的 Gist 后贴链接。\n\n```json\n' + JSON.stringify({version: 'v1', claims: [{name: 'claim_1', label: 'Theorem 1', original: '', plain: ''}], skipped: []}, null, 1) + '\n```\n```lean\nimport Mathlib\n\n/-- Theorem 1 -/\\ndef claim_1 : Prop := ∀ n : ℕ, n = n  -- 换成论文的结论\n```\n')}`;
let LEAN_PROMPT = null;
const auditPrompt = async id => {
  if (LEAN_PROMPT === null) LEAN_PROMPT = await fetch('prompt/lean-zh.md').then(r => r.text()).catch(() => '');
  return `论文：https://arxiv.org/abs/${id}\n\n` + LEAN_PROMPT;
};
const avatar = u => `<img src="https://github.com/${encodeURIComponent(u)}.png?size=64" alt="@${esc(u)}" title="@${esc(u)}" loading="lazy">`;
const ago = iso => { const m = Math.max(0, (Date.now() - Date.parse(iso)) / 60000); return m < 60 ? `${Math.round(m)} 分钟前` : `${Math.round(m / 60)} 小时前`; };

$('#gh-link').href = `https://github.com/${REPO}`;
$('#dispute').href = `${NEW_ISSUE}?title=${encodeURIComponent('[异议] ')}&body=${encodeURIComponent('对哪一条（论文编号 + 结论编号）有异议，理由和依据：\n\n')}`;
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
const listDrawer = (title, placeholder, cls, rows, render, match, empty) => {
  $('#drawer-title').textContent = title;
  $('#drawer-body').innerHTML = `<input class="search" id="drawer-search" type="search" placeholder="${esc(placeholder)}" aria-label="${esc(placeholder)}"><div class="${cls}" id="drawer-list">${rows.map(render).join('')}</div>`;
  const input = $('#drawer-search'), list = $('#drawer-list');
  input.addEventListener('input', () => {
    const q = input.value.trim().toLowerCase().replace(/^@/, '');
    const hits = rows.filter(r => match(r, q));
    list.innerHTML = hits.length ? hits.map(render).join('') : `<div class="empty">${esc(empty)}</div>`;
  });
  $('#drawer').scrollTop = 0;
  tex($('#drawer-body'));
  if (!drawer.open) drawer.showModal();
  input.focus();
};
const expandButton = (btn, count, unit) => {
  btn.style.display = count ? '' : 'none';
  btn.textContent = `查看全部 ${count} ${unit}`;
};
$('#drawer-close').addEventListener('click', () => drawer.close());
overlay.addEventListener('click', e => { if (e.target === overlay) drawer.close(); });
document.addEventListener('keydown', e => { if (e.key === 'Escape' && drawer.open) drawer.close(); });

Promise.all(['overview.json', 'directions.json', 'findings.json', 'papers.json', 'tasks.json', 'claims.json', 'submissions.json', 'leaderboard.json', 'lean_queue.json', 'badges.json'].map(get))
.then(([ov, dirs, findings, papers, tasks, claims, subs, board, leanQ, badges]) => {
  badges = badges || [];
  const pioneer = Object.fromEntries(badges.filter(b => b.badge === 'pioneer').map(b => [b.user, b]));
  const pioneerMark = u => pioneer[u] ? `<img class="badge-mini" src="badges/pioneer.svg" alt="审计先驱者" title="审计先驱者 No.${String(pioneer[u].no).padStart(3, '0')}">` : '';
  leanQ = leanQ || [];
  ov = ov || {}; dirs = dirs || []; findings = findings || []; papers = papers || []; tasks = tasks || [];
  claims = claims || {}; subs = subs || []; board = board || [];
  window.DESK_CLAIMS = claims;
  const live = Object.entries(claims).filter(([, c]) => c.status === 'claimed' || c.status === 'check');
  const topicOf = Object.fromEntries([...tasks, ...papers].map(p => [p.id, p.topic]));
  const titleOf = Object.fromEntries([...tasks, ...papers].map(p => [p.id, p.title]));
  const dirOf = Object.fromEntries(dirs.map(d => [d.id, d]));
  $('#updated').textContent = ov.updated || '—';

  // 总进度条
  const peerDone = tasks.filter(t => claims[t.id] && !['claimed', 'check'].includes(claims[t.id].status)).length;
  const total = papers.length + tasks.length, doing = live.length, todo = tasks.length - doing - peerDone, done = papers.length + peerDone;
  const pct = n => `${(100 * n / total).toFixed(2)}%`;
  $('#pool-bar').innerHTML = `<i class="seg done" style="width:${pct(done)}"></i><i class="seg doing" style="width:${pct(doing)}"></i>`;
  $('#pool-legend').innerHTML = `<span><i class="sw done"></i>已审 <b>${done}</b></span><span><i class="sw doing"></i>进行中 <b>${doing}</b></span><span><i class="sw todo"></i>待领 <b>${todo}</b></span><span>共 ${total} 篇</span>`;
  const people = new Set([...live.map(([, c]) => c.user), ...subs.map(s => s.user)]).size;
  // 参与者交叉一致的结论：按论文合并所有提交里的 confirmed
  const SEV = {'实质性': 3, '轻微': 2, '笔误': 1};
  const inFindings = new Set(findings.map(f => f.paper));
  const peerMap = {};
  subs.filter(x => x.status !== 'rejected' && (x.confirmed || []).length).forEach(x => {
    const g = peerMap[x.paper] || (peerMap[x.paper] = {paper: x.paper, users: new Set(), items: {}});
    g.users.add(x.user);
    x.confirmed.forEach(c => {
      const old = g.items[c.label];
      if (!old || (SEV[c.severity] || 0) < (SEV[old] || 0)) g.items[c.label] = c.severity;
    });
  });
  const peers = Object.values(peerMap).map(g => ({...g, users: [...g.users], top: Math.max(...Object.values(g.items).map(v => SEV[v] || 0))}))
    .sort((a, b) => b.top - a.top || Object.keys(b.items).length - Object.keys(a.items).length);
  $('#kpis').innerHTML = [
    ['red', new Set([...findings.map(f => f.paper), ...leanQ.filter(x => (x.lean || {}).status === 'lean_confirmed').map(x => x.paper)]).size, '篇经 Lean 确认有问题'], ['', badges.filter(b => b.badge === 'pioneer').length, '位审计先驱者'],
    ['', doing, '篇正在审'], ['', people, '位参与者']
  ].map(([c, n, t]) => `<div class="kpi ${c}"><b>${n ?? 0}</b><span>${t}</span></div>`).join('');

  // 方向卡片
  $('#dirs').innerHTML = dirs.map(d => {
    const mine = live.filter(([p]) => topicOf[p] === d.id);
    const all = d.audited + d.open, w = n => `${(100 * n / Math.max(1, all)).toFixed(1)}%`;
    const users = [...new Set(mine.filter(([, c]) => c.status === 'claimed').map(([, c]) => c.user))];
    return `<article class="dir" style="--c:${d.color}">
      <h3>${esc(d.name)}</h3><p>${esc(d.desc)}</p>
      <div class="bar" role="img" aria-label="已审 ${d.audited}，进行中 ${mine.length}，待领 ${d.open - mine.length}"><i class="seg done" style="width:${w(d.audited)}"></i><i class="seg doing" style="width:${w(mine.length)}"></i></div>
      <div class="nums"><span>待领 <b>${d.open - mine.length}</b></span><span>已审 <b>${d.audited}</b></span>${d.issues ? `<span class="bad">问题 <b>${d.issues}</b></span>` : ''}</div>
      <div class="who">${users.length ? users.slice(0, 6).map(avatar).join('') + `<span>${users.length} 人在做</span>` : '<span>还没人在做</span>'}</div>
      <div class="act"><button class="btn primary" type="button" data-next="${d.id}">领一篇</button><button class="btn" type="button" data-browse="${d.id}">看论文</button></div>
      <button class="linkbtn" type="button" data-claim="${d.id}">有能跑命令的 AI 助手（Claude Code、Codex 等）？复制一句话，让它自己领</button>
    </article>`;
  }).join('');

  // 赏金榜：待领论文按引用数排
  const openTasks = tasks.filter(t => !claims[t.id] || claims[t.id].status === 'check');
  const byFame = openTasks.slice().sort((a, b) => (b.citations || 0) - (a.citations || 0));
  const bountyRow = t => {
    const m = bountyOf(t.citations), c = claims[t.id];
    return `<button class="prow" type="button" data-paper="${esc(t.id)}"><span class="mono">${esc(t.id)}</span><span class="t">${esc(t.title || '（标题待补）')}</span><span class="cites">引用 ${t.citations || 0}</span>${m > 1 ? `<span class="tag gold">赏金 ×${m}</span>` : c && c.status === 'check' ? '<span class="tag amber">待交叉复核</span>' : '<span class="tag ok">可领取</span>'}</button>`;
  };
  $('#bounty').innerHTML = byFame.length ? byFame.slice(0, 10).map(bountyRow).join('') : '<div class="empty">待领池空了。去「一起来做」推荐几篇吧。</div>';
  tex($('#bounty'));
  const bountyBtn = $('#bounty-all');
  expandButton(bountyBtn, byFame.length, '篇');
  bountyBtn.addEventListener('click', () => listDrawer(`赏金榜 · ${byFame.length} 篇待领`, '搜索论文编号或标题', 'plist bounty', byFame, bountyRow,
    (t, q) => [t.id, t.title || ''].join(' ').toLowerCase().includes(q), '没有匹配的论文。'));

  // 一起来做
  const HELPS = [
    ['审计论文', '选一个方向领一篇，把 Lean 提示词交给 AI，让它把论文的结论写成 Lean 命题，再提交形式化。赏金榜上的知名论文分数翻倍。', '#dir-title', '去选方向', false],
    ['Lean 形式化', '把论文的结论写成 Lean 命题（不写证明），开 formalise <arXiv 编号> 的 issue；或审核别人的形式化、证明两份形式化等价。Lean 确认的问题按篇 30 分起。', 'prompt/lean-zh.md', '看 Lean 提示词', true],
    ['推荐论文', '把还没人审过的数学、理论计算机论文加进待领池：开一个标题为 add <arXiv 编号> 的 issue，机器人自动查重登记。推荐的论文被两人一致判为实质性问题，推荐人 +5 分。', addURL(), '推荐一篇', true],
    ['完善评分规则', '觉得计分不公平、能被刷分，或者想加新的奖励（比如交叉复核、找出误报）？提建议，讨论后写进规则。', helpURL('[规则建议] ', '现在的规则哪里不合理，建议怎么改：\n\n'), '提建议', true],
    ['开发与维护', '网站、机器人和审计提示词在本仓库，Lean 流水线和定理库在 AI4math，都开源。修 bug、加功能、改文档都欢迎。', `https://github.com/${REPO}/issues`, '看 issue', true],
    ['服务器与稳定性', '缺能长时间跑 Lean 的机器（32 GB 内存以上），也缺人帮忙盯 GitHub Actions、Pages 和机器人故障。', helpURL('[帮忙] 服务器与稳定性', '我能提供 / 我能帮忙：\n\n'), '我能帮忙', true],
    ['宣传推广', '把审计台分享给数学、计算机方向的同学和老师；写介绍、做视频、在群里拉人都算。', helpURL('[帮忙] 宣传推广', '我打算在哪里、怎么宣传：\n\n'), '报名', true],
  ];
  $('#helps').innerHTML = HELPS.map(([t, d, href, b, ext]) => `<article class="help"><h3>${esc(t)}</h3><p>${esc(d)}</p><a class="btn${t === '推荐论文' ? ' primary' : ''}" href="${esc(href)}"${ext ? ' target="_blank" rel="noopener"' : ''}>${esc(b)}</a></article>`).join('');

  // Lean 命题：data/lean.json，按形式化分组
  get('lean.json').then(L => {
    const forms = Object.values((L || {}).forms || {}), lc = (L || {}).claims || {};
    const all = Object.values(lc);
    const confirmed = c => c.status === 'refuted' && (c.equiv || []).some(e => lc[e.other] && lc[e.other].status !== 'retired' && lc[e.other].user.toLowerCase() !== c.user.toLowerCase());
    const ST = {pending: ['待审核', ''], disputed: ['有争议', 'amber'], frozen: ['已冻结 · 可证明或证伪', 'gold'], proved: ['Lean 证明成立', 'ok'], refuted: ['Lean 证伪 · 待独立第二版', 'amber'], retired: ['已作废', '']};
    const l2 = c => confirmed(c) && c.checked;
    const tag = c => { const [n, k] = l2(c) ? ['Lean 确认有问题', 'red'] : confirmed(c) ? ['Lean 证伪 · 双人等价 · 待重算和核对版本', 'amber'] : (ST[c.status] || ['', '']); return `<span class="tag ${k}">${n}</span>`; };
    const issue = (t, b) => `<a href="${NEW_ISSUE}?title=${encodeURIComponent(t)}&body=${encodeURIComponent(b)}" target="_blank" rel="noopener">${esc(t.split(' ')[0])}</a>`;
    const LEANBODY = (goal) => `正文放一个 Lean 文件（\`\`\`lean 代码块），里面有：\n\ntheorem solution : ${goal} := by\n  …\n\n规则见 docs/LEAN_PROCESS.md\n\n\`\`\`lean\nimport Mathlib\n\ntheorem solution : ${goal} := by\n  sorry\n\`\`\`\n`;
    const row = c => `<li><span class="mono">${esc(c.id)}</span> ${esc(c.label)} ${tag(c)}${c.plain ? `<br><span class="hint">${esc(c.plain)}</span>` : ''}
      <span class="links">${c.status === 'frozen' ? issue(`prove ${c.id}`, LEANBODY(`Audit.${c.id}`)) + issue(`refute ${c.id}`, LEANBODY(`¬ Audit.${c.id}`)) : ''}${c.status !== 'retired' ? issue(`misformal ${c.id}`, '形式化哪里和原文不一致（最好附一个很短的 Lean 证明说明它变空洞或变义了）：\n\n') : ''}</span></li>`;
    $('#lean-kpis').innerHTML = [['', forms.length, '份形式化'], ['', all.filter(c => c.status === 'frozen').length, '条已冻结待证'],
      ['', all.filter(c => c.status === 'proved').length, '条 Lean 证明成立'], ['red', all.filter(l2).length, '条 Lean 确认有问题']]
      .map(([k, n, t]) => `<div class="kpi ${k}"><b>${n}</b><span>${t}</span></div>`).join('');
    $('#lean-forms').innerHTML = forms.length ? forms.sort((a, b) => b.issue - a.issue).map(f => {
      const mine = all.filter(c => c.form === f.id);
      return `<details class="f"><summary><span class="mono">${esc(f.id)}</span><span>${esc(f.paper)} ${esc(f.version)} · ${esc(titleOf[f.paper] || '')}</span><span class="tag">${mine.length} 条 · @${esc(f.user)}</span></summary>
        <div class="body"><ul>${mine.map(row).join('')}</ul><p class="links"><a href="https://github.com/${REPO}/blob/main/lean/Audit/${esc(f.id)}.lean" target="_blank" rel="noopener">Lean 文件</a>${issue(`review ${f.id}`, '按清单逐条审核，见 docs/LEAN_PROCESS.md「第二段」：\n\n```json\n{"claims": {"claim_1": {"verdict": "ok", "checklist": {"quantifiers": true, "bounds": true, "hypotheses": true, "conventions": true, "definitions": true, "satisfiable": true, "junk_values": true}, "note": ""}}}\n```\n')}${issue(`formalise ${f.paper}`, '独立再形式化一遍（不要看别人的 Lean 文件），之后可以用 equiv 证明两版等价。格式见 docs/LEAN_PROCESS.md。\n\n')}${links(f.paper)}</p></div></details>`;
    }).join('') : '<div class="empty">还没有。看「一起来做」里的 Lean 提示词，交第一份形式化。</div>';
    $('#found').innerHTML += all.filter(l2).map(c => `<details class="f"><summary><span class="mono">${esc(c.paper)}</span><span>${esc(titleOf[c.paper] || '')} · ${esc(c.label)}</span><span class="tag red">Lean 确认</span></summary>
      <div class="body"><p>${esc(c.plain || c.original)}</p><p class="hint">形式化 @${esc(c.user)} · 证伪 @${esc(c.result.user)}（issue #${c.result.issue}）· 独立第二版等价 · 已重算并核对版本 · ${esc(c.severity || '实质性')} · 尚未人工核实</p>${links(c.paper)}</div></details>`).join('');
  });

  // 定理库：AI4math 导出，内核检查过
  get('library.json').then(lib => {
    lib = lib || [];
    const K = {proved: ['证明', 'ok'], disproved: ['证伪', 'red'], definition: ['定义', '']};
    const n = k => lib.filter(r => r.kind === k).length;
    const fromPaper = lib.filter(r => r.paper).length;
    $('#lib-kpis').innerHTML = [['', lib.length, '条，全部经 Lean 内核检查'], ['', n('proved'), '条证明'], ['red', n('disproved'), '条证伪（含反例）'], ['', fromPaper, '条来自论文']]
      .map(([c, v, t]) => `<div class="kpi ${c}"><b>${v}</b><span>${t}</span></div>`).join('');
    $('#lib-sum').textContent = `浏览和搜索定理库 · ${lib.length} 条`;
    const tabs = [['all', '全部', () => true], ['proved', '证明', r => r.kind === 'proved'], ['disproved', '证伪', r => r.kind === 'disproved'],
                  ['definition', '定义', r => r.kind === 'definition'], ['paper', '来自论文', r => !!r.paper]];
    let tab = 'all';
    const row = r => `<details class="librow"><summary><span class="n">${esc(r.name)}</span>${r.origin && r.origin !== (K[r.kind] || [])[0] ? `<span class="tag">${esc(r.origin)}</span>` : '<span></span>'}<span class="tag ${(K[r.kind] || [])[1] || ''}">${esc((K[r.kind] || [r.kind])[0])}</span></summary>
      <div class="b">${r.informal ? `<div>${esc(r.informal)}</div>` : ''}<pre>${esc(r.statement)}</pre>
      ${r.paper ? `<button class="linkbtn" type="button" data-paper="${esc(r.paper)}">论文 ${esc(r.paper)}</button> · ` : ''}<a class="linkbtn" href="https://github.com/${LIB_REPO}/blob/main/lean/Mathlib2/Shard/${encodeURIComponent(r.shard)}.lean" target="_blank" rel="noopener">Lean 源码（${esc(r.shard)}）</a> · 入库 ${esc(r.at)}</div></details>`;
    const draw = () => {
      const q = $('#lib-search').value.trim().toLowerCase();
      const f = tabs.find(x => x[0] === tab)[2];
      const hits = lib.filter(r => f(r) && (!q || [r.name, r.statement, r.informal, r.paper].join(' ').toLowerCase().includes(q)));
      $('#lib').innerHTML = hits.length ? hits.slice(0, 200).map(row).join('') + (hits.length > 200 ? `<div class="empty">共 ${hits.length} 条，只显示前 200 条，用搜索缩小范围。</div>` : '') : '<div class="empty">没有匹配的定理。</div>';
      $('#lib-tabs').innerHTML = tabs.map(([k, name, g]) => `<button type="button" data-libtab="${k}" aria-pressed="${k === tab}">${name} ${lib.filter(g).length}</button>`).join('');
    };
    $('#lib-search').addEventListener('input', draw);
    $('#lib-tabs').addEventListener('click', e => { const b = e.target.closest('[data-libtab]'); if (b) { tab = b.dataset.libtab; draw(); } });
    $('#lib-box').addEventListener('toggle', () => { if ($('#lib-box').open && !$('#lib').innerHTML) draw(); });
  });

  // 现在谁在做什么：默认只看正在审计；展开按「审计中 → 等交叉复核 → 已定」分组，组内越新越靠前
  const byNewest = (a, b) => Date.parse(b[1].submitted_at || b[1].at) - Date.parse(a[1].submitted_at || a[1].at);
  const stageRows = s => Object.entries(claims).filter(([, c]) => c.status === s).sort(byNewest);
  const doneRows = subs.filter(s => s.status === 'accepted').map(s => [s.paper, {user: s.user, status: 'done', at: s.accepted_at || s.submitted_at || s.at}]).sort(byNewest);
  const allSorted = [...stageRows('claimed'), ...stageRows('check'), ...doneRows];
  const jobRow = ([p, c]) => {
    const used = Math.min(1, (Date.now() - Date.parse(c.at)) / 864e5), d = dirOf[topicOf[p]] || {};
    const t = c.at;
    const label = c.status === 'claimed' ? (c.check_for ? '交叉复核中' : '审计中') : c.status === 'check' ? '等另一个人交叉复核，可以领' : '已定';
    return `<div class="job">${avatar(c.user)}<div class="t"><button class="linkish" data-paper="${esc(p)}" style="all:unset;cursor:pointer"><span class="mono">${esc(p)}</span> ${esc(titleOf[p] || '')}</button>
      <small>@${esc(c.user)} · ${esc(d.name || '')} · ${label}</small></div>
      <div class="lease">${ago(t)}${c.status === 'claimed' ? `<div class="bar"><i class="seg doing" style="width:${(100 * used).toFixed(0)}%"></i></div>` : ''}</div></div>`;
  };
  const recentOf = c => Date.now() - Date.parse(c.submitted_at || c.at) <= 864e5;
  const auditing = allSorted.filter(([, c]) => c.status === 'claimed' && recentOf(c));
  $('#now').innerHTML = auditing.length ? `<div class="now">${auditing.map(jobRow).join('')}</div>`
    : allSorted.length ? '<div class="empty">当前没有正在审计的论文。点「查看全部」看历史记录。</div>'
    : '<div class="empty">现在还没人在做。选一个方向，复制提示词，你就是第一个。</div>';
  const nowBtn = $('#now-all');
  expandButton(nowBtn, allSorted.length, '条');
  nowBtn.addEventListener('click', () => listDrawer(`现在谁在做什么 · ${allSorted.length} 条`, '搜索用户名或论文', 'now', allSorted, jobRow,
    ([p, c], q) => [c.user, titleOf[p] || '', p].join(' ').toLowerCase().includes(q), '没有匹配的记录。'));

  // 已确认的问题
  const links = (id, extra = '') => `<span class="links"><button type="button" data-paper="${esc(id)}">详情</button><a href="https://arxiv.org/abs/${esc(id)}" target="_blank" rel="noopener">论文</a>${extra}</span>`;
  const SEVTAG = {3: 'red', 2: 'amber', 1: ''};
  const LEAN = {queued: ['排队等 Lean 核实', ''], in_progress: ['Lean 核实中', 'amber'], lean_confirmed: ['Lean 确认', 'red'],
                claim_holds: ['Lean 证明原结论成立，线索不成立', 'ok'], formalisations_disagree: ['两份形式化不一致，待人工看', 'amber'],
                formalisation_gap: ['反例落在论文没打算覆盖的情形', 'ok'], unformalisable: ['暂时无法形式化', ''], not_formalised: ['未能形式化', '']};
  const leadOf = (paper, label) => leanQ.find(x => x.paper === paper && (x.aliases || [x.label]).includes(label));
  const leanTag = x => { const [n, c] = LEAN[(x && x.lean && x.lean.status) || 'queued'] || LEAN.queued; return `<span class="tag ${c}">${n}</span>`; };
  const peerBody = g => `<ul>${Object.entries(g.items).sort((a, b) => (SEV[b[1]] || 0) - (SEV[a[1]] || 0)).map(([l, v]) => `<li>${esc(l)} <span class="tag">参与者标注：${esc(v)}</span> ${leanTag(leadOf(g.paper, l))}</li>`).join('')}</ul>
    <p class="hint"><span class="who-inline">${g.users.map(avatar).join('')}</span>&nbsp;&nbsp;${g.users.map(u => '@' + esc(u)).join('、')} 各自独立判 fail</p>${links(g.paper)}`;
  // 展示厅：只放 Lean 确认的问题（审计标准 L2 及以上）。每条写明核实到哪一步
  const STEPS = [['lean', 'Lean 证伪'], ['python', 'Python 独立重算'], ['version', '核对 arXiv 最新版'], ['human', '人工核实'], ['author', '联系作者']];
  const progress = f => `<p class="steps">${STEPS.map(([k, n]) => `<span class="${(f.checks || {})[k] ? 'ok' : 'no'}">${(f.checks || {})[k] ? '✓' : '○'} ${n}</span>`).join('')}</p>`;
  $('#found').innerHTML = findings.map(f => `<details class="f"><summary><span class="mono">${esc(f.paper)}</span><span>${esc(f.title)}</span><span class="tag red">Lean 确认</span></summary>
    <div class="body"><p>${esc(f.text || '')}</p>${progress(f)}${links(f.paper, `<a href="scripts/${esc(f.script)}" target="_blank">验算脚本</a>`)}</div></details>`).join('');
  const leanOk = leanQ.filter(x => x.lean && x.lean.status === 'lean_confirmed' && !inFindings.has(x.paper));
  $('#found').innerHTML += leanOk.map(x => `<details class="f"><summary><span class="mono">${esc(x.paper)}</span><span>${esc(titleOf[x.paper] || '')} · ${esc(x.label)}</span><span class="tag red">Lean 确认</span></summary>
    <div class="body"><p>${esc(x.lean.detail || '')}</p>${progress({checks: x.lean.checks})}<p class="hint">线索来自 ${x.users.map(u => '@' + esc(u)).join('、')}（交叉一致）${x.lean.version ? ` · 核对版本 ${esc(x.lean.version)}` : ''}</p>${links(x.paper)}</div></details>`).join('');
  const shown = new Set([...findings.map(f => f.paper), ...leanOk.map(x => x.paper)]).size;
  $('#found-hint').textContent = `${shown} 篇 · 点一条展开看核实进度`;
  const queued = leanQ.filter(x => ['queued', 'in_progress'].includes((x.lean || {}).status)).length;
  // 待核实的线索：参与者两人都判 fail，未经 Lean 和人工核实
  const peerRows = peers.filter(g => !inFindings.has(g.paper));
  $('#peer-sum').textContent = `历史线索 · ${peerRows.length} 篇 · 待 Lean 形式化 ${queued} 条`;
  $('#peer').innerHTML = peerRows.length ? peerRows.map(g => `<details class="f peer"><summary><span class="mono">${esc(g.paper)}</span><span>${esc(titleOf[g.paper] || '')}</span><span class="tag">待 Lean 核实 · ${Object.keys(g.items).length} 条</span></summary>
    <div class="body"><p class="hint">两位参与者各自用 AI 写脚本、都判 fail。这只是线索，不代表论文有错；严重程度是参与者的标注，正式结论以 Lean 核实为准。</p>${peerBody(g)}</div></details>`).join('')
    : '<div class="empty">还没有。</div>';

  // 审计结果：内部已审 + 参与者提交，默认折叠
  const subsOf = {};
  subs.forEach(x => (subsOf[x.paper] = subsOf[x.paper] || []).push(x));
  const peerOf = Object.fromEntries(peers.map(g => [g.paper, g]));
  const citeOf = Object.fromEntries([...tasks, ...papers].filter(t => t.citations != null).map(t => [t.id, t.citations]));
  const resRows = [
    ...papers.map(p => ({id: p.id, title: p.title, kind: 'ours', p})),
    ...Object.keys(subsOf).filter(id => !papers.some(p => p.id === id) && subsOf[id].some(x => x.status !== 'rejected')).map(id => ({id, title: titleOf[id], kind: 'peer'}))
  ].map(r => ({...r, cites: citeOf[r.id]})).sort((a, b) => (b.cites ?? -1) - (a.cites ?? -1));
  const resTag = r => {
    const g = peerOf[r.id];
    if (r.kind === 'ours' && r.p.substantive) return '<span class="tag red">实质性问题</span>';
    if (g) return '<span class="tag amber">线索 · 待核实</span>';
    if (r.kind === 'ours') return r.p.pending ? `<span class="tag amber">${r.p.pending} 条待复核</span>` : '<span class="tag">已审计</span>';
    const ss = subsOf[r.id].filter(x => x.status !== 'rejected');
    if (ss.some(x => x.status === 'needs_check') || (claims[r.id] || {}).status === 'check') return '<span class="tag amber">等交叉复核</span>';
    return ss.some(x => x.fails) ? '<span class="tag">fail 未获第二人一致</span>' : '<span class="tag ok">未发现问题</span>';
  };
  const resFilters = [['all', '全部'], ['bad', '有问题或线索'], ['ours', '内部审计'], ['peer', '参与者提交']];
  const isBad = r => (r.kind === 'ours' && r.p.substantive) || !!peerOf[r.id];
  let resTab = 'all';
  const resRow = r => `<button class="prow" type="button" data-paper="${esc(r.id)}"><span class="mono">${esc(r.id)}</span><span class="t">${esc(r.title || '（标题待补）')}</span><span class="cites">引用 ${r.cites ?? '?'}</span>${resTag(r)}</button>`;
  const drawRes = () => {
    const q = $('#res-search').value.trim().toLowerCase().replace(/^@/, '');
    const hits = resRows.filter(r => (resTab === 'all' || (resTab === 'bad' ? isBad(r) : r.kind === resTab))
      && [r.id, r.title || '', ...(subsOf[r.id] || []).map(x => x.user)].join(' ').toLowerCase().includes(q));
    $('#res').innerHTML = hits.length ? hits.map(resRow).join('') : '<div class="empty">没有匹配的论文。</div>';
    $('#res-tabs').innerHTML = resFilters.map(([k, n]) => `<button type="button" data-restab="${k}" aria-pressed="${k === resTab}">${n} ${resRows.filter(r => k === 'all' || (k === 'bad' ? isBad(r) : r.kind === k)).length}</button>`).join('');
    tex($('#res'));
  };
  $('#res-sum').textContent = `全部审计结果 · ${resRows.length} 篇（内部 ${papers.length} · 参与者 ${resRows.length - papers.length}）· 按知名度（引用数）排序`;
  $('#res-search').addEventListener('input', drawRes);
  $('#res-tabs').addEventListener('click', e => { const b = e.target.closest('[data-restab]'); if (b) { resTab = b.dataset.restab; drawRes(); } });
  $('#res-box').addEventListener('toggle', () => { if ($('#res-box').open && !$('#res').innerHTML) drawRes(); });
  const STATUS = {accepted: '已通过', needs_check: '等交叉复核', rejected: '已退回'};
  const subsBlock = id => {
    const ss = (subsOf[id] || []).slice().sort((a, b) => Date.parse(b.at) - Date.parse(a.at));
    if (!ss.length) return '';
    return `<div class="subs"><h4>参与者审计记录 · ${ss.length} 份</h4>${ss.map(x => `<details><summary>@${esc(x.user)} · ${STATUS[x.status] || esc(x.status)} · ${x.n ?? (x.claims || []).length} 条结论，fail ${x.fails ?? 0}${(x.confirmed || []).length ? ` · 与他人一致判 fail ${x.confirmed.length} 条（待核实）` : ''} · <a href="https://github.com/${REPO}/issues/${encodeURIComponent(x.issue)}" target="_blank" rel="noopener">issue #${esc(x.issue)}</a></summary>
      <div class="sbody"><p>${esc(x.summary || '')}</p>${(x.claims || []).length ? `<table><tr><th>结论</th><th>判断</th><th>严重程度</th><th>复跑</th></tr>${x.claims.map(c => `<tr><td>${esc(c.label)}</td><td>${esc(c.status)}</td><td>${esc(c.severity || '')}</td><td>${c.agrees === false ? '不一致' : c.agrees ? '一致' : ''}</td></tr>`).join('')}</table>` : ''}</div></details>`).join('')}</div>`;
  };
  window.DESK_SUBS = subsBlock;

  // 贡献榜：两人一致的问题按最高档计分；其余复跑通过的 1 分；复跑没通过不上榜
  const sevOf = b => Object.keys(b.sev || {}).filter(k => b.sev[k]).map(k => `${k} ${b.sev[k]}`).join('、');
  const boardView = board.map((b, i) => ({...b, rank: i + 1}));
  const rankRow = b => {
    const sev = sevOf(b);
    const L = b.lean || {};
    const lean = b.lean_points ? `Lean ${b.lean_points} 分（${[['formalise', '形式化', '篇'], ['review', '审核', '篇'], ['equiv', '等价', '对'], ['prove', '证明', '条'], ['refute', '确认问题', '篇'], ['refute_misprint', '笔误', '篇'], ['correct', '更正', '条']].filter(([k]) => L[k]).map(([k, n, u]) => `${n} ${L[k]} ${u}`).join('、')}）` : '';
    const clue = b.clue_points ? `线索 ${b.clue_points} 分（Python 时期：已定 ${b.reviewed ?? 0} 篇${sev ? `：${sev}` : ''}${b.recommended ? ` · 推荐命中 ${b.recommended} 篇` : ''}）` : '';
    return `<div class="rrow"><span class="pos">${b.rank}</span>${avatar(b.user)}<a class="name" href="https://github.com/${encodeURIComponent(b.user)}" target="_blank" rel="noopener">@${esc(b.user)}${pioneerMark(b.user)}</a><b class="pts">${b.points} 分</b><span class="cnt">${[lean, clue].filter(Boolean).join(' · ')}</span></div>`;
  };
  $('#rank').innerHTML = boardView.length ? `<div class="rank">${boardView.slice(0, 5).map(rankRow).join('')}</div>` : '<div class="empty">还没有人上榜。提交并通过复跑的审计会出现在这里。</div>';
  // 审计先驱者：Python 流程停收前的全部贡献者
  $('#pioneers').innerHTML = badges.filter(b => b.badge === 'pioneer').sort((a, b) => a.no - b.no).map(b => `<a class="pioneer" href="https://github.com/${encodeURIComponent(b.user)}" target="_blank" rel="noopener" title="${esc(b.note)}">${avatar(b.user)}<span class="no">No.${String(b.no).padStart(3, '0')}</span><span class="who">@${esc(b.user)}</span></a>`).join('');
  const allBtn = $('#rank-all');
  expandButton(allBtn, boardView.length, '人');
  allBtn.addEventListener('click', () => listDrawer(`贡献榜 · ${boardView.length} 人`, '搜索 GitHub 用户名', 'rank', boardView, rankRow,
    (b, q) => b.user.toLowerCase().includes(q), '没有匹配的用户。'));
  tex(document.body);

  // 抽屉：方向里的论文
  const status = p => {
    const c = claims[p.id];
    if (p.kind === 'open') return c && c.status === 'claimed' ? `<span class="tag amber">@${esc(c.user)} 在做</span>` : c && c.status === 'check' ? '<span class="tag amber">待交叉复核，可领取</span>' : c && c.status === 'done' ? '<span class="tag">已审完</span>' : '<span class="tag ok">可领取</span>';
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
      const c = claims[id], free = !c || c.status === 'check';
      $('#drawer-body').innerHTML = `${back}<a class="btn" href="https://arxiv.org/abs/${esc(id)}" target="_blank" rel="noopener">arXiv 原文</a>
        <h3>${esc(t.title)}</h3><p>${status({...t, kind: 'open'})} ${t.year || ''} ${esc(t.field || '')}${t.citations ? ` · 引用 ${t.citations}` : ''}${bountyOf(t.citations) > 1 ? ` <span class="tag gold">赏金 ×${bountyOf(t.citations)}：Lean 确认的问题按 ${bountyOf(t.citations)} 倍计分</span>` : ''}${t.added_by ? ` · @${esc(t.added_by)} 推荐` : ''}</p>${t.why ? `<p class="hint">${esc(t.why)}</p>` : ''}
        <ol class="howto">
          <li><b>领取</b>${free ? '' : '（已被领取，可以换一篇）'}：<a class="btn primary" href="${claimURL(id)}" target="_blank" rel="noopener">在 GitHub 上领取</a><span class="hint">打开后点一下 Create 就行，需要登录 GitHub。</span></li>
          <li><b>形式化</b>：<button class="btn" type="button" data-audit="${esc(id)}">复制 Lean 提示词</button><span class="hint">交给 Claude、ChatGPT、DeepSeek 等 AI，它会写出一段 JSON 和一个 Lean 文件；最好让它在 Lean 4.36 + Mathlib 下编译通过。</span></li>
          <li><b>提交</b>：<a class="btn" href="${formaliseURL(id)}" target="_blank" rel="noopener">在 GitHub 上提交形式化</a><span class="hint">把 JSON 和 Lean 粘贴进去，点 Create。机器人在沙箱里用 Lean 检查并回复编号。</span></li>
        </ol>${subsBlock(id)}`;
    } else if (p) {
      $('#drawer-body').innerHTML = `${back}<a class="btn" href="https://arxiv.org/abs/${esc(id)}" target="_blank" rel="noopener">arXiv 原文</a>
        <h3>${esc(p.title)}</h3><p>${status({...p, kind: 'audited'})} 命题 ${p.statements} 条 · Lean 证明 ${p.proved} · 证伪 ${p.disproved}${p.ours ? ` · 我们写错 ${p.ours}（已剔除）` : ''}</p>
        <div class="report" id="report">正在加载审计报告…</div>${subsBlock(id)}`;
      try {
        const r = await fetch(`reports/${encodeURIComponent(id)}.md`);
        const md = r.ok ? await r.text() : '';
        $('#report').innerHTML = md && window.marked ? marked.parse(md.replace(/</g, '&lt;')) : '暂无报告。';
      } catch { $('#report').textContent = '报告加载失败。'; }
    } else {
      $('#drawer-body').innerHTML = `<a class="btn" href="https://arxiv.org/abs/${esc(id)}" target="_blank" rel="noopener">arXiv 原文</a><h3>${esc(titleOf[id] || '')}</h3>${subsBlock(id) || '<div class="empty">暂无记录。</div>'}`;
    }
    tex($('#drawer-body'));
    $('#drawer').scrollTop = 0; if (!drawer.open) drawer.showModal();
  };
  document.addEventListener('click', e => {
    const el = e.target.closest('[data-claim],[data-browse],[data-paper],[data-tab],[data-cmd],[data-audit],[data-next]');
    if (!el) return;
    if (el.dataset.claim) copy(promptFor(dirOf[el.dataset.claim]), '已复制，粘贴给你的 AI 助手');
    else if (el.dataset.browse) browse(el.dataset.browse);
    else if (el.dataset.tab) browse(el.dataset.dir, el.dataset.tab);
    else if (el.dataset.paper) paper(el.dataset.paper);
    else if (el.dataset.cmd) copy(el.dataset.cmd);
    else if (el.dataset.audit) auditPrompt(el.dataset.audit).then(t => copy(t, '已复制审计提示词，粘贴给你的 AI'));
    else if (el.dataset.next) {
      const t = tasks.find(x => x.topic === el.dataset.next && claims[x.id] && claims[x.id].status === 'check') || tasks.find(x => x.topic === el.dataset.next && !claims[x.id]);
      if (t) paper(t.id); else toast('这个方向暂时没有可领取的论文');
    }
  });
});
})();
