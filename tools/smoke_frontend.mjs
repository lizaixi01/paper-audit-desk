// 前端冒烟测试：不依赖任何 npm 包，只用 Node 24 内置模块 + 本机 Chrome/Edge。
// 用法：node tools/smoke_frontend.mjs（或 pnpm test:frontend）
// 可用环境变量覆盖：CHROME_PATH 指定浏览器可执行文件，PYTHON 指定 python 命令。
import { spawn, spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const HOST = '127.0.0.1';
const NAV_TIMEOUT = 45000;
const IS_WIN = process.platform === 'win32';

const assertions = [];
const pageErrors = [];
let httpServer = null;
let httpSpawnError = null;
let browser = null;
let browserSpawnError = null;
let browserStderr = '';
let cdp = null;
let userDataDir = '';
let cleaned = false;

const sleep = ms => new Promise(r => setTimeout(r, ms));
function sleepSync(ms) {
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);
}

function brief(value, limit = 600) {
  let text;
  try {
    text = typeof value === 'string' ? value : JSON.stringify(value);
  } catch (e) {
    text = String(value);
  }
  if (text == null) text = String(value);
  return text.length > limit ? text.slice(0, limit) + '…' : text;
}

function check(name, pass, actual) {
  assertions.push({ name, pass, actual });
  if (pass) console.log('PASS  ' + name + (actual === undefined ? '' : '  →  ' + brief(actual, 300)));
  else console.log('FAIL  ' + name + '  实际值: ' + brief(actual));
}

const isDigits = s => typeof s === 'string' && s.length > 0 && /^[0-9]+$/.test(s);

function freePort() {
  return new Promise((resolvePort, reject) => {
    const srv = createServer();
    srv.unref();
    srv.once('error', reject);
    srv.listen(0, HOST, () => {
      const port = srv.address().port;
      srv.close(() => resolvePort(port));
    });
  });
}

function startHttpServer(port) {
  const python = process.env.PYTHON || (IS_WIN ? 'python' : 'python3');
  const child = spawn(python, ['-m', 'http.server', String(port), '--bind', HOST], {
    cwd: ROOT,
    stdio: 'ignore',
    windowsHide: true,
  });
  child.on('error', err => { httpSpawnError = err; });
  return child;
}

async function waitHttp(port, timeout = 20000) {
  const started = Date.now();
  const python = process.env.PYTHON || (IS_WIN ? 'python' : 'python3');
  let last = '无响应';
  while (Date.now() - started < timeout) {
    if (httpSpawnError) {
      throw new Error('无法启动 python http.server（命令：' + python + '）：' + httpSpawnError.message);
    }
    if (httpServer && httpServer.exitCode !== null) {
      throw new Error('python http.server 提前退出，exitCode=' + httpServer.exitCode);
    }
    try {
      const res = await fetch('http://' + HOST + ':' + port + '/index.html', { signal: AbortSignal.timeout(1500) });
      if (res.ok) return;
      last = 'HTTP ' + res.status;
    } catch (e) {
      last = e.message;
    }
    await sleep(120);
  }
  throw new Error('http.server 在 ' + timeout + 'ms 内未就绪：' + last);
}

function findBrowser() {
  const override = process.env.CHROME_PATH;
  if (override) {
    const path = resolve(override);
    if (!existsSync(path)) throw new Error('CHROME_PATH 指向的浏览器不存在：' + override);
    return path;
  }
  const candidates = [];
  if (IS_WIN) {
    const bases = [
      process.env.PROGRAMFILES,
      process.env['PROGRAMFILES(X86)'],
      process.env.LOCALAPPDATA,
    ];
    for (const base of bases) {
      if (!base) continue;
      candidates.push(join(base, 'Google', 'Chrome', 'Application', 'chrome.exe'));
      candidates.push(join(base, 'Microsoft', 'Edge', 'Application', 'msedge.exe'));
    }
  } else if (process.platform === 'darwin') {
    candidates.push(
      '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
      '/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge',
      '/Applications/Chromium.app/Contents/MacOS/Chromium',
    );
  } else {
    candidates.push(
      '/usr/bin/google-chrome',
      '/usr/bin/google-chrome-stable',
      '/usr/bin/chromium',
      '/usr/bin/chromium-browser',
      '/snap/bin/chromium',
    );
  }
  const hit = candidates.find(path => path && existsSync(path));
  if (!hit) {
    throw new Error(
      '找不到本机 Chrome/Edge。请设置环境变量 CHROME_PATH 指向浏览器可执行文件，例如：\n' +
      '  Windows: set CHROME_PATH=C:\\Program Files\\Google\\Chrome\\Application\\chrome.exe\n' +
      '  macOS/Linux: export CHROME_PATH=/usr/bin/google-chrome',
    );
  }
  return hit;
}

function launchBrowser(browserPath, debugPort, dir) {
  const args = [
    '--headless=new',
    '--remote-debugging-port=' + debugPort,
    '--user-data-dir=' + dir,
    '--no-first-run',
    '--no-default-browser-check',
    '--disable-gpu',
    '--disable-extensions',
    '--disable-background-networking',
    '--disable-background-timer-throttling',
    '--disable-renderer-backgrounding',
    '--disable-sync',
    '--disable-component-update',
    '--metrics-recording-only',
    '--mute-audio',
    '--hide-scrollbars',
    '--window-size=1440,1000',
    '--remote-allow-origins=*',
    'about:blank',
  ];
  const child = spawn(browserPath, args, { stdio: ['ignore', 'ignore', 'pipe'], windowsHide: true });
  child.on('error', err => { browserSpawnError = err; });
  if (child.stderr) {
    child.stderr.setEncoding('utf8');
    child.stderr.on('data', chunk => { browserStderr = (browserStderr + chunk).slice(-20000); });
  }
  return child;
}

async function waitDebugger(port, timeout = 25000) {
  const started = Date.now();
  let last = '无响应';
  while (Date.now() - started < timeout) {
    if (browserSpawnError) throw new Error('无法启动浏览器：' + browserSpawnError.message);
    if (browser && browser.exitCode !== null) {
      throw new Error('浏览器提前退出，exitCode=' + browser.exitCode + '\n' + browserStderr.trim().slice(-2000));
    }
    try {
      const res = await fetch('http://' + HOST + ':' + port + '/json/version', { signal: AbortSignal.timeout(1500) });
      if (res.ok) return await res.json();
      last = 'HTTP ' + res.status;
    } catch (e) {
      last = e.message;
    }
    await sleep(150);
  }
  throw new Error('Chrome DevTools 在 ' + timeout + 'ms 内未就绪：' + last);
}

async function waitPageTarget(port, timeout = 10000) {
  const started = Date.now();
  let last = '无响应';
  while (Date.now() - started < timeout) {
    try {
      const res = await fetch('http://' + HOST + ':' + port + '/json/list', { signal: AbortSignal.timeout(1000) });
      const list = await res.json();
      const page = list.find(t => t.type === 'page' && t.webSocketDebuggerUrl);
      if (page) return page;
      last = 'targets=' + list.map(t => t.type).join(',');
    } catch (e) {
      last = e.message;
    }
    await sleep(100);
  }
  try {
    const res = await fetch('http://' + HOST + ':' + port + '/json/new?about:blank', {
      method: 'PUT',
      signal: AbortSignal.timeout(3000),
    });
    if (res.ok) {
      const target = await res.json();
      if (target.webSocketDebuggerUrl) return target;
    }
  } catch (e) {
    last += '；新建页签失败：' + e.message;
  }
  throw new Error('找不到可用的 Chrome page target：' + last);
}

class Cdp {
  constructor(wsUrl) {
    this.wsUrl = wsUrl;
    this.ws = null;
    this.seq = 0;
    this.pending = new Map();
  }

  async connect() {
    const ws = new WebSocket(this.wsUrl);
    this.ws = ws;
    await new Promise((resolveOpen, reject) => {
      const timer = setTimeout(() => reject(new Error('连接 CDP WebSocket 超时')), 10000);
      ws.addEventListener('open', () => { clearTimeout(timer); resolveOpen(); }, { once: true });
      ws.addEventListener('error', () => { clearTimeout(timer); reject(new Error('CDP WebSocket 连接失败')); }, { once: true });
    });
    ws.addEventListener('message', event => this._onMessage(event));
    ws.addEventListener('close', () => {
      for (const entry of this.pending.values()) {
        clearTimeout(entry.timer);
        entry.reject(new Error('CDP 连接已关闭'));
      }
      this.pending.clear();
    });
  }

  _onMessage(event) {
    let msg;
    try {
      const raw = typeof event.data === 'string' ? event.data : Buffer.from(event.data).toString('utf8');
      msg = JSON.parse(raw);
    } catch (e) {
      return;
    }
    if (msg.id && this.pending.has(msg.id)) {
      const entry = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      clearTimeout(entry.timer);
      if (msg.error) entry.reject(new Error(msg.error.message + (msg.error.data ? ' (' + msg.error.data + ')' : '')));
      else entry.resolve(msg.result);
      return;
    }
    if (msg.method === 'Runtime.exceptionThrown') {
      const d = msg.params && msg.params.exceptionDetails;
      pageErrors.push((d && d.exception && d.exception.description) || (d && d.text) || '页面脚本异常');
    } else if (msg.method === 'Runtime.consoleAPICalled' && msg.params && msg.params.type === 'error') {
      const args = (msg.params.args || []).map(a => (a.value != null ? a.value : a.description || '')).join(' ');
      pageErrors.push('console.error: ' + args);
    }
  }

  send(method, params = {}) {
    const id = ++this.seq;
    return new Promise((resolveSend, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error('CDP ' + method + ' 超时'));
      }, 30000);
      this.pending.set(id, { resolve: resolveSend, reject, timer });
      try {
        this.ws.send(JSON.stringify({ id, method, params }));
      } catch (e) {
        clearTimeout(timer);
        this.pending.delete(id);
        reject(e);
      }
    });
  }

  close() {
    try { this.ws && this.ws.close(); } catch (e) { /* ignore */ }
  }
}

async function evaluate(expression) {
  const result = await cdp.send('Runtime.evaluate', {
    expression,
    returnByValue: true,
    awaitPromise: true,
    userGesture: true,
  });
  if (result.exceptionDetails) {
    const d = result.exceptionDetails;
    throw new Error('页面脚本异常：' + ((d.exception && d.exception.description) || d.text || 'unknown'));
  }
  return result.result ? result.result.value : undefined;
}

async function waitFor(label, fn, timeout = NAV_TIMEOUT) {
  const started = Date.now();
  let last = null;
  while (Date.now() - started < timeout) {
    try {
      const value = await fn();
      if (value) return value;
    } catch (e) {
      last = e;
    }
    await sleep(100);
  }
  throw new Error(label + ' 超时（' + timeout + 'ms）' + (last ? '；最后一次错误：' + last.message : ''));
}

let httpPort = 0;

async function navigate(path, readyExpression, label) {
  await cdp.send('Page.navigate', { url: 'http://' + HOST + ':' + httpPort + '/' + path });
  await waitFor(label, async () => (await evaluate(readyExpression)) === true, NAV_TIMEOUT);
}

async function waitFonts() {
  try {
    await waitFor('字体就绪', async () => (await evaluate('document.fonts.status === \'loaded\'')) === true, 8000);
  } catch (e) { /* 字体请求被阻断时用当前已生效的字体量，误差由容差吸收 */ }
}

async function runSuite(name, fn) {
  pageErrors.length = 0;
  try {
    await fn();
  } catch (e) {
    const extra = pageErrors.length ? '；页面错误：' + pageErrors.slice(-3).join(' | ') : '';
    check(name + ' 页面套件', false, (e && e.message ? e.message : String(e)) + extra);
  }
  if (pageErrors.length) check(name + ' 页面无未捕获错误', false, pageErrors.slice(-3).join(' | '));
}

/* 页面就绪条件：每一条都带上 location，避免导航过程中读到旧文档。 */
const READY_INDEX = "location.pathname === '/index.html' && !!document.querySelector('#dirs .dir') && !!document.querySelector('#pool-legend b') && document.querySelectorAll('#kpis .kpi').length > 0";

const READY_RESULTS = "location.pathname === '/results.html' && !new URLSearchParams(location.search).has('paper') && document.querySelectorAll('#res .prow').length === 20 && !!document.querySelector('#res + .pager .pager-info')";

const READY_DEEP = "location.pathname === '/results.html' && new URLSearchParams(location.search).get('paper') === '2210.12249' && !!document.getElementById('drawer') && document.getElementById('drawer').open === true";

const READY_FINDINGS = "location.pathname === '/findings.html' && location.hash === '#p-2210.12249' && (() => { const el = document.getElementById('p-2210.12249'); return !!el && el.open === true && window.scrollY > 0; })()";

const READY_COMMUNITY = "location.pathname === '/community.html' && document.querySelectorAll('#now .job small').length > 0";

const READY_JOIN = "location.pathname === '/join.html' && document.querySelectorAll('[data-open]').length === 6 && Array.from(document.querySelectorAll('[data-open]')).every(n => { const text = n.textContent.trim(); return text.length > 0 && Array.from(text).every(ch => ch >= '0' && ch <= '9'); })";

const INDEX_DATA = `(() => {
  const names = [];
  for (const entry of performance.getEntriesByType('resource')) {
    let pathname;
    try { pathname = new URL(entry.name).pathname; } catch (e) { continue; }
    if (pathname.startsWith('/data/') && pathname.endsWith('.json')) names.push(pathname.slice(6, -5));
  }
  const drawer = document.getElementById('drawer');
  const legend = document.getElementById('pool-legend');
  return {
    names: Array.from(new Set(names)).sort(),
    cards: document.querySelectorAll('#dirs .dir').length,
    kpis: Array.from(document.querySelectorAll('#kpis .kpi b')).map(n => n.textContent.trim()),
    kpiCount: document.querySelectorAll('#kpis .kpi').length,
    legend: Array.from(document.querySelectorAll('#pool-legend b')).map(n => n.textContent.trim()),
    legendText: legend ? legend.textContent.trim() : '',
    lightDismiss: drawer ? drawer.lightDismiss : null,
    theme: document.documentElement.dataset.theme,
    themePressed: (document.getElementById('theme') || {}).getAttribute ? document.getElementById('theme').getAttribute('aria-pressed') : null,
    leanForms: document.querySelectorAll('#lean-forms details.f').length,
    leanKpis: document.querySelectorAll('#lean-kpis .kpi').length,
  };
})()`;

const RESULTS_DATA = `(() => {
  const info = document.querySelector('#res + .pager .pager-info');
  const drawer = document.getElementById('drawer');
  const firstId = document.querySelector('#res .prow .mono');
  return {
    rows: document.querySelectorAll('#res .prow').length,
    info: info ? info.textContent.trim() : '',
    firstId: firstId ? firstId.textContent.trim() : '',
    lightDismiss: drawer ? drawer.lightDismiss : null,
  };
})()`;

const NEXT_CLICK = `(() => {
  const button = document.querySelector('#res + .pager [data-page="next"]');
  if (!button) return false;
  button.click();
  return true;
})()`;

const searchInputExpression = query => `(() => {
  const value = ${JSON.stringify(query)};
  const host = document.getElementById('res-search');
  if (!host) return null;
  host.value = value;
  const inner = host.shadowRoot ? host.shadowRoot.querySelector('input') : null;
  if (inner) {
    inner.value = value;
    inner.dispatchEvent(new Event('input', { bubbles: true, composed: true }));
  }
  host.dispatchEvent(new Event('input', { bubbles: true }));
  return host.value;
})()`;

const DEEP_REPORT = `(() => {
  const el = document.getElementById('report');
  if (!el) return null;
  const text = el.textContent.trim();
  const failed = ['正在加载审计报告', '暂无报告', '报告渲染组件未加载', '报告加载失败'].some(s => text.includes(s));
  if (!text || failed) return null;
  if (!el.querySelector('h1, h2, h3, h4, p, pre, table, ul, ol, .katex')) return null;
  return { length: text.length, head: text.slice(0, 80) };
})()`;

const DEEP_STATE = `(() => {
  const drawer = document.getElementById('drawer');
  const title = document.querySelector('#drawer-body h3');
  return {
    open: drawer ? drawer.open : null,
    search: location.search,
    lightDismiss: drawer ? drawer.lightDismiss : null,
    titleKatex: title ? title.querySelectorAll('.katex').length : 0,
  };
})()`;

const CLOSE_DRAWER = `(() => {
  if (!window.DESK || typeof window.DESK.closeDrawer !== 'function') return { error: 'window.DESK.closeDrawer 不存在' };
  window.DESK.closeDrawer();
  const drawer = document.getElementById('drawer');
  return { search: location.search, open: drawer ? drawer.open : null, href: location.href };
})()`;

const OPEN_TEST_DRAWER = "(() => { window.DESK.openDrawer('测试', '<p>mask test</p>'); return true; })()";
const DRAWER_LOCK_STATE = `(() => {
  const drawer = document.getElementById('drawer');
  return { open: drawer ? drawer.open : null, locked: document.documentElement.classList.contains('wa-scroll-lock') };
})()`;
const MASK_CLOSE = `(() => {
  const drawer = document.getElementById('drawer');
  if (!drawer || !drawer.drawer) return false;
  drawer.drawer.dispatchEvent(new PointerEvent('pointerdown', { bubbles: true, clientX: 1, clientY: 1 }));
  return true;
})()`;

const BADGE_FIT = `(() => {
  const bad = [];
  let checked = 0;
  const ctx = document.createElement('canvas').getContext('2d');
  document.querySelectorAll('#res .prow wa-badge, #bounty .prow wa-badge, #found .prow wa-badge').forEach(host => {
    const base = host.shadowRoot && host.shadowRoot.querySelector('[part~="base"]');
    if (!base) return;
    checked += 1;
    const cs = getComputedStyle(base);
    ctx.font = cs.fontWeight + ' ' + cs.fontSize + ' ' + cs.fontFamily;
    const textW = ctx.measureText(host.textContent.trim()).width;
    const boxW = base.clientWidth;
    const h = host.getBoundingClientRect();
    const clipped = textW > boxW + 3; // 文字比自己的盒子宽：被裁掉（或被迫换行）
    const wrapped = h.height > 26;    // 列表状态徽标应单行（单行 23px，换行 35px 起）
    if (clipped || wrapped) {
      bad.push({ text: host.textContent.trim(), textW: Math.round(textW), boxW, hostH: Math.round(h.height) });
    }
  });
  return { bad, checked };
})()`;

const CLAIM_DATA = `(() => {
  const rows = Array.from(document.querySelectorAll('#bounty .prow'));
  const buttons = rows.map(r => r.querySelector('[data-claim]')).filter(Boolean);
  if (!buttons.length) return { rows: rows.length, buttons: 0 };
  const btn = buttons[0];
  const id = btn.dataset.claim;
  btn.click();
  const drawer = document.getElementById('drawer');
  const pre = document.getElementById('claim-prompt-text');
  const title = document.querySelector('#drawer-body h3');
  const copyBtn = document.querySelector('#drawer-body [data-copy="#claim-prompt-text"]');
  return {
    rows: rows.length,
    buttons: buttons.length,
    id,
    open: drawer ? drawer.open : null,
    title: title ? title.textContent.trim() : '',
    text: pre ? pre.textContent : '',
    copyTarget: !!(copyBtn && pre),
  };
})()`;

const FINDINGS_DATA = `(() => {
  const el = document.getElementById('p-2210.12249');
  const drawer = document.getElementById('drawer');
  return {
    exists: !!el,
    open: el ? el.open : null,
    scrollY: window.scrollY,
    lightDismiss: drawer ? drawer.lightDismiss : null,
  };
})()`;

const COMMUNITY_DATA = `(() => {
  const rows = Array.from(document.querySelectorAll('#now .job small')).map(n => n.textContent);
  const drawer = document.getElementById('drawer');
  return { rows, lightDismiss: drawer ? drawer.lightDismiss : null };
})()`;

const COPY_WIRING = `(() => {
  const btns = Array.from(document.querySelectorAll('[data-copy]'));
  const broken = btns.filter(btn => {
    try { return !document.querySelector(btn.dataset.copy); } catch (e) { return true; }
  }).map(btn => btn.dataset.copy);
  return { count: btns.length, broken };
})()`;

const JOIN_DATA = `(() => {
  const nodes = Array.from(document.querySelectorAll('[data-open]'));
  const drawer = document.getElementById('drawer');
  return {
    values: nodes.map(n => ({ key: n.dataset.open || '', text: n.textContent.trim() })),
    lightDismiss: drawer ? drawer.lightDismiss : null,
  };
})()`;

function parseTotal(info) {
  const match = /共\s*([0-9]+)\s*[篇条人]/.exec(info || '');
  return match ? Number(match[1]) : null;
}

/* ── 各页断言 ────────────────────────────────────────────── */

async function suiteIndex() {
  await navigate('index.html', READY_INDEX, 'index 数据渲染');
  const d = await evaluate(INDEX_DATA);

  const expected = ['overview', 'directions', 'tasks', 'claims', 'findings', 'leaderboard', 'lean', 'badges'].sort();
  check('A1 index 只请求规定的 8 个 data/*.json', d.names.join(',') === expected.join(','), d.names);
  check('A2 index 渲染 6 张方向卡', d.cards === 6, d.cards);
  check('A3 index KPI 4 项且数字非空',
    d.kpiCount === 4 && d.kpis.length === 4 && d.kpis.every(isDigits),
    { count: d.kpiCount, values: d.kpis });
  check('A4 index 图例 3 个数字且含「共 N 篇」',
    d.legend.length === 3 && d.legend.every(isDigits) && /共\s*[0-9]+\s*篇/.test(d.legendText),
    { legend: d.legend, text: d.legendText });
  check('G1 index #drawer.lightDismiss === true', d.lightDismiss === true, d.lightDismiss);
  check('A5 index 主题按钮 aria-pressed 与 data-theme 一致',
    d.themePressed === String(d.theme === 'dark'), { theme: d.theme, pressed: d.themePressed });
  check('A6 index Lean 命题区已渲染（KPI 4 项且至少 1 份形式化）',
    d.leanKpis === 4 && d.leanForms >= 1, { kpis: d.leanKpis, forms: d.leanForms });

  await evaluate(OPEN_TEST_DRAWER);
  await waitFor('测试 drawer 打开', async () => (await evaluate(DRAWER_LOCK_STATE)).open === true, 5000);
  await evaluate(MASK_CLOSE);
  const maskState = await waitFor('遮罩点击关闭 drawer', async () => {
    const state = await evaluate(DRAWER_LOCK_STATE);
    return state.open === false ? state : null;
  }, 8000);
  check('G2 遮罩点击可关闭 drawer 且解锁背景滚动', maskState.open === false && maskState.locked === false, maskState);

  await waitFonts();
  const fit = await evaluate(BADGE_FIT);
  check('A7 概览徽标文字不超出徽标底色（不裁字）', fit.bad.length === 0 && fit.checked >= 3, fit);

  const claim = await evaluate(CLAIM_DATA);
  check('A8 赏金榜每行都有「领题 prompt」按钮', claim.rows > 0 && claim.buttons === claim.rows, { rows: claim.rows, buttons: claim.buttons });
  check('A9 点「领题 prompt」打开抽屉并给出该题专用 prompt',
    claim.open === true && !!claim.id
      && claim.text.includes('https://arxiv.org/abs/' + claim.id)
      && claim.text.includes('desk.py claim ' + claim.id)
      && claim.text.includes('desk.py formalise ' + claim.id)
      && claim.text.includes('desk.py lean-check')
      && claim.text.includes('prompt/lean-zh.md'),
    { id: claim.id, open: claim.open, head: (claim.text || '').slice(0, 140) });
  check('A10 领题抽屉里的「复制」指向 prompt 本体', claim.copyTarget === true, claim.copyTarget);
  await evaluate('(() => { window.DESK.closeDrawer(); return true; })()');
}

async function suiteResults() {
  await navigate('results.html', READY_RESULTS, 'results 列表首屏');
  const first = await evaluate(RESULTS_DATA);
  check('B1 results 首屏 #res .prow 数量为 20', first.rows === 20, first.rows);
  check('B2 results 分页显示第 1 页', first.info.startsWith('第 1 /'), first.info);
  await waitFonts();
  const fit = await evaluate(BADGE_FIT);
  check('B9 结果页徽标文字不超出徽标底色（不裁字）', fit.bad.length === 0 && fit.checked >= 20, fit);
  check('G7 results #drawer.lightDismiss === true', first.lightDismiss === true, first.lightDismiss);
  const initialTotal = parseTotal(first.info);

  const clicked = await evaluate(NEXT_CLICK);
  check('B3 能点到「下一页」', clicked === true, clicked);
  const second = await waitFor('results 下一页', async () => {
    const value = await evaluate(RESULTS_DATA);
    return value.rows === 20 && value.info.startsWith('第 2 /') ? value : null;
  });
  check('B4 下一页仍为 20 行', second.rows === 20, second.rows);
  check('B5 下一页页码为第 2 页', second.info.startsWith('第 2 /'), second.info);

  const typed = await evaluate(searchInputExpression(second.firstId));
  check('B6 #res-search 输入框接受输入', !!second.firstId && typed === second.firstId, { query: second.firstId, typed });
  const searched = await waitFor('results 搜索回到第 1 页', async () => {
    const value = await evaluate(RESULTS_DATA);
    return value.rows >= 1 && value.rows <= 20 && value.info.startsWith('第 1 /') ? value : null;
  });
  const searchTotal = parseTotal(searched.info);
  check('B7 搜索后分页回到第 1 页', searched.info.startsWith('第 1 /'), searched.info);
  check('B8 搜索实际过滤了列表',
    searchTotal != null && initialTotal != null && searchTotal > 0 && searchTotal < initialTotal,
    { initialTotal, searchTotal, rows: searched.rows });
}

async function suiteDeepLink() {
  await navigate('results.html?paper=2210.12249', READY_DEEP, 'results 深链抽屉');
  const report = await waitFor('results 深链审计报告', async () => evaluate(DEEP_REPORT), 30000);
  const state = await evaluate(DEEP_STATE);
  check('C1 深链打开 drawer', state.open === true, state.open);
  check('C2 深链 #report 有内容', report.length > 0, report);
  check('C2b 深链抽屉标题中的公式已渲染', state.titleKatex > 0, state.titleKatex);
  check('G3 results 深链 #drawer.lightDismiss === true', state.lightDismiss === true, state.lightDismiss);

  const closed = await evaluate(CLOSE_DRAWER);
  check('C3 closeDrawer() 后 drawer 关闭', closed.open === false, closed.open);
  check('C4 closeDrawer() 后 URL 不含 paper', !String(closed.search || '').includes('paper'), closed);
}

async function suiteFindings() {
  await navigate('findings.html#p-2210.12249', READY_FINDINGS, 'findings 深链定位');
  const d = await evaluate(FINDINGS_DATA);
  check('D1 findings 目标 details 已展开', d.exists === true && d.open === true, d);
  check('D2 findings 深链页面已滚动 scrollY > 0', d.scrollY > 0, d.scrollY);
  check('G4 findings #drawer.lightDismiss === true', d.lightDismiss === true, d.lightDismiss);
}

async function suiteCommunity(dirNames) {
  await navigate('community.html', READY_COMMUNITY, 'community 渲染');
  const d = await evaluate(COMMUNITY_DATA);
  check('E1 「现在谁在做什么」有行', d.rows.length > 0, d.rows.length);
  check('E2 每行 small 不含「 ·  · 」',
    d.rows.every(text => !text.includes(' ·  · ')),
    d.rows.filter(text => text.includes(' ·  · ')));
  check('E3 至少一行含方向名',
    d.rows.some(text => dirNames.some(name => text.includes(name))),
    d.rows);
  check('G5 community #drawer.lightDismiss === true', d.lightDismiss === true, d.lightDismiss);
}

async function suiteJoin(directionIds) {
  await navigate('join.html', READY_JOIN, 'join 未审池数字');
  const d = await evaluate(JOIN_DATA);
  check('F1 join 有 6 个 [data-open]', d.values.length === 6, d.values);
  check('F2 join 6 个 [data-open] 都是数字', d.values.length === 6 && d.values.every(v => isDigits(v.text)), d.values);
  const keys = d.values.map(v => v.key).sort();
  check('F3 join [data-open] 覆盖六个方向', keys.join(',') === directionIds.slice().sort().join(','), keys);
  check('G6 join #drawer.lightDismiss === true', d.lightDismiss === true, d.lightDismiss);

  const wiring = await evaluate(COPY_WIRING);
  check('F4 join 10 个复制按钮都指向存在的 prompt（主 prompt + 3 个任务 + 6 个方向）', wiring.count === 10 && wiring.broken.length === 0, wiring);
  const lean = await evaluate(`[...document.querySelectorAll('[data-lean]')].map(n => ({ key: n.dataset.lean, text: n.textContent.trim() }))`);
  check('F5 join 3 个 Lean 任务数量都是数字', lean.length === 3 && lean.every(v => isDigits(v.text)), lean);
  const bounty = await evaluate(`document.querySelectorAll('#bounty [data-claim]').length`);
  check('F6 join 赏金榜有领题按钮', bounty > 0, bounty);
}

/* ── 清理 ───────────────────────────────────────────────── */

function killTree(child) {
  if (!child || child.exitCode !== null || child.signalCode) return;
  if (IS_WIN) {
    try {
      spawnSync('taskkill', ['/pid', String(child.pid), '/T', '/F'], {
        stdio: 'ignore',
        windowsHide: true,
        timeout: 10000,
      });
    } catch (e) { /* ignore */ }
  } else {
    try { child.kill('SIGKILL'); } catch (e) { /* ignore */ }
  }
}

function cleanup() {
  if (cleaned) return;
  cleaned = true;
  try { if (cdp) cdp.close(); } catch (e) { /* ignore */ }
  killTree(browser);
  killTree(httpServer);
  if (userDataDir) {
    for (let i = 0; i < 6; i++) {
      try {
        rmSync(userDataDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 150 });
        break;
      } catch (e) {
        if (i === 5) console.error('警告：临时目录未能删除，可稍后手动删除：' + userDataDir + '（' + e.message + '）');
        else sleepSync(250);
      }
    }
  }
}

process.on('exit', cleanup);
process.on('SIGINT', () => { cleanup(); process.exit(130); });
process.on('SIGTERM', () => { cleanup(); process.exit(143); });

/* ── 主流程 ─────────────────────────────────────────────── */

async function main() {
  const directions = JSON.parse(readFileSync(join(ROOT, 'data', 'directions.json'), 'utf8'));
  const dirNames = directions.map(d => d.name);
  const dirIds = directions.map(d => d.id);
  let setupOk = true;
  let browserVersion = '';

  console.log('前端冒烟测试 · 仓库 ' + ROOT);
  console.log('Node ' + process.version + ' · ' + process.platform);

  try {
    httpPort = await freePort();
    let debugPort = await freePort();
    while (debugPort === httpPort) debugPort = await freePort();

    httpServer = startHttpServer(httpPort);
    await waitHttp(httpPort);

    const browserPath = findBrowser();
    console.log('浏览器 ' + browserPath + ' · 静态服务端口 ' + httpPort + ' · CDP 端口 ' + debugPort);

    userDataDir = mkdtempSync(join(tmpdir(), 'paper-audit-smoke-'));
    browser = launchBrowser(browserPath, debugPort, userDataDir);
    const version = await waitDebugger(debugPort);
    browserVersion = (version && version.Browser) || 'unknown';
    console.log('DevTools 就绪 · ' + browserVersion);

    const target = await waitPageTarget(debugPort);
    cdp = new Cdp(target.webSocketDebuggerUrl);
    await cdp.connect();
    await cdp.send('Page.enable');
    await cdp.send('Runtime.enable');
    await cdp.send('Network.enable');
    await cdp.send('Network.setBlockedURLs', {
      urls: [
        'https://fonts.googleapis.com/*',
        'https://fonts.gstatic.com/*',
        'https://github.com/*',
        'https://avatars.githubusercontent.com/*',
      ],
    });

    await runSuite('A', suiteIndex);
    await runSuite('B', suiteResults);
    await runSuite('C', suiteDeepLink);
    await runSuite('D', suiteFindings);
    await runSuite('E', () => suiteCommunity(dirNames));
    await runSuite('F', () => suiteJoin(dirIds));
  } catch (e) {
    setupOk = false;
    console.error('\n测试初始化失败：' + (e && e.message ? e.message : String(e)));
    if (pageErrors.length) console.error('页面错误：' + pageErrors.slice(-5).join(' | '));
    if (browserStderr.trim() && !String(e && e.message).includes('浏览器提前退出')) {
      console.error('浏览器 stderr（末段）：\n' + browserStderr.trim().slice(-3000));
    }
  } finally {
    cleanup();
  }

  const failed = assertions.filter(a => !a.pass);
  console.log('\n' + (assertions.length - failed.length) + '/' + assertions.length + ' 条断言通过');
  if (failed.length) {
    console.log('\n失败详情：');
    for (const item of failed) console.log('  - ' + item.name + '\n      实际值: ' + brief(item.actual, 1000));
  }
  if (!setupOk || failed.length) {
    process.exitCode = 1;
  } else {
    console.log('前端冒烟测试通过');
  }
  console.log('浏览器 ' + (browserVersion || '未启动') + ' · 已清理 Chrome / http.server / 临时用户目录');
}

await main();
