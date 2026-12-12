// 截图小工具：启动 vite preview（web/dist）→ 无头 Chrome 打开页面 → 存 PNG。
// 用法：
//   node tools/shot.mjs --path community --out .impeccable/shots/r3/community-1440.png
//   参数：--path 干净路由（默认 ''＝站点根；可带 ?query，开头 '/' 可省略）
//         --url 完整地址（优先）| --out 输出路径（必填）
//         --width 1440 --height 1000 | --full 整页 | --theme dark|light | --wait 800
//         --eval "js 表达式" 额外求值并打印结果 | --block "url1,url2" 额外阻断的 URL
//   兼容：旧的 --hash '#/community' 仍可用（'#/x' → 'x'，'#/' → ''）。
// 前置：先 pnpm --dir web build（脚本不构建，保证看到的是 dist 里的产物）。
import { spawn, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const WEB_DIR = join(ROOT, 'web');
const VITE_BIN = join(WEB_DIR, 'node_modules', 'vite', 'bin', 'vite.js');
const HOST = '127.0.0.1';
const BASE = '/paper-audit-desk/';
const IS_WIN = process.platform === 'win32';

function arg(name, fallback = '') {
  const i = process.argv.indexOf('--' + name);
  if (i < 0) return fallback;
  const next = process.argv[i + 1];
  return next && !next.startsWith('--') ? next : true;
}
const rawPath = arg('path', '');
const rawHash = arg('hash', '');
const urlArg = arg('url', '');

/** 路由写法统一成干净路径：'#/community'、'/community'、'community' 都得到 'community'。 */
function cleanPath(value) {
  if (value === true || value == null) return '';
  return String(value).trim().replace(/^#/, '').replace(/^\/+/, '');
}
// --path 是新写法（默认 ''＝站点根）；--hash 兼容旧脚本（'#/x' → 'x'，'#/' → ''）；--url 仍最优先。
const routePath = cleanPath(rawPath) || cleanPath(rawHash);
const out = String(arg('out', '.impeccable/shots/shot.png'));
const width = Number(arg('width', 1440));
const height = Number(arg('height', 1000));
const full = !!arg('full', false);
const theme = String(arg('theme', 'dark'));
const waitMs = Number(arg('wait', 1200));
const evalFile = arg('eval-file', '');
const evalJs = evalFile ? readFileSync(String(evalFile), 'utf8') : arg('eval', '');
const block = String(arg('block', ''));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

function freePort() {
  return new Promise((res, rej) => {
    const s = createServer();
    s.unref();
    s.once('error', rej);
    s.listen(0, HOST, () => {
      const p = s.address().port;
      s.close(() => res(p));
    });
  });
}

function findBrowser() {
  const override = process.env.CHROME_PATH;
  if (override && existsSync(override)) return override;
  const c = [];
  if (IS_WIN) {
    for (const base of [process.env.PROGRAMFILES, process.env['PROGRAMFILES(X86)'], process.env.LOCALAPPDATA]) {
      if (!base) continue;
      c.push(join(base, 'Google', 'Chrome', 'Application', 'chrome.exe'));
      c.push(join(base, 'Microsoft', 'Edge', 'Application', 'msedge.exe'));
    }
  } else if (process.platform === 'darwin') {
    c.push('/Applications/Google Chrome.app/Contents/MacOS/Google Chrome');
  } else {
    c.push('/usr/bin/google-chrome', '/usr/bin/chromium', '/snap/bin/chromium');
  }
  const hit = c.find((p) => p && existsSync(p));
  if (!hit) throw new Error('找不到 Chrome/Edge，用 CHROME_PATH 指定');
  return hit;
}

function killTree(child) {
  if (!child || child.exitCode !== null) return;
  if (IS_WIN) {
    try { spawnSync('taskkill', ['/pid', String(child.pid), '/T', '/F'], { stdio: 'ignore', windowsHide: true, timeout: 10000 }); } catch {}
  } else {
    try { child.kill('SIGKILL'); } catch {}
  }
}

class Cdp {
  constructor(wsUrl) { this.wsUrl = wsUrl; this.seq = 0; this.pending = new Map(); }
  async connect() {
    const ws = new WebSocket(this.wsUrl);
    this.ws = ws;
    await new Promise((res, rej) => {
      const t = setTimeout(() => rej(new Error('CDP 连接超时')), 10000);
      ws.addEventListener('open', () => { clearTimeout(t); res(); }, { once: true });
      ws.addEventListener('error', () => { clearTimeout(t); rej(new Error('CDP 连接失败')); }, { once: true });
    });
    ws.addEventListener('message', (ev) => {
      const m = JSON.parse(typeof ev.data === 'string' ? ev.data : Buffer.from(ev.data).toString('utf8'));
      const p = m.id && this.pending.get(m.id);
      if (!p) return;
      this.pending.delete(m.id);
      clearTimeout(p.timer);
      m.error ? p.reject(new Error(m.error.message)) : p.resolve(m.result);
    });
  }
  send(method, params = {}) {
    const id = ++this.seq;
    return new Promise((res, rej) => {
      const timer = setTimeout(() => { this.pending.delete(id); rej(new Error('CDP ' + method + ' 超时')); }, 30000);
      this.pending.set(id, { resolve: res, reject: rej, timer });
      this.ws.send(JSON.stringify({ id, method, params }));
    });
  }
  close() { try { this.ws && this.ws.close(); } catch {} }
}

let preview = null;
let browser = null;
let userDataDir = '';

try {
  const port = await freePort();
  const appUrl = 'http://' + HOST + ':' + port + BASE;
  preview = spawn(process.execPath, [VITE_BIN, 'preview', '--host', HOST, '--port', String(port), '--strictPort', '--bypass-lock'], {
    cwd: WEB_DIR,
    stdio: ['ignore', 'ignore', 'pipe'],
    windowsHide: true,
    env: { ...process.env, NO_COLOR: '1' },
  });
  let previewErr = '';
  preview.stderr.setEncoding('utf8');
  preview.stderr.on('data', (d) => { previewErr += d; });
  const started = Date.now();
  let up = false;
  while (Date.now() - started < 40000) {
    if (preview.exitCode !== null) throw new Error('vite preview 退出：' + previewErr.slice(-1500));
    try {
      const r = await fetch(appUrl, { signal: AbortSignal.timeout(1500) });
      if (r.ok) { up = true; break; }
    } catch {}
    await sleep(150);
  }
  if (!up) throw new Error('vite preview 未就绪：' + previewErr.slice(-1500));

  const dbgPort = await freePort();
  userDataDir = mkdtempSync(join(tmpdir(), 'desk-shot-'));
  browser = spawn(findBrowser(), [
    '--headless=new', '--remote-debugging-port=' + dbgPort, '--user-data-dir=' + userDataDir,
    '--no-first-run', '--no-default-browser-check', '--disable-gpu', '--disable-extensions',
    '--hide-scrollbars', '--force-color-profile=srgb',
    '--window-size=' + width + ',' + height, '--remote-allow-origins=*', 'about:blank',
  ], { stdio: ['ignore', 'ignore', 'pipe'], windowsHide: true });
  let bErr = '';
  browser.stderr.setEncoding('utf8');
  browser.stderr.on('data', (d) => { bErr += d; });
  const t0 = Date.now();
  let wsUrl = '';
  while (Date.now() - t0 < 25000) {
    if (browser.exitCode !== null) throw new Error('浏览器退出：' + bErr.slice(-1500));
    try {
      const list = await (await fetch('http://' + HOST + ':' + dbgPort + '/json/list', { signal: AbortSignal.timeout(1200) })).json();
      const page = list.find((t) => t.type === 'page' && t.webSocketDebuggerUrl);
      if (page) { wsUrl = page.webSocketDebuggerUrl; break; }
    } catch {}
    await sleep(120);
  }
  if (!wsUrl) throw new Error('CDP 未就绪：' + bErr.slice(-1000));

  const cdp = new Cdp(wsUrl);
  await cdp.connect();
  await cdp.send('Page.enable');
  await cdp.send('Runtime.enable');
  await cdp.send('Emulation.setDeviceMetricsOverride', { width, height, deviceScaleFactor: 1, mobile: width < 600 });
  const blocked = ['https://fonts.googleapis.com/*', 'https://fonts.gstatic.com/*'];
  if (block) blocked.push(...block.split(',').map((s) => s.trim()).filter(Boolean));
  await cdp.send('Network.enable');
  await cdp.send('Network.setBlockedURLs', { urls: blocked });

  const url = urlArg ? String(urlArg) : appUrl + routePath;
  // 主题在 localStorage 里，先落到应用源再写入，然后导航
  await cdp.send('Page.navigate', { url: appUrl });
  await sleep(300);
  // 主题存在 localStorage：先打开目标页，再写值、reload，index.html 里的内联脚本才会按新值上色。
  // 干净路径之间是整页加载（不再有 same-document 的 hash 跳转），流程不变：截图拿到的总是 reload 后那一帧。
  await cdp.send('Page.navigate', { url });
  await sleep(400);
  await cdp.send('Runtime.evaluate', { expression: 'localStorage.setItem("theme", ' + JSON.stringify(theme) + '); 1' });
  await cdp.send('Page.reload');
  await sleep(waitMs);

  if (evalJs) {
    const v = await cdp.send('Runtime.evaluate', { expression: String(evalJs), returnByValue: true, awaitPromise: true, userGesture: true });
    if (v.exceptionDetails) console.log('EVAL ERROR: ' + (v.exceptionDetails.exception?.description || v.exceptionDetails.text));
    else console.log('EVAL: ' + JSON.stringify(v.result?.value));
  }

  const metrics = await cdp.send('Page.getLayoutMetrics');
  const content = metrics.cssContentSize || metrics.contentSize;
  const shot = await cdp.send('Page.captureScreenshot', {
    format: 'png',
    captureBeyondViewport: full,
    ...(full ? { clip: { x: 0, y: 0, width: content.width, height: content.height, scale: 1 } } : {}),
  });
  const outPath = resolve(ROOT, out);
  mkdirSync(dirname(outPath), { recursive: true });
  writeFileSync(outPath, Buffer.from(shot.data, 'base64'));
  console.log('SHOT ' + outPath + '  (' + Math.round(content.width) + 'x' + Math.round(full ? content.height : height) + ')');
  cdp.close();
} finally {
  killTree(browser);
  killTree(preview);
  if (userDataDir) { try { rmSync(userDataDir, { recursive: true, force: true }); } catch {} }
}
