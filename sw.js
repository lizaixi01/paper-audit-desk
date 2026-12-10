// 审计台的 service worker：只为了快，不改任何功能。
// - 页面、脚本、样式（本站根目录和 vendor/）：先用浏览器里存的副本，同时在后台取最新的，下次打开就是新的。
//   带 ?v=NN 的脚本和样式按完整地址存，HTML 换版本后会引用新地址，不会新旧混用。
// - KaTeX、Google 字体：地址里带版本、内容不变，存一次一直用。
// - data/、reports/、lean/ 等动态内容不经过这里，由页面自己处理（site-core.js 先显示副本再换最新）。
const SHELL = 'desk-shell-v1';
const STATIC = 'desk-static-v1';
const KEEP = [SHELL, STATIC, 'desk-data-v1'];
const BASE = new URL('./', self.location).pathname;
const SHELL_PATH = /^(?:[\w-]+\.(?:html|js|css|svg)|vendor\/[\w.-]+)?$/;
const STATIC_HOSTS = ['cdnjs.cloudflare.com', 'fonts.googleapis.com', 'fonts.gstatic.com'];

self.addEventListener('install', () => self.skipWaiting());

self.addEventListener('activate', e => {
  e.waitUntil(caches.keys()
    .then(keys => Promise.all(keys.filter(k => k.startsWith('desk-') && !KEEP.includes(k)).map(k => caches.delete(k))))
    .then(() => self.clients.claim()));
});

const usable = r => r && r.ok && !r.redirected && r.type !== 'opaque';

async function staleWhileRevalidate(e, key) {
  const cache = await caches.open(SHELL);
  const hit = await cache.match(key);
  const net = fetch(e.request).then(r => {
    if (usable(r)) return cache.put(key, r.clone()).then(() => r, () => r);
    return r;
  });
  if (hit) {
    e.waitUntil(net.catch(() => {}));
    return hit;
  }
  return net;
}

async function cacheFirst(req) {
  const cache = await caches.open(STATIC);
  const hit = await cache.match(req);
  if (hit) return hit;
  const r = await fetch(req);
  if (usable(r)) cache.put(req, r.clone()).catch(() => {});
  return r;
}

self.addEventListener('fetch', e => {
  const req = e.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin === self.location.origin) {
    if (!url.pathname.startsWith(BASE)) return;
    const rel = url.pathname.slice(BASE.length);
    if (!SHELL_PATH.test(rel) || rel === 'sw.js') return;
    // 页面地址的查询串（如 results.html?paper=…）不影响页面本身，按去掉查询串的地址存；脚本样式按完整地址存
    const key = req.mode === 'navigate' ? url.origin + url.pathname : req.url;
    e.respondWith(staleWhileRevalidate(e, key));
    return;
  }
  if (STATIC_HOSTS.includes(url.hostname)) e.respondWith(cacheFirst(req));
});
