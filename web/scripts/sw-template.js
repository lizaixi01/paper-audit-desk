// 本站的 service worker（由 web/scripts/sw.mjs 在构建时生成 dist/sw.js，别手改 dist 里的）。
// 只管网页本身：页面 HTML 和 /assets/ 下带哈希的文件。数据（data/ 等）一律不碰，照常走网络，
// 回访的旧数据由网页自己的 IndexedDB 缓存负责（web/src/lib/store.ts）。
//
// - 按版本整体安装：install 时把这一版的页面和 JS/CSS 全部取到、并核对每个页面引用的
//   /assets/ 文件都在缓存里才算装好；缺一个就安装失败，浏览器继续用上一版或直接联网。
// - 页面先用缓存（秒开），同时在后台取最新的页面；同一版的新页面写回缓存，下次打开用。
//   发现服务器上已是新一版，交给浏览器更新 sw.js：新版装好后下次打开生效。
// - /assets/ 缓存优先（文件名带哈希，内容不会变）；缓存里没有的（如字体）取到后补进缓存。
// - 只保留最近两版的缓存：刚切到新版时，还开着的旧页面按需加载的旧文件仍取得到。
// - 急刹车见 web/sw.json。
const VERSION = __VERSION__
const PAGES = __PAGES__        // { 路径（相对站点根，首页为 ''）: 页面文件 }
const PRECACHE = __PRECACHE__  // 相对站点根的文件列表
const PREFIX = 'pad-app-'
const CACHE = PREFIX + VERSION
const BASE = new URL('./', self.location.href).pathname   // 例如 /paper-audit-desk/
const url = (rel) => BASE + rel

// 页面引用的本站 /assets/ 文件。
function assetRefs(html) {
  const out = new Set()
  const re = /(?:src|href)="([^"]*\/assets\/[^"?#]+)"/g
  let m
  while ((m = re.exec(html))) {
    const p = new URL(m[1], self.location.href).pathname
    if (p.startsWith(BASE)) out.add(p)
  }
  return out
}

async function pageIsThisVersion(cache, html) {
  for (const p of assetRefs(html)) if (!(await cache.match(p))) return false
  return true
}

self.addEventListener('install', (event) => {
  event.waitUntil((async () => {
    const cache = await caches.open(CACHE)
    // 页面要和这一版的 JS/CSS 对得上：先取 assets，再取页面并逐个核对引用。
    const assets = PRECACHE.filter((f) => !f.endsWith('.html'))
    await cache.addAll(assets.map((f) => url(f)))
    for (const file of PRECACHE.filter((f) => f.endsWith('.html'))) {
      const res = await fetch(url(file), { cache: 'no-cache' })
      if (!res.ok) throw new Error('页面取不到：' + file)
      const html = await res.clone().text()
      if (!(await pageIsThisVersion(cache, html))) throw new Error('页面和这一版的文件对不上：' + file)
      await cache.put(url(file), res)
    }
    await self.skipWaiting()
  })().catch(async (error) => {
    await caches.delete(CACHE)
    throw error
  }))
})

self.addEventListener('activate', (event) => {
  event.waitUntil((async () => {
    const keys = await caches.keys()
    // 旧站留下的 desk-* 缓存全删；本站的只留这一版和上一版（版本号是构建时间，可按字符串排序）。
    const ours = keys.filter((k) => k.startsWith(PREFIX) && k !== CACHE).sort()
    const keep = new Set([CACHE, ...ours.slice(-1)])
    await Promise.all(keys.filter((k) => (k.startsWith('desk-') || k.startsWith(PREFIX)) && !keep.has(k)).map((k) => caches.delete(k)))
    await self.clients.claim()
  })())
})

function pageFile(pathname) {
  if (!pathname.startsWith(BASE)) return null
  const rel = pathname.slice(BASE.length).replace(/\/+$/, '').replace(/\.html$/, '')
  return Object.prototype.hasOwnProperty.call(PAGES, rel) ? PAGES[rel] : null
}

async function refreshPage(file) {
  try {
    const res = await fetch(url(file), { cache: 'no-cache' })
    if (!res.ok) return
    const cache = await caches.open(CACHE)
    if (await pageIsThisVersion(cache, await res.clone().text())) await cache.put(url(file), res)
    else await self.registration.update()   // 服务器上已经是新一版：让浏览器去装新的 sw.js
  } catch {
    // 离线或网络断了：下次再说
  }
}

self.addEventListener('fetch', (event) => {
  const req = event.request
  if (req.method !== 'GET') return
  const u = new URL(req.url)
  if (u.origin !== self.location.origin) return
  if (req.mode === 'navigate') {
    const file = pageFile(u.pathname)
    if (!file) return
    event.respondWith((async () => {
      const cache = await caches.open(CACHE)
      const hit = await cache.match(url(file))
      if (!hit) return fetch(req)
      event.waitUntil(refreshPage(file))
      return hit
    })())
    return
  }
  if (u.pathname.startsWith(BASE + 'assets/')) {
    event.respondWith((async () => {
      const hit = await caches.match(u.pathname)
      if (hit) return hit
      const res = await fetch(req)
      if (res.ok && res.type === 'basic') {
        const cache = await caches.open(CACHE)
        await cache.put(u.pathname, res.clone())
      }
      return res
    })())
  }
})
