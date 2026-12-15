// 本站的 service worker（由 web/scripts/sw.mjs 在构建时生成 dist/sw.js，别手改 dist 里的）。
// 只管网页本身：页面 HTML 和 /assets/ 下带哈希的文件。数据（data/ 等）一律不碰，照常走网络，
// 回访的旧数据由网页自己的 IndexedDB 缓存负责（web/src/lib/store.ts）。
//
// - 按版本整体安装：install 时取齐这一版的全部 JS/CSS，再取正开着的页面，核对页面引用的
//   /assets/ 文件都在缓存里才算装好；缺一个就安装失败，浏览器继续用上一版或直接联网。
//   其余页面第一次打开时取到、核对是这一版后再存（页面里内嵌了首屏数据，几百 KB，不一次全下）。
// - 页面缓存优先（秒开）。同一版里不在后台重取页面：页面里内嵌的数据旧了，网页自己会改用
//   本机 IndexedDB 和联网取的数据（web/src/lib/data.ts）。新一版靠浏览器检查 sw.js 发现，
//   新版装好后下次打开生效。
// - /assets/ 缓存优先（文件名带哈希，内容不会变）；缓存里没有的（如字体）取到后补进缓存。
// - 只保留最近两版的缓存：刚切到新版时，还开着的旧页面按需加载的旧文件仍取得到。
// - 急刹车见 web/sw.json。
const VERSION = "2026-12-15T14:40:11.876Z"
const PAGES = {"":"index.html","dashboard":"dashboard.html","join":"join.html","findings":"findings.html","results":"results.html","community":"community.html","user":"user.html"}        // { 路径（相对站点根，首页为 ''）: 页面文件 }
const PRECACHE = ["assets/index-B5PmfKGu.js","assets/index-BXVPovrj.css","assets/katex-B6CoDsN8.js","assets/katex-D8_iN0jj.css","assets/markdown-BGMwF5rX.js","assets/react-runtime-YQh7oD7z.js","assets/rolldown-runtime-Dl_DZoUm.js","icon.svg"]  // 相对站点根的文件列表（JS/CSS 等，不含页面）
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

// 取一个页面，确认它引用的 /assets/ 都是这一版（都在缓存里）再存；不是就不存。
async function cachePage(cache, file) {
  const res = await fetch(url(file), { cache: 'no-cache' })
  if (!res.ok) return false
  if (!(await pageIsThisVersion(cache, await res.clone().text()))) return false
  await cache.put(url(file), res)
  return true
}

self.addEventListener('install', (event) => {
  event.waitUntil((async () => {
    const cache = await caches.open(CACHE)
    await cache.addAll(PRECACHE.map((f) => url(f)))
    // 正开着的页面一起存好，下次打开就不用等服务器；对不上这一版（服务器已经又发了新版）就安装失败。
    const open = await self.clients.matchAll({ type: 'window', includeUncontrolled: true })
    const files = [...new Set(open.map((c) => pageFile(new URL(c.url).pathname)).filter(Boolean))]
    for (const file of files) {
      if (!(await cachePage(cache, file))) throw new Error('页面和这一版的文件对不上：' + file)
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
      if (hit) return hit
      // 这一版还没存这个页面：联网取，对得上这一版就存下，下次打开用。
      const res = await fetch(req)
      if (res.ok && res.type === 'basic') {
        const copy = res.clone()
        event.waitUntil((async () => {
          if (await pageIsThisVersion(cache, await copy.clone().text())) await cache.put(url(file), copy)
        })().catch(() => {}))
      }
      return res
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
