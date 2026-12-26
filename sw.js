// 本站的 service worker（由 web/scripts/sw.mjs 在构建时生成 dist/sw.js，别手改 dist 里的）。
// 只管网页本身：页面 HTML 和 /assets/ 下带哈希的文件。数据（data/ 等）一律不碰，照常走网络，
// 回访的旧数据由网页自己的 IndexedDB 缓存负责（web/src/lib/store.ts）。
//
// - 按版本安装：必需的 JS/CSS 已在页面内。安装时只存正开着的页面，核对内嵌入口
//   版本匹配才算装好。公式、报告、模型图标等可选模块只复用本机已下载的，没用到就不请求。
//   其余页面第一次打开时取到、核对是这一版后再存（页面里内嵌了首屏数据，几百 KB，不一次全下）。
// - 页面缓存优先（秒开）。同一版里不在后台重取页面：页面里内嵌的数据旧了，网页自己会改用
//   本机 IndexedDB 和联网取的数据（web/src/lib/pageData.ts）。新一版靠浏览器检查 sw.js 发现，
//   新版装好后下次打开生效。
// - /assets/ 缓存优先（文件名带哈希，内容不会变）；缓存里没有的（如字体）取到后补进缓存。
// - 只保留最近两版的缓存：刚切到新版时，还开着的旧页面按需加载的旧文件仍取得到。
// - 急刹车见 web/sw.json。
const VERSION = "2026-12-26T14:35:37.572Z"
const PAGES = {"":"index.html","dashboard":"dashboard.html","join":"join.html","findings":"findings.html","results":"results.html","community":"community.html","user":"user.html"}        // { 路径（相对站点根，首页为 ''）: 页面文件 }
const OPTIONAL = ["assets/markdown-BGMwF5rX.js","assets/markdown-Bfz1MHaz.js","assets/math-C17t5F50.js","assets/math-D8_iN0jj.css","assets/providerLogos-DEQ5Xo5K.js","icon.svg"]  // 相对站点根的文件列表（JS/CSS 等，不含页面）
const PREFIX = 'pad-app-'
const CACHE = PREFIX + VERSION
const BASE = new URL('./', self.location.href).pathname   // 例如 /paper-audit-desk/
const url = (rel) => BASE + rel
// 旧版镜像或不支持 importmap 的浏览器会用 /assets/，统一按同一份文件缓存。
const assetPath = path => BASE === '/' && path.startsWith('/paper-audit-desk/assets/')
  ? path.slice('/paper-audit-desk'.length) : path

// 页面自带主脚本和样式。只有入口版本匹配，离线缓存中的按需模块才和页面相配。
const ENTRY = "index-Y78YM1hy.js assets/index-DOuRSlMu.css"
function pageIsThisVersion(html) {
  return html.match(/<meta name="desk-entry" content="([^"]+)">/)?.[1] === ENTRY
}

// 优先复用浏览器刚下载的同一地址（包括查询参数），不重复传输整页。
async function cachePage(cache, file, visited) {
  for (const [address, mode] of [[visited, 'force-cache'], [url(file), 'no-cache']]) {
    const res = await fetch(address, { cache: mode })
    if (!res.ok || !pageIsThisVersion(await res.clone().text())) continue
    await cache.put(url(file), res)
    return true
  }
  return false
}

self.addEventListener('install', (event) => {
  event.waitUntil((async () => {
    const cache = await caches.open(CACHE)
    // 正开着的页面一起存好，下次打开就不用等服务器；对不上这一版（服务器已经又发了新版）就安装失败。
    const open = await self.clients.matchAll({ type: 'window', includeUncontrolled: true })
    const files = new Map()
    for (const client of open) {
      const visited = new URL(client.url)
      const file = pageFile(visited.pathname)
      if (file && visited.origin === self.location.origin) files.set(file, visited.href)
    }
    for (const [file, visited] of files) {
      if (!(await cachePage(cache, file, visited))) throw new Error('页面和这一版的文件对不上：' + file)
    }
    // 接管前已经用过的模块也能离线再读。只查浏览器缓存，未命中或不支持时交给 fetch 按需存。
    await Promise.allSettled(OPTIONAL.map(async file => {
      const source = file.startsWith('assets/') ? '/paper-audit-desk/' + file : url(file)
      const response = await fetch(source, { mode: 'same-origin', cache: 'only-if-cached' })
      if (response.ok && response.type === 'basic') await cache.put(url(file), response)
    }))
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
          if (pageIsThisVersion(await copy.clone().text())) await cache.put(url(file), copy)
        })().catch(() => {}))
      }
      return res
    })())
    return
  }
  const asset = assetPath(u.pathname)
  if (asset.startsWith(BASE + 'assets/')) {
    event.respondWith((async () => {
      const hit = await caches.match(asset)
      if (hit) return hit
      const res = await fetch(req)
      if (res.ok && res.type === 'basic') {
        const cache = await caches.open(CACHE)
        event.waitUntil(cache.put(asset, res.clone()).catch(() => {}))
      }
      return res
    })())
  }
})
