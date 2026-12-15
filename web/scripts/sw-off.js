// 自毁式 service worker：替换旧站的 desk-shell / desk-static 缓存。
// 旧 SW 会把 index.html 与根目录脚本按 stale-while-revalidate 缓存；新站是 Vite 构建产物，
// 如果旧壳继续命中会指向已不存在的 page-*.js。这里清理 desk-* 缓存、注销自己并刷新已打开的页面。
self.addEventListener('install', () => self.skipWaiting())

self.addEventListener('activate', (event) => {
  event.waitUntil((async () => {
    try {
      const keys = await caches.keys()
      await Promise.all(keys.filter((k) => k.startsWith('desk-') || k.startsWith('pad-app-')).map((k) => caches.delete(k)))
      await self.registration.unregister()
      const clients = await self.clients.matchAll({ type: 'window' })
      for (const client of clients) client.navigate(client.url)
    } catch {
      // 注销失败不阻塞页面；下一次导航会再试
    }
  })())
})
