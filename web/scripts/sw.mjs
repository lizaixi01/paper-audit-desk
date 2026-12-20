// 构建最后一步：生成 dist/sw.js。web/sw.json 的 enabled 为 true 时是本站的 service worker
// （scripts/sw-template.js，带这一版的版本号和预缓存清单）；为 false 时是急刹车用的自毁版
// （scripts/sw-off.js：清缓存、注销、刷新页面）。旧站访客的旧 service worker 也会拉这个文件。
import { readFileSync, readdirSync, writeFileSync, existsSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const WEB = dirname(dirname(fileURLToPath(import.meta.url)))
const DIST = join(WEB, 'dist')
const config = JSON.parse(readFileSync(join(WEB, 'sw.json'), 'utf8'))
const seo = JSON.parse(readFileSync(join(WEB, 'seo-routes.json'), 'utf8'))

if (!config.enabled) {
  writeFileSync(join(DIST, 'sw.js'), readFileSync(join(WEB, 'scripts', 'sw-off.js'), 'utf8'))
  console.log('sw: 急刹车（web/sw.json enabled=false），发布自毁版 sw.js')
  process.exit(0)
}

// 页面：正式路由各一份 HTML（首页 index.html）。跳转页、404 不预缓存，照常联网。
const pages = {}
for (const route of seo.routes) {
  const file = route.path ? route.path + '.html' : 'index.html'
  if (!existsSync(join(DIST, file))) {
    console.error('sw: 找不到 ' + file + '（先跑 prerender）')
    process.exit(1)
  }
  pages[route.path] = file
}
// 预缓存：assets/ 下全部 .js/.css 和图标（页面里内嵌首屏数据，几百 KB 一个，不预缓存，
// 由 service worker 在安装时存正开着的那页、其余第一次打开时存）。字体、图片等按需取到后再进缓存。
const assets = readdirSync(join(DIST, 'assets')).filter((f) => /\.(js|css)$/.test(f)).map((f) => 'assets/' + f)
const precache = [...assets, 'icon.svg'].filter((f) => existsSync(join(DIST, f)))
const entry = readFileSync(join(DIST, 'index.html'), 'utf8').match(/<meta name="desk-entry" content="([^"]+)">/)?.[1]
if (!entry) throw Error('sw: 缺少入口版本')
const version = new Date().toISOString()

const body = readFileSync(join(WEB, 'scripts', 'sw-template.js'), 'utf8')
  .replace('__ENTRY__', JSON.stringify(entry))
  .replace('__VERSION__', JSON.stringify(version))
  .replace('__PAGES__', JSON.stringify(pages))
  .replace('__PRECACHE__', JSON.stringify(precache))
writeFileSync(join(DIST, 'sw.js'), body)
console.log('sw: ' + version + ' · 预缓存 ' + precache.length + ' 个文件，' + Object.keys(pages).length + ' 个页面按需缓存')
