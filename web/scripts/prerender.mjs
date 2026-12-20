// 构建后把单页应用渲染成每个路由一份静态 HTML：
// 每页有自己的 title / description / canonical / OG / JSON-LD 和一段可读摘要，
// 没有 JS 的爬虫也能拿到内容；应用启动后照常接管 #root。
// 同时生成 sitemap.xml、robots.txt 和 GitHub Pages 的 404.html。
import { readFileSync, readdirSync, writeFileSync, existsSync, unlinkSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { createElement } from 'react'
import { renderToStaticMarkup } from 'react-dom/server'
import { StaticRouter } from 'react-router-dom'
import { createServer } from 'vite'
import Beasties from 'beasties'

const WEB = dirname(dirname(fileURLToPath(import.meta.url)))
const DIST = join(WEB, 'dist')
const INDEX = join(DIST, 'index.html')

if (!existsSync(INDEX)) {
  console.error('dist/index.html 不存在：先运行 vite build 再 prerender。')
  process.exit(1)
}

const seo = JSON.parse(readFileSync(join(WEB, 'seo-routes.json'), 'utf8'))
const SITE = String(seo.site).replace(/\/+$/, '')
const BASE_PATH = new URL(SITE).pathname.replace(/\/+$/, '') + '/'
const ROUTES = seo.routes
const REDIRECTS = seo.redirects || []
// 高延迟网络上，等 HTML 才发现 JS/CSS 会多付一次往返。只把构建器生成的
// 入口和主样式随 HTML 送达，公式、报告等异步模块继续走带哈希的独立地址。
function firstResponse(html) {
  const entry = html.match(/<script type="module" crossorigin src="([^"]+)"><\/script>/)
  const style = html.match(/<link rel="stylesheet" crossorigin href="([^"]+)">/)
  if (!entry?.[1].startsWith(BASE_PATH) || !style?.[1].startsWith(BASE_PATH)) throw Error('未找到 Vite 入口和主样式')
  const jsName = entry[1].slice(BASE_PATH.length)
  const cssName = style[1].slice(BASE_PATH.length)
  const js = readFileSync(join(DIST, jsName), 'utf8')
  const css = readFileSync(join(DIST, cssName), 'utf8')
  if (jsName.includes('/') || /<\/script|<!--/i.test(js) || /<\/style/i.test(css)) throw Error('构建产物不适合内嵌')
  for (const file of readdirSync(join(DIST, 'assets'))) {
    if (file.endsWith('.js') && readFileSync(join(DIST, 'assets', file), 'utf8').includes(jsName)) {
      throw Error(`按需模块 ${file} 仍依赖即将内嵌的 ${jsName}`)
    }
  }
  unlinkSync(join(DIST, jsName))
  unlinkSync(join(DIST, cssName))
  // 镜像挂在根路径，内嵌模块里的 ./assets/ 会解析到 /assets/。与 Vite 的带前缀
  // modulepreload 统一地址，否则公式等模块会在首次进入镜像时下载两遍。
  const imports = JSON.stringify({ imports: { '/assets/': BASE_PATH + 'assets/' } })
  return html.replace(entry[0], () => `<meta name="desk-entry" content="${jsName} ${cssName}">\n  <script type="importmap">${imports}</script>`)
    .replace(style[0], '<!-- COVER_STYLE -->')
    .replace('</body>', () => `<style>${css}</style>\n<script type="module">${js}</script>\n</body>`)
}
const BASE_HTML = firstResponse(readFileSync(INDEX, 'utf8'))

// 先把可用的链接和标题发出去。完整样式仍在同一个响应里，避免为它多等一次网络。
// 仅从临时文档提取样式，正文、脚本、结构化数据和发布时的校验码都不经 HTML 重写。
const stylesheet = BASE_HTML.match(/<style>[\s\S]*?<\/style>/)[0]
async function coverStyle(content) {
  const extractor = new Beasties({
    external: false, logLevel: 'error', allowRules: [/data-theme/, /^\.dark\b/],
  })
  const doc = await extractor.process(`<html><head>${stylesheet}</head><body><div id="root">${content}</div></body></html>`)
  const style = doc.match(/<style>[\s\S]*?<\/style>/)?.[0]
  if (!style?.includes('.seo-static') || (content.includes('audit-cover') && !style.includes('.audit-cover'))) {
    throw Error('未提取到首屏样式')
  }
  return style
}

// 首访不用等整个应用下载完才出现封面。复用 React 组件，静态页只放能直接打开的链接，
// 数据仍由发布脚本统一写入，构建时不读取工作目录里的统计值。
async function renderCover() {
  const vite = await createServer({
    root: WEB, configFile: false, server: { middlewareMode: true, hmr: false, watch: null },
    optimizeDeps: { noDiscovery: true }, appType: 'custom',
  })
  try {
    const { AuditCover } = await vite.ssrLoadModule('/src/components/AuditIntroduction.tsx')
    const { default: BrandMark } = await vite.ssrLoadModule('/src/components/BrandMark.tsx')
    const seal = renderToStaticMarkup(createElement(BrandMark, { className: 'desk-mark' }))
    const cover = renderToStaticMarkup(createElement(StaticRouter, { location: '/' }, createElement(AuditCover, { preview: true })))
    // 相对链接同时适配根目录镜像和 /paper-audit-desk/ 下的正式站。
    return `<header class="desk-band"><div class="wrap global-bar">
      <a class="desk-wordmark" href="./">${seal}<span class="pad-wordmark-name">论文审计台</span></a>
      <a class="ml-auto" href="./dashboard">数据看板</a>
    </div></header>
    <main class="overview home-page">${cover.replaceAll('href="/', 'href="./')}</main>`
  } finally {
    await vite.close()
  }
}
const homeCover = await renderCover()

// 配置自检：正式路由唯一且必须有首页，跳转目标必须是正式路由。
// 以前 7 条路由时靠人记；现在 /lean、/recommend 并进正式页，这里先拦住拼错的 path。
const ROUTE_PATHS = new Set(ROUTES.map((route) => route.path))
const HOME_ROUTE = ROUTES.find((route) => route.path === '')
const problems = []
if (!HOME_ROUTE) problems.push('缺少首页（path 为空字符串）')
if (ROUTE_PATHS.size !== ROUTES.length) problems.push('路由 path 有重复')
for (const route of ROUTES) {
  const label = route.path || '(首页)'
  for (const key of ['name', 'title', 'description', 'h1', 'lede']) {
    if (!route[key] || !String(route[key]).trim()) problems.push(label + ' 缺 ' + key)
  }
  if (!Array.isArray(route.bullets) || route.bullets.length === 0) problems.push(label + ' 缺 bullets')
}
const REDIRECT_PATHS = new Set()
for (const redirect of REDIRECTS) {
  if (ROUTE_PATHS.has(redirect.path)) problems.push('跳转页和正式路由重名：' + redirect.path)
  if (!ROUTE_PATHS.has(redirect.to)) problems.push('跳转目标不是正式路由：' + redirect.path + ' → ' + redirect.to)
  if (REDIRECT_PATHS.has(redirect.path)) problems.push('跳转 path 有重复：' + redirect.path)
  REDIRECT_PATHS.add(redirect.path)
}
if (problems.length) {
  console.error('seo-routes.json 配置有问题：')
  for (const problem of problems) console.error(' - ' + problem)
  process.exit(1)
}

const esc = (value) =>
  String(value).replace(/[&<>"']/g, (ch) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[ch]))

const canonicalOf = (route) => SITE + (route.path ? '/' + route.path : '/')

const siteName = 'Paper Audit Desk 论文审计台'
const repoUrl = 'https://github.com/lizaixi01/paper-audit-desk'

// 404 是错误页：不给 canonical、hreflang、og:url，否则等于把随便一个错地址
// 声明成「首页的副本」，和 noindex 互相打架。
function headFor(route, is404 = false) {
  const canonical = canonicalOf(route)
  const tags = []
  if (!is404) tags.push(`  <link rel="canonical" href="${esc(canonical)}" />`)
  tags.push(`  <meta name="robots" content="${is404 ? 'noindex,follow' : 'index,follow,max-image-preview:large'}" />`)
  if (route.keywords) tags.push(`  <meta name="keywords" content="${esc(route.keywords)}" />`)
  tags.push(`  <meta property="og:type" content="website" />`)
  tags.push(`  <meta property="og:site_name" content="${esc(siteName)}" />`)
  tags.push(`  <meta property="og:locale" content="zh_CN" />`)
  tags.push(`  <meta property="og:title" content="${esc(route.title)}" />`)
  tags.push(`  <meta property="og:description" content="${esc(route.description)}" />`)
  if (!is404) tags.push(`  <meta property="og:url" content="${esc(canonical)}" />`)
  tags.push(`  <meta name="twitter:card" content="summary" />`)
  tags.push(`  <meta name="twitter:title" content="${esc(route.title)}" />`)
  tags.push(`  <meta name="twitter:description" content="${esc(route.description)}" />`)
  if (!is404) {
    tags.push(`  <link rel="alternate" hreflang="zh-CN" href="${esc(canonical)}" />`)
    tags.push(`  <link rel="alternate" hreflang="x-default" href="${esc(canonical)}" />`)
  }

  if (!is404) {
    const graph = {
      '@context': 'https://schema.org',
      '@graph': [
        {
          '@type': 'WebSite',
          '@id': SITE + '/#website',
          url: SITE + '/',
          name: siteName,
          alternateName: '论文审计台',
          description: '用 Lean 内核判定论文结论的自动化论文审计基础设施。',
          inLanguage: 'zh-CN',
          publisher: { '@id': SITE + '/#organization' },
        },
        {
          '@type': 'Organization',
          '@id': SITE + '/#organization',
          name: 'Paper Audit Desk',
          url: SITE + '/',
          sameAs: [repoUrl],
        },
        {
          '@type': 'WebPage',
          '@id': canonical,
          url: canonical,
          name: route.title,
          description: route.description,
          inLanguage: 'zh-CN',
          isPartOf: { '@id': SITE + '/#website' },
        },
        ...(route.path
          ? [
              {
                '@type': 'BreadcrumbList',
                itemListElement: [
                  { '@type': 'ListItem', position: 1, name: HOME_ROUTE?.name || '首页', item: SITE + '/' },
                  { '@type': 'ListItem', position: 2, name: route.name, item: canonical },
                ],
              },
            ]
          : []),
      ],
    }
    // JSON 里的 < 转成 \u003c，避免文案里出现 </script> 时提前闭合脚本。
    tags.push('  <script type="application/ld+json">' + JSON.stringify(graph).replace(/</g, '\\u003c') + '</script>')
  }

  return tags.join('\n')
}

function staticFor(route) {
  // 和 AppShell 的导航一致：5 项主导航（首页/加入/问题/论文/贡献榜）+ 我的。
  // 静态页没有 JS，链接直接写 GitHub Pages 的扩展名解析路径，不带 #。
  const navRoutes = [
    ...ROUTES.filter((item) => item.path !== 'user'),
    ...ROUTES.filter((item) => item.path === 'user'),
  ]
  const nav = navRoutes.map(
    (item) => `<a href="${esc(BASE_PATH + (item.path ? item.path : ''))}">${esc(item.name)}</a>`,
  ).join('')
  const bullets = route.bullets.map((text) => `<li>${esc(text)}</li>`).join('')
  return [
    '<div class="seo-static">',
    `  <p class="seo-kicker">${esc(siteName)}</p>`,
    route.path ? `  <h1>${esc(route.h1)}</h1>` : '  <h2 id="purpose">了解论文审计台</h2>',
    `  <p class="seo-lede">${esc(route.lede)}</p>`,
    `  <ul>${bullets}</ul>`,
    `  <nav class="seo-nav" aria-label="站内导航">${nav}</nav>`,
    '</div>',
  ].join('\n')
}

async function render(route, is404 = false) {
  let html = BASE_HTML
  // 一律用函数替换：文案里的 $& 之类不会被 String.replace 当成替换模式展开。
  html = html.replace(/<title>[\s\S]*?<\/title>/, () => `<title>${esc(route.title)}</title>`)
  html = html.replace(/<meta\s+name="description"[^>]*\/?>/, () => `<meta name="description" content="${esc(route.description)}" />`)
  // 图标改成站点根下的绝对地址：404.html 会被任意深度的路径用到，
  // 相对路径 icon.svg 会解析到不存在的子目录。
  html = html.replace(/<link rel="icon" href="[^"]*"\s*\/?>/, () => `<link rel="icon" href="${esc(BASE_PATH + 'icon.svg')}" />`)

  if (html.includes('<!-- SEO_HEAD -->')) {
    html = html.replace('<!-- SEO_HEAD -->', () => headFor(route, is404))
  } else {
    html = html.replace('</head>', () => headFor(route, is404) + '\n</head>')
  }

  const content = is404
    ? '<div class="seo-static"><p class="seo-kicker">Paper Audit Desk · 论文审计台</p><h1>这条记录不在档案里。</h1><p class="seo-lede">地址可能写错了，或者这条结论已经被撤回。可以回到概览，或看看问题与证据。</p><nav class="seo-nav" aria-label="站内导航"><a href="' + esc(BASE_PATH) + '">回概览</a><a href="' + esc(BASE_PATH + 'findings') + '">看问题与证据</a></nav></div>'
    : (route.path ? '' : homeCover) + staticFor(route)

  if (!/<div id="root">\s*<\/div>/.test(html)) {
    throw new Error('构建出的 index.html 里找不到空的 <div id="root"></div>，无法注入静态摘要')
  }
  html = html.replace(/<div id="root">\s*<\/div>/, () => `<div id="root">${content}</div>`)
  const style = await coverStyle(content)
  return html.replace('<!-- COVER_STYLE -->', () => style)
}

for (const route of ROUTES) {
  const file = join(DIST, route.path ? route.path + '.html' : 'index.html')
  writeFileSync(file, await render(route))
  console.log('prerender: ' + file.slice(DIST.length + 1))
}

// 已并入其它页面的旧地址（/lean、/recommend）：不生成正文，给一个 noindex 的跳转页，
// 免得直接请求落到 404；有 query 时在跳转目标后原样带上。
// 目标跟着访客进来的形态走：GitHub Pages 项目站在 /paper-audit-desk/ 下，
// Cloudflare 镜像挂在站点根；判断方式与 web/index.html 的旧地址迁移一致。
function redirectTarget(redirect, base = BASE_PATH) {
  return base + redirect.to + (redirect.query ? '?' + redirect.query : '')
}

function redirectScript(redirect) {
  // base 自带结尾斜杠：拼相对路径时不能再加 '/'，否则会跳成 /paper-audit-desk//results。
  const relative = redirect.to
  const rooted = '/' + redirect.to
  const fixed = redirect.query ? '?' + redirect.query : ''
  const sep = redirect.query ? '&' : '?'
  return [
    '    (function () {',
    `      var base = ${JSON.stringify(BASE_PATH)};`,
    `      var to = base + ${JSON.stringify(relative)};`,
    '      // 不在项目前缀下（Cloudflare 镜像）就跳根下的同名路径，别把访客带回 /paper-audit-desk/。',
    `      if (location.pathname.indexOf(base) !== 0) to = ${JSON.stringify(rooted)};`,
    `      var fixed = ${JSON.stringify(fixed)};`,
    '      var query = location.search.slice(1);',
    `      location.replace(to + fixed + (query ? ${JSON.stringify(sep)} + query : ''));`,
    '    })();',
  ].join('\n')
}

function renderRedirect(redirect) {
  const target = redirectTarget(redirect)
  return `<!DOCTYPE html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>正在跳转 · Paper Audit Desk</title>
  <meta name="robots" content="noindex,follow" />
  <meta http-equiv="refresh" content="0;url=${esc(target)}" />
  <script>
${redirectScript(redirect)}
  </script>
</head>
<body>
  <p>正在跳转到 <a href="${esc(target)}">Paper Audit Desk</a>…</p>
</body>
</html>
`
}

for (const redirect of REDIRECTS) {
  const file = join(DIST, redirect.path + '.html')
  writeFileSync(file, renderRedirect(redirect))
  console.log('prerender: ' + redirect.path + '.html → ' + redirectTarget(redirect))
}
console.log('prerender: ' + ROUTES.length + ' 条正式路由 · ' + REDIRECTS.length + ' 条跳转页')

const notFound = {
  ...HOME_ROUTE,
  title: '页面不存在 · Paper Audit Desk',
  description: '这条记录不在档案里。地址可能写错了，或者这条结论已经被撤回。',
  keywords: '',
}
writeFileSync(join(DIST, '404.html'), await render(notFound, true))
console.log('prerender: 404.html')

const urls = ROUTES.map((route) => {
  const loc = canonicalOf(route)
  return `  <url><loc>${esc(loc)}</loc></url>`
}).join('\n')
writeFileSync(
  join(DIST, 'sitemap.xml'),
  `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${urls}\n</urlset>\n`,
)
console.log('prerender: sitemap.xml')

writeFileSync(
  join(DIST, 'robots.txt'),
  // 站点挂在 /paper-audit-desk/ 下，而爬虫只读主机根的 robots.txt：
  // 这份文件不会被抓取，sitemap 得在 Search Console / 百度资源平台提交才生效。
  `User-agent: *\nAllow: /\n\nSitemap: ${SITE}/sitemap.xml\n`,
)
console.log('prerender: robots.txt')
