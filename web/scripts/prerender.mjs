// 构建后把单页应用渲染成每个路由一份静态 HTML：
// 每页有自己的 title / description / canonical / OG / JSON-LD 和一段可读摘要，
// 没有 JS 的爬虫也能拿到内容；应用启动后照常接管 #root。
// 同时生成 sitemap.xml、robots.txt 和 GitHub Pages 的 404.html。
import { readFileSync, writeFileSync, existsSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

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
const BASE_HTML = readFileSync(INDEX, 'utf8')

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
                  { '@type': 'ListItem', position: 1, name: '概览', item: SITE + '/' },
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
  const nav = ROUTES.map(
    (item) => `<a href="${esc(BASE_PATH + (item.path ? item.path : ''))}">${esc(item.name)}</a>`,
  ).join('')
  const bullets = route.bullets.map((text) => `<li>${esc(text)}</li>`).join('')
  return [
    '<div class="seo-static">',
    `  <p class="seo-kicker">${esc(siteName)}</p>`,
    `  <h1>${esc(route.h1)}</h1>`,
    `  <p class="seo-lede">${esc(route.lede)}</p>`,
    `  <ul>${bullets}</ul>`,
    `  <nav class="seo-nav" aria-label="站内导航">${nav}</nav>`,
    '</div>',
  ].join('\n')
}

function render(route, is404 = false) {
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
    : staticFor(route)

  if (!/<div id="root">\s*<\/div>/.test(html)) {
    throw new Error('构建出的 index.html 里找不到空的 <div id="root"></div>，无法注入静态摘要')
  }
  html = html.replace(/<div id="root">\s*<\/div>/, () => `<div id="root">${content}</div>`)
  return html
}

for (const route of ROUTES) {
  const file = join(DIST, route.path ? route.path + '.html' : 'index.html')
  writeFileSync(file, render(route))
  console.log('prerender: ' + file.slice(DIST.length + 1))
}

const home = ROUTES.find((route) => route.path === '')
const notFound = {
  ...home,
  title: '页面不存在 · Paper Audit Desk',
  description: '这条记录不在档案里。地址可能写错了，或者这条结论已经被撤回。',
  keywords: '',
}
writeFileSync(join(DIST, '404.html'), render(notFound, true))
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
