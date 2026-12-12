import seoData from '../../seo-routes.json'
import { SITE } from './site'

/** 每个路由的静态 SEO 文案：构建时写进 HTML，运行时同步到 title / meta / canonical。 */
export interface SeoRoute {
  path: string
  name: string
  title: string
  description: string
  keywords: string
  h1: string
  lede: string
  bullets: string[]
}

export const SEO_ROUTES: SeoRoute[] = seoData.routes as SeoRoute[]

const BY_PATH = new Map<string, SeoRoute>(
  SEO_ROUTES.map((route) => [route.path === '' ? '/' : '/' + route.path, route]),
)

/** 把 /join/、/join.html、/index.html 这类旧地址归一到正式路径。 */
export function normalizePath(pathname: string): string {
  let path = pathname.replace(/\/+$/, '')
  if (path === '') return '/'
  if (path.endsWith('/index.html')) {
    path = path.slice(0, -'/index.html'.length) || '/'
  } else if (path.endsWith('.html')) {
    path = path.slice(0, -'.html'.length)
  }
  return path || '/'
}

export function matchSeo(pathname: string): SeoRoute | undefined {
  return BY_PATH.get(normalizePath(pathname))
}

export function seoFor(pathname: string): SeoRoute {
  return matchSeo(pathname) ?? SEO_ROUTES[0]
}

export function canonicalFor(route: SeoRoute): string {
  return SITE + (route.path ? '/' + route.path : '/')
}

const setMeta = (attr: 'name' | 'property', key: string, content: string): void => {
  let el = document.head.querySelector<HTMLMetaElement>(`meta[${attr}="${key}"]`)
  if (!el) {
    el = document.createElement('meta')
    el.setAttribute(attr, key)
    document.head.appendChild(el)
  }
  el.setAttribute('content', content)
}

const setCanonical = (href: string): void => {
  let link = document.head.querySelector<HTMLLinkElement>('link[rel="canonical"]')
  if (!link) {
    link = document.createElement('link')
    link.rel = 'canonical'
    document.head.appendChild(link)
  }
  link.href = href
}

const removeAll = (selector: string): void => {
  document.head.querySelectorAll(selector).forEach((el) => el.remove())
}

const ALTERNATES = ['zh-CN', 'x-default']

/** hreflang 跟着 canonical 走；404 时被删掉了，回到正式页要补回来。 */
const setAlternates = (href: string): void => {
  const found = new Set<string>()
  document.head.querySelectorAll<HTMLLinkElement>('link[rel="alternate"][hreflang]').forEach((el) => {
    el.href = href
    found.add(el.getAttribute('hreflang') || '')
  })
  ALTERNATES.filter((lang) => !found.has(lang)).forEach((lang) => {
    const el = document.createElement('link')
    el.rel = 'alternate'
    el.hreflang = lang
    el.href = href
    document.head.appendChild(el)
  })
}

const NOT_FOUND_TITLE = '页面不存在 · Paper Audit Desk'
const NOT_FOUND_DESCRIPTION = '这条记录不在档案里。地址可能写错了，或者这条结论已经被撤回。'

/** 客户端换页后同步 head，避免整站只有首页一份 title / description。 */
export function applySeo(pathname: string): void {
  const route = matchSeo(pathname)

  if (!route) {
    // 未知地址：noindex，并且把上一页留下的 canonical / og:url / hreflang 清掉。
    // 留着它们等于对爬虫说「这个错地址就是某个正式页的副本」，和 noindex 自相矛盾。
    document.title = NOT_FOUND_TITLE
    setMeta('name', 'robots', 'noindex,follow')
    setMeta('name', 'description', NOT_FOUND_DESCRIPTION)
    setMeta('property', 'og:title', NOT_FOUND_TITLE)
    setMeta('property', 'og:description', NOT_FOUND_DESCRIPTION)
    setMeta('name', 'twitter:title', NOT_FOUND_TITLE)
    setMeta('name', 'twitter:description', NOT_FOUND_DESCRIPTION)
    removeAll('link[rel="canonical"], link[rel="alternate"][hreflang], meta[property="og:url"], meta[name="keywords"]')
    return
  }

  const canonical = canonicalFor(route)
  document.title = route.title
  setMeta('name', 'robots', 'index,follow,max-image-preview:large')
  setMeta('name', 'description', route.description)
  setMeta('name', 'keywords', route.keywords)
  setMeta('property', 'og:title', route.title)
  setMeta('property', 'og:description', route.description)
  setMeta('property', 'og:url', canonical)
  setMeta('name', 'twitter:title', route.title)
  setMeta('name', 'twitter:description', route.description)
  setCanonical(canonical)
  setAlternates(canonical)
}
