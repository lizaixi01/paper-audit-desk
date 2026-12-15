import { useSyncExternalStore } from 'react'

/**
 * 中英文切换。中文是原文，英文逐句写在调用处：t('首页', 'Home')。
 * 还没翻的页面直接显示中文，不会出现空白或 key 名。
 * 选择存在 localStorage('lang')；没选过一律中文：现在只翻了顶栏、菜单、首页、页脚和公告栏，
 * 按浏览器语言自动切英文会让外国访客看到半中半英的站。全站翻完后再考虑自动识别。
 */
export type Lang = 'zh' | 'en'

const KEY = 'lang'
const listeners = new Set<() => void>()

function stored(): Lang | null {
  try {
    const value = window.localStorage.getItem(KEY)
    return value === 'zh' || value === 'en' ? value : null
  } catch { return null }
}

let current: Lang = typeof window === 'undefined' ? 'zh' : stored() ?? 'zh'
apply(current)

function apply(lang: Lang) {
  if (typeof document === 'undefined') return
  document.documentElement.lang = lang === 'zh' ? 'zh-CN' : 'en'
  document.documentElement.dataset.lang = lang
}

export function getLang(): Lang { return current }

export function setLang(lang: Lang) {
  if (lang === current) return
  current = lang
  try { window.localStorage.setItem(KEY, lang) } catch { /* 禁用存储也能切换，只是不记住 */ }
  apply(lang)
  listeners.forEach(fn => fn())
}

// 别的标签页切了语言：全局只听一次，改完通知所有订阅者（每个组件各听一次会只刷新第一个）。
function onStorage(event: StorageEvent) {
  if (event.key !== KEY) return
  const next = stored()
  if (!next || next === current) return
  current = next
  apply(next)
  listeners.forEach(fn => fn())
}

function subscribe(fn: () => void) {
  if (!listeners.size) window.addEventListener('storage', onStorage)
  listeners.add(fn)
  return () => {
    listeners.delete(fn)
    if (!listeners.size) window.removeEventListener('storage', onStorage)
  }
}

export function useLang(): Lang {
  return useSyncExternalStore(subscribe, getLang, () => 'zh')
}

/** 选一句：中文原文和英文译文都写在调用处。 */
export type T = <V>(zh: V, en: V) => V

export function useT(): T {
  const lang = useLang()
  return ((zh, en) => lang === 'en' ? en : zh) as T
}
