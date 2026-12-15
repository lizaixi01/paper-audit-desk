import { useLayoutEffect, useState } from 'react'
import { flushSync } from 'react-dom'

// 品牌色只用 logo 的朱砂红和米白：默认浅色米白，深色是朱砂调深的底；首屏由 index.html 在加载样式之前选好主题。
export const themes = [
  ['light', '浅色 · 印泥米白', 'Seal Paper'],
  ['dark', '深色 · 朱砂深底', 'Cinnabar Night'],
] as const

export type Theme = typeof themes[number][0]

export function useTheme() {
  const [theme, setTheme] = useState<Theme>(() =>
    document.documentElement.dataset.theme === 'dark' ? 'dark' : 'light',
  )

  useLayoutEffect(() => {
    const root = document.documentElement
    root.classList.toggle('dark', theme === 'dark')
    root.dataset.theme = theme
    const band = getComputedStyle(root).getPropertyValue('--band').trim()
    document.querySelector('meta[name="theme-color"]')?.setAttribute('content', band)
    try {
      localStorage.setItem('theme', theme)
      localStorage.setItem('desk.edition', '3')
      localStorage.setItem('desk.day', 'light')
    } catch { /* 禁用存储也可以切换主题 */ }
  }, [theme])

  const select = (next: Theme) => {
    if (theme === next) return
    const apply = () => setTheme(next)
    if (!document.startViewTransition || window.matchMedia('(prefers-reduced-motion: reduce)').matches) {
      apply()
      return
    }
    document.startViewTransition(() => flushSync(apply))
  }

  return { theme, select, toggle: () => select(theme === 'dark' ? 'light' : 'dark') }
}
