import { useEffect, useRef, useState } from 'react'
import type { RefObject } from 'react'

/**
 * 元素接近视口时返回 true（只触发一次）。
 * 用于把大 JSON 的加载推迟到区块即将可见时：rootMargin 400px 留出预取余量，
 * 首屏不为下方的历史记录付出任务/论文数据的请求；没有 IntersectionObserver 时直接放行。
 */
export function useInView<T extends HTMLElement = HTMLDivElement>(
  rootMargin = '400px',
  enabled = true,
): [RefObject<T | null>, boolean] {
  const ref = useRef<T | null>(null)
  const [inView, setInView] = useState(false)

  useEffect(() => {
    if (!enabled) return
    const el = ref.current
    if (!el) return
    if (typeof IntersectionObserver === 'undefined') {
      setInView(true)
      return
    }
    const observer = new IntersectionObserver(
      (entries) => {
        if (entries.some((entry) => entry.isIntersecting)) {
          setInView(true)
          observer.disconnect()
        }
      },
      { rootMargin },
    )
    observer.observe(el)
    return () => observer.disconnect()
  }, [rootMargin, enabled])

  return [ref, inView]
}
