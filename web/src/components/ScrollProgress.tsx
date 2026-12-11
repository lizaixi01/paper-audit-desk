import { useEffect, useRef } from 'react'

/**
 * 页头底部 2px 的阅读进度线：rAF 合并 scroll，只写自身 CSS 变量，
 * 由 transform: scaleX() 消费，不触发重排。aria-hidden，纯视觉。
 */
export default function ScrollProgress() {
  const ref = useRef<HTMLDivElement | null>(null)

  useEffect(() => {
    let frame = 0

    const paint = () => {
      frame = 0
      const el = ref.current
      if (!el) return
      const max = document.documentElement.scrollHeight - window.innerHeight
      const ratio = max > 0 ? Math.min(1, Math.max(0, window.scrollY / max)) : 0
      el.style.setProperty('--scroll-progress', String(ratio))
    }

    const schedule = () => {
      if (!frame) frame = requestAnimationFrame(paint)
    }

    paint()
    window.addEventListener('scroll', schedule, { passive: true })
    window.addEventListener('resize', schedule, { passive: true })
    return () => {
      window.removeEventListener('scroll', schedule)
      window.removeEventListener('resize', schedule)
      if (frame) cancelAnimationFrame(frame)
    }
  }, [])

  return <div ref={ref} className="scroll-progress" aria-hidden="true" />
}
