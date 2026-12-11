import { useCallback, useEffect, useRef } from 'react'
import type { PointerEvent as ReactPointerEvent, RefObject } from 'react'
import { backdropOpacity, shouldDismiss, trackOffset } from './drag'

/** 从这些元素上按下时不启动拖拽（它们有自己的点击/选择/输入行为）。 */
const IGNORE_SELECTOR =
  'input, textarea, select, button, a, pre, code, [contenteditable="true"], [data-drawer-no-drag]'

/** 只取最后 100ms 的指针采样算松手速度。 */
const VELOCITY_WINDOW_MS = 100
/** 松手前停住超过 100ms，速度按 0 算（按住不动再松手不该甩出去）。 */
const VELOCITY_STALE_MS = 100

/** 出场动画时长，与 motion.css 里的 --drawer-exit 对齐。 */
const EXIT_MS = 180
/** transitionend 没来（被打断、浏览器合并）时的兜底。 */
const EXIT_FALLBACK_MS = 220

/** 临界阻尼弹簧：stiffness 560 → 约 280ms 归位，不回弹、不出现缝隙。 */
const SPRING_STIFFNESS = 560
const SPRING_DAMPING = 2 * Math.sqrt(SPRING_STIFFNESS)
const SETTLE_POSITION = 0.5
const SETTLE_VELOCITY = 12

const EXIT_EASE = 'cubic-bezier(0.23, 1, 0.32, 1)'

type Sample = { t: number; y: number }

interface DragDismissOptions {
  /** 会被 translateY 拖着走的面板。 */
  panelRef: RefObject<HTMLElement | null>
  /** 跟随位移淡出的背景遮罩。 */
  scrimRef: RefObject<HTMLElement | null>
  /** 出场动画播完（减少动态效果时立即）后调用，由 Drawer 负责真正关闭。 */
  onDismissed: () => void
  /** 手指按下并接管时调用，让 Drawer 取消正在进行的关闭。 */
  onGrab?: () => void
  /** 当前是否允许开始拖拽（关闭动画期间不接管）。 */
  canStart?: () => boolean
}

/** 读元素当前的实际位移，接管回弹/出场时从这里续上。 */
function readTranslateY(el: HTMLElement): number {
  const transform = getComputedStyle(el).transform
  if (!transform || transform === 'none') return 0
  try {
    return new DOMMatrixReadOnly(transform).m42
  } catch {
    return 0
  }
}

function movePanel(panel: HTMLElement, y: number) {
  panel.style.transform = `translateY(${y}px)`
}

function fadeScrim(scrim: HTMLElement | null, y: number, height: number) {
  if (!scrim) return
  scrim.style.opacity = String(backdropOpacity(y, Math.max(1, height)))
}

export function useDragDismiss({ panelRef, scrimRef, onDismissed, onGrab, canStart }: DragDismissOptions) {
  const dismissedRef = useRef(onDismissed)
  const grabRef = useRef(onGrab)
  const canStartRef = useRef(canStart)

  useEffect(() => {
    dismissedRef.current = onDismissed
    grabRef.current = onGrab
    canStartRef.current = canStart
  }, [onDismissed, onGrab, canStart])

  const samples = useRef<Sample[]>([])
  const active = useRef(false)
  const pointerId = useRef(-1)
  const startY = useRef(0)
  const startOffset = useRef(0)
  const offset = useRef(0)
  const raf = useRef<number | null>(null)
  const timer = useRef<number | null>(null)
  const endListener = useRef<((event: TransitionEvent) => void) | null>(null)

  /** 停掉 rAF、兜底计时器和 transitionend 监听。 */
  const stopMotion = useCallback(() => {
    if (raf.current !== null) {
      cancelAnimationFrame(raf.current)
      raf.current = null
    }
    if (timer.current !== null) {
      window.clearTimeout(timer.current)
      timer.current = null
    }
    const panel = panelRef.current
    const listener = endListener.current
    if (panel && listener) panel.removeEventListener('transitionend', listener)
    endListener.current = null
  }, [panelRef])

  /** 清掉内联位移，交还给 CSS 状态（open/closing）。 */
  const clearInline = useCallback(() => {
    const panel = panelRef.current
    if (panel) {
      panel.style.transition = ''
      panel.style.transform = ''
      panel.style.opacity = ''
      delete panel.dataset.dragging
    }
    const scrim = scrimRef.current
    if (scrim) {
      scrim.style.transition = ''
      scrim.style.opacity = ''
    }
  }, [panelRef, scrimRef])

  /** 供 Drawer 在重新打开/外部关闭时打断手势，从当前进度接上 CSS 过渡。 */
  const cancel = useCallback(() => {
    active.current = false
    stopMotion()
    clearInline()
  }, [clearInline, stopMotion])

  /** 回弹到静止：清掉内联值，交给 data-state="open" 的 CSS 目标。 */
  const settleAtRest = useCallback(() => {
    active.current = false
    stopMotion()
    const panel = panelRef.current
    if (panel) {
      // data-dragging 还在时 transition 是 none，先清位移再放开，避免多播一段过渡。
      panel.style.transition = 'none'
      panel.style.transform = ''
      panel.style.opacity = ''
      delete panel.dataset.dragging
    }
    const scrim = scrimRef.current
    if (scrim) {
      scrim.style.transition = 'none'
      scrim.style.opacity = ''
    }
    // 下一帧把内联 transition 交还给 CSS，期间没有属性变化，不会触发动画。
    requestAnimationFrame(() => {
      if (active.current) return
      if (panel) panel.style.transition = ''
      if (scrim) scrim.style.transition = ''
    })
  }, [panelRef, scrimRef, stopMotion])

  const finishDismiss = useCallback(() => {
    active.current = false
    stopMotion()
    dismissedRef.current()
  }, [stopMotion])

  /** 从当前位移继续往下出场，播完再让 Drawer 真正 close()。 */
  const playDismiss = useCallback(() => {
    const panel = panelRef.current
    if (!panel) {
      finishDismiss()
      return
    }
    const scrim = scrimRef.current
    stopMotion()
    delete panel.dataset.dragging
    panel.style.transition = `transform ${EXIT_MS}ms ${EXIT_EASE}, opacity ${EXIT_MS}ms linear`
    panel.style.transform = 'translateY(100%)'
    panel.style.opacity = '0'
    if (scrim) {
      scrim.style.transition = `opacity ${EXIT_MS}ms linear`
      scrim.style.opacity = '0'
    }
    const done = () => {
      if (active.current) return
      finishDismiss()
    }
    const listener = (event: TransitionEvent) => {
      if (event.target !== panel || event.propertyName !== 'transform') return
      done()
    }
    endListener.current = listener
    panel.addEventListener('transitionend', listener)
    timer.current = window.setTimeout(done, EXIT_FALLBACK_MS)
  }, [finishDismiss, stopMotion])

  /** 松手但没过阈值：带着松手速度弹回 0。 */
  const springToRest = useCallback(
    (panel: HTMLElement, velocity: number) => {
      stopMotion()
      let x = readTranslateY(panel)
      let v = velocity
      let last = performance.now()
      const scrim = scrimRef.current
      const tick = (now: number) => {
        const elapsed = Math.min(64, Math.max(0, now - last))
        last = now
        const steps = Math.max(1, Math.ceil(elapsed / 4))
        const h = elapsed / steps / 1000
        for (let i = 0; i < steps; i += 1) {
          const accel = -SPRING_STIFFNESS * x - SPRING_DAMPING * v
          v += accel * h
          x += v * h
        }
        if (Math.abs(x) <= SETTLE_POSITION && Math.abs(v) <= SETTLE_VELOCITY) {
          settleAtRest()
          return
        }
        movePanel(panel, x)
        fadeScrim(scrim, Math.max(0, x), panel.offsetHeight)
        raf.current = requestAnimationFrame(tick)
      }
      raf.current = requestAnimationFrame(tick)
    },
    [scrimRef, settleAtRest, stopMotion],
  )

  const releaseVelocity = useCallback((): number => {
    const list = samples.current
    const last = list[list.length - 1]
    if (!last || list.length < 2) return 0
    if (performance.now() - last.t > VELOCITY_STALE_MS) return 0
    const first = list[0]
    const span = last.t - first.t
    if (span <= 0) return 0
    return (last.y - first.y) / span
  }, [])

  const onPointerDown = useCallback(
    (event: ReactPointerEvent<HTMLElement>) => {
      if (event.pointerType === 'mouse' && event.button !== 0) return
      if (active.current) return
      if (canStartRef.current && !canStartRef.current()) return
      const panel = panelRef.current
      if (!panel) return
      const target = event.target as Element | null
      if (target && target.closest(IGNORE_SELECTOR)) return
      const selection = window.getSelection()
      if (selection && !selection.isCollapsed) return
      const scroller = target?.closest('[data-drawer-scroll]') as HTMLElement | null
      if (scroller && scroller.scrollTop > 0) return

      // 先读当前位移，再通知 Drawer 取消关闭（它会切回 open 状态）。
      const current = readTranslateY(panel)
      grabRef.current?.()
      stopMotion()

      active.current = true
      pointerId.current = event.pointerId
      startY.current = event.clientY
      startOffset.current = current
      offset.current = current
      samples.current = [{ t: performance.now(), y: event.clientY }]

      panel.dataset.dragging = 'true'
      panel.style.transition = 'none'
      panel.style.opacity = ''
      movePanel(panel, current)
      const scrim = scrimRef.current
      if (scrim) {
        scrim.style.transition = 'none'
        fadeScrim(scrim, Math.max(0, current), panel.offsetHeight)
      }
      try {
        event.currentTarget.setPointerCapture?.(event.pointerId)
      } catch {
        // 合成指针或已失效的 pointerId：没有捕获也能靠元素上的 move/up 继续。
      }
    },
    [panelRef, scrimRef, stopMotion],
  )

  const onPointerMove = useCallback(
    (event: ReactPointerEvent<HTMLElement>) => {
      if (!active.current || event.pointerId !== pointerId.current) return
      const panel = panelRef.current
      if (!panel) return
      const next = trackOffset(startOffset.current, event.clientY - startY.current)
      offset.current = next
      movePanel(panel, next)
      fadeScrim(scrimRef.current, Math.max(0, next), panel.offsetHeight)

      const t = performance.now()
      const list = samples.current
      list.push({ t, y: event.clientY })
      while (list.length > 2 && t - list[0].t > VELOCITY_WINDOW_MS) list.shift()
    },
    [panelRef, scrimRef],
  )

  const endDrag = useCallback(
    (event: ReactPointerEvent<HTMLElement>, cancelled: boolean) => {
      if (!active.current || event.pointerId !== pointerId.current) return
      active.current = false
      try {
        event.currentTarget.releasePointerCapture(event.pointerId)
      } catch {
        // 指针已经释放，忽略。
      }
      const panel = panelRef.current
      if (!panel) return
      const reduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches
      const velocity = cancelled ? 0 : releaseVelocity()
      const dismiss = !cancelled && shouldDismiss({ dy: offset.current, velocity })
      if (dismiss) {
        if (reduced) finishDismiss()
        else playDismiss()
        return
      }
      if (reduced) settleAtRest()
      else springToRest(panel, velocity * 1000)
    },
    [finishDismiss, playDismiss, releaseVelocity, settleAtRest, springToRest],
  )

  const onPointerUp = useCallback(
    (event: ReactPointerEvent<HTMLElement>) => endDrag(event, false),
    [endDrag],
  )
  const onPointerCancel = useCallback(
    (event: ReactPointerEvent<HTMLElement>) => endDrag(event, true),
    [endDrag],
  )
  const onLostPointerCapture = useCallback(
    (event: ReactPointerEvent<HTMLElement>) => {
      if (!active.current || event.pointerId !== pointerId.current) return
      active.current = false
      const panel = panelRef.current
      if (!panel) return
      if (window.matchMedia('(prefers-reduced-motion: reduce)').matches) settleAtRest()
      else springToRest(panel, 0)
    },
    [settleAtRest, springToRest],
  )

  useEffect(() => stopMotion, [stopMotion])

  return { cancel, onPointerDown, onPointerMove, onPointerUp, onPointerCancel, onLostPointerCapture }
}
