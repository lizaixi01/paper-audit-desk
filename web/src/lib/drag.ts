/**
 * 抽屉拖拽的纯计算：把指针位移翻译成面板位移、关闭判定和出场进度。
 * 不碰 DOM，阈值和边界都在这里定义，便于单测锁住手感参数。
 */

/** 松手时位移超过这个值（px）就关闭。 */
export const DISMISS_DISTANCE = 120

/** 松手时向下速度超过这个值（px/ms）且位移为正就关闭。 */
export const DISMISS_VELOCITY = 0.55

/** 负位移（往屏幕上方拉）只跟随 35%，像被橡皮筋拽住。 */
export const RUBBER_BAND = 0.35

/** 位移到面板高度的多少比例时，背景遮罩完全淡出。 */
export const BACKDROP_FADE = 0.9

/** 负位移走橡皮筋，正位移 1:1 跟手。 */
export function resistance(dy: number): number {
  return dy < 0 ? dy * RUBBER_BAND : dy
}

/**
 * 从按下点算起，加上回弹/出场中途接管时的当前位移。
 * start >= 0 时先 1:1 跟手，越过 0 才进橡皮筋；
 * start < 0 时（已在阻尼区）反向拉回是 1:1，继续上拉才打折。
 */
export function trackOffset(start: number, delta: number): number {
  if (start >= 0) return resistance(start + delta)
  return delta >= 0 ? start + delta : start + delta * RUBBER_BAND
}

export interface DismissInput {
  /** 面板当前位移（已含阻尼）。 */
  dy: number
  /** 手指松手速度，px/ms，向下为正。 */
  velocity: number
}

/** 位移过线，或者「往下甩」的速度过线且确实有位移，就关闭。 */
export function shouldDismiss({ dy, velocity }: DismissInput): boolean {
  if (!Number.isFinite(dy) || !Number.isFinite(velocity)) return false
  if (dy <= 0) return false
  return dy > DISMISS_DISTANCE || velocity > DISMISS_VELOCITY
}

/** 把位移换算成 0–1 的出场进度，用来联动背景遮罩的不透明度。 */
export function dismissProgress(dy: number, travel: number): number {
  if (!Number.isFinite(dy) || !Number.isFinite(travel) || travel <= 0) return 0
  return Math.min(1, Math.max(0, dy / travel))
}

/** 遮罩不透明度：拖得越远越透，位移为 0 时保持 1。 */
export function backdropOpacity(dy: number, travel: number): number {
  return Math.max(0, 1 - BACKDROP_FADE * dismissProgress(dy, travel))
}
