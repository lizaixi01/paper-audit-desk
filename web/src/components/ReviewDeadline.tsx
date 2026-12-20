import { useSyncExternalStore } from 'react'
import { beijingTime, remaining } from '../lib/beijing'

// 所有倒计时共用一个时钟。切回网页按实际截止时间校准，只刷新计时文字。
const listeners = new Set<() => void>()
let now = Date.now()
let timer: number | undefined
function tick() {
  now = Date.now()
  listeners.forEach(fn => fn())
}
function resume() {
  window.clearInterval(timer)
  if (!document.hidden) {
    tick()
    timer = window.setInterval(tick, 1000)
  }
}
function subscribe(fn: () => void) {
  listeners.add(fn)
  if (listeners.size === 1) {
    document.addEventListener('visibilitychange', resume)
    resume()
  }
  return () => {
    listeners.delete(fn)
    if (!listeners.size) {
      window.clearInterval(timer)
      document.removeEventListener('visibilitychange', resume)
    }
  }
}
const read = () => now

export default function ReviewDeadline({ until }: { until: string }) {
  const clock = useSyncExternalStore(subscribe, read)
  const end = Date.parse(until)
  if (!Number.isFinite(end)) return <>，截止时间待确认</>
  return <>，<time className="num" dateTime={until}>{beijingTime(until)}</time> 前交（北京时间）
    <strong role="timer" className="num inline-block text-ink">{remaining(end, clock)}</strong>
  </>
}
