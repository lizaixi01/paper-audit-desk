import type { AiUsageRow } from './types'

/**
 * 审计台 AI「第二版与等价」积压的走势和清空速度，只读 data/ai_usage.json 每轮记下的 backlog 快照
 * （tools/lean_desk.py ai_backlog 算的），不在前端另算一遍待办。
 */
export interface BacklogPoint { at: number; write: number; equiv: number }
export interface BacklogBin extends BacklogPoint { total: number; /** 这一小时里有没有新快照；没有就是沿用上一次的。 */ fresh: boolean }

const HOUR = 3600e3

/** 分出去的历史任务不算完成。只用相同排程范围内的连续快照算速度。 */
function comparableRows(usage?: AiUsageRow[] | null) {
  const rows = (usage || [])
    .filter((r) => typeof r.backlog?.second === 'number' && typeof r.backlog?.equiv === 'number' && Number.isFinite(Date.parse(r.at)))
    .sort((a, b) => Date.parse(a.at) - Date.parse(b.at))
  const scheduled = rows.filter((r) => r.limits?.legacy != null)
  if (!scheduled.length) return rows
  let start = scheduled.length - 1
  while (start && scheduled[start - 1].limits?.legacy === scheduled[start].limits?.legacy) start--
  return scheduled.slice(start)
}

export function backlogPoints(usage?: AiUsageRow[] | null): BacklogPoint[] {
  return comparableRows(usage)
    .map((r) => ({ at: Date.parse(r.at), write: r.backlog!.second as number, equiv: r.backlog!.equiv as number }))
}

/** 最近 hours 小时，每小时一格，取那一小时最后一次快照；没有快照的沿用前一格。第一次快照之前的格子不给。 */
export function backlogBins(points: BacklogPoint[], hours: number, now: number): BacklogBin[] {
  const end = Math.floor(now / HOUR)
  const bins: BacklogBin[] = []
  let i = 0
  let last: BacklogPoint | null = null
  for (let h = end - hours + 1; h <= end; h++) {
    let fresh = false
    while (i < points.length && points[i].at < (h + 1) * HOUR) {
      fresh = points[i].at >= h * HOUR
      last = points[i++]
    }
    if (last) bins.push({ at: h * HOUR, write: last.write, equiv: last.equiv, total: last.write + last.equiv, fresh })
  }
  return bins
}

export interface Drain {
  /** 平均每小时有几件离开队列（做成的和试满停住的都算），已扣掉新进来的；负数是在变多。 */
  perHour: number
  /** 实际用来算的时间跨度（小时）。 */
  span: number
  /** 按这个速度队列排空还要几小时；没在减少时为 null。 */
  hoursLeft: number | null
}

/** 快照隔这么久没更新就不再推算速度：多半是巡检停了，旧速度不能当现在的。 */
export const STALE_HOURS = 2

/**
 * 最近 window 小时队列净减少的速度。快照只记排队数，分不出减少的是做成了还是试满停住，
 * 所以页面只能说「离开队列」，不能说「做完」。
 */
export function drainRate(points: BacklogPoint[], now: number, window = 6): Drain | null {
  const last = points[points.length - 1]
  if (!last || now - last.at > STALE_HOURS * HOUR) return null
  const left = last.write + last.equiv
  const first = points.find((p) => last.at - p.at <= window * HOUR)!
  const span = (last.at - first.at) / HOUR
  if (span < 1) return null
  const perHour = (first.write + first.equiv - left) / span
  return { perHour, span, hoursLeft: left > 0 && perHour > 0 ? left / perHour : null }
}

/** 最近一轮慢车道做了几件、积压净变化多少（和上一轮慢车道比）。 */
export function lastRound(usage?: AiUsageRow[] | null): { at: string; done: number; net: number } | null {
  const rows = comparableRows(usage).filter((r) => r.lane === 'slow')
  const [a, b] = rows.slice(-2)
  if (!a || !b) return null
  const sum = (r: AiUsageRow) => (r.backlog!.second as number) + (r.backlog!.equiv as number)
  return { at: b.at, done: Number(b.done?.second || 0) + Number(b.done?.differ || 0), net: sum(b) - sum(a) }
}
