import type { AiUsageRow } from './types'

/** 巡检里的几类活，按流程先后排；名字和 tools/ai_desk.py 的 kind 一致。 */
export const SWEEP_KINDS = [
  { key: 'review', label: '审核形式化', hint: '冻结或标为有争议' },
  { key: 'appeal', label: '复审申诉', hint: '提交者不服的再看一次' },
  { key: 'cover', label: '补清点覆盖率', hint: '早期形式化补清点' },
  { key: 'hunt', label: '反例第二版', hint: '找到反例的接着写第二版' },
  { key: 'second', label: '第二版证明', hint: '独立第二份证明与等价' },
  { key: 'judge', label: '定性', hint: '判定问题性质' },
] as const

export interface SweepPoint {
  at: number
  used: number
  cost: number
  row: AiUsageRow
}

export interface AiUsageModel {
  rows: AiUsageRow[]
  /** 有账单数字的轮次，按时间排。 */
  points: SweepPoint[]
  used: number | null
  total: number | null
  remaining: number | null
  currency: string
  /** 最近 24 小时（不足就用全部记录）的平均速度，元/小时。 */
  perHour: number | null
  /** 按 perHour 不停地跑，剩余额度还能撑几天。 */
  daysLeft: number | null
  /** 每类活累计做成几件。 */
  done: Record<string, number>
  doneTotal: number
  rounds: number
  calls: Record<string, number>
  errors: number
  since: string | null
  last: string | null
}

const isNum = (v: unknown): v is number => typeof v === 'number' && Number.isFinite(v)

export function buildAiUsage(raw: AiUsageRow[] | null | undefined): AiUsageModel {
  const rows = (raw || []).filter((r) => r && r.at).slice().sort((a, b) => a.at.localeCompare(b.at))
  const points: SweepPoint[] = rows
    .filter((r) => isNum(r.used))
    .map((r) => ({ at: Date.parse(r.at), used: r.used as number, cost: isNum(r.cost) ? r.cost : 0, row: r }))
    .filter((p) => Number.isFinite(p.at))

  const lastBill = [...rows].reverse().find((r) => isNum(r.used))
  const used = lastBill ? (lastBill.used as number) : null
  const total = lastBill && isNum(lastBill.total) ? lastBill.total : null
  const remaining = used != null && total != null ? Math.max(0, total - used) : null

  let perHour: number | null = null
  if (points.length >= 2) {
    const end = points[points.length - 1]
    const from = points.find((p) => p.at >= end.at - 24 * 3600e3) || points[0]
    const start = from === end ? points[0] : from
    const hours = (end.at - start.at) / 3600e3
    if (hours > 0 && end.used >= start.used) perHour = (end.used - start.used) / hours
  }
  const daysLeft = remaining != null && perHour ? remaining / perHour / 24 : null

  const done: Record<string, number> = {}
  const calls: Record<string, number> = {}
  let errors = 0
  for (const r of rows) {
    for (const [k, v] of Object.entries(r.done || {})) if (isNum(v)) done[k] = (done[k] || 0) + v
    for (const [k, v] of Object.entries(r.calls || {})) if (isNum(v)) calls[k] = (calls[k] || 0) + v
    if (isNum(r.errors)) errors += r.errors
  }

  return {
    rows,
    points,
    used,
    total,
    remaining,
    currency: lastBill?.currency || 'CNY',
    perHour,
    daysLeft,
    done,
    doneTotal: Object.values(done).reduce((a, b) => a + b, 0),
    rounds: rows.length,
    calls,
    errors,
    since: rows[0]?.at || null,
    last: rows[rows.length - 1]?.at || null,
  }
}

/** 北京时间的「12-11 17:08」。 */
export function bjTime(iso: string | number): string {
  const d = new Date(iso)
  if (Number.isNaN(d.getTime())) return '—'
  const p = new Intl.DateTimeFormat('zh-CN', {
    timeZone: 'Asia/Shanghai', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hour12: false,
  }).formatToParts(d)
  const g = (t: string) => p.find((x) => x.type === t)?.value || ''
  return `${g('month')}-${g('day')} ${g('hour')}:${g('minute')}`
}

/** 纵轴刻度：0 到 max 之间 3–5 条整齐的线。 */
export function niceTicks(max: number): number[] {
  if (!(max > 0)) return [0]
  const raw = max / 4
  const mag = 10 ** Math.floor(Math.log10(raw))
  const step = [1, 2, 2.5, 5, 10].map((m) => m * mag).find((s) => s >= raw) || raw
  const out: number[] = []
  for (let v = 0; v <= max + 1e-9; v += step) out.push(+v.toFixed(6))
  if (out[out.length - 1] < max) out.push(+(out[out.length - 1] + step).toFixed(6))
  return out
}
