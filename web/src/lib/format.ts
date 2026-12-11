import type { Claim, Num } from './types'

export const num = (v: Num): number => {
  const n = typeof v === 'number' ? v : Number(v)
  return Number.isFinite(n) ? n : 0
}

export const bool = (v: unknown): boolean =>
  v === true || v === 'True' || v === 'true' || v === 1 || v === '1'

export const str = (v: unknown): string => (v == null ? '' : String(v))

export const term = (v: unknown): string =>
  str(v).trim().toLowerCase().replace(/^@/, '')

export const fmtDate = (iso?: string | null): string => {
  if (!iso) return '—'
  const t = Date.parse(iso)
  if (!Number.isFinite(t)) return '—'
  return new Date(t).toISOString().slice(0, 10)
}

export const fmtInt = (v: Num): string => num(v).toLocaleString('en-US')

/** 相对时间：刚刚 / N 分钟前 / N 小时前 / N 天前；超过 30 天回落到日期。 */
export const relTime = (iso?: string | null, now: number = Date.now()): string => {
  if (!iso) return '—'
  const t = Date.parse(iso)
  if (!Number.isFinite(t)) return '—'
  const diff = now - t
  if (diff < 60_000) return '刚刚'
  if (diff < 3_600_000) return Math.floor(diff / 60_000) + ' 分钟前'
  if (diff < 86_400_000) return Math.floor(diff / 3_600_000) + ' 小时前'
  const days = Math.floor(diff / 86_400_000)
  if (days <= 30) return days + ' 天前'
  return fmtDate(iso)
}

export const bountyOf = (citations: Num): number => {
  const c = num(citations)
  return c >= 100 ? 3 : c >= 50 ? 2 : 1
}

/** 0 有实质性历史线索 · 1 有其他线索 · 2 没有（与 tools/ci.py 的 lead_rank 一致） */
export const leadRank = (claim?: Claim): number => {
  const leads = claim?.leads ?? []
  if (leads.some((l) => str(l.severity) === '实质性')) return 0
  return leads.length ? 1 : 2
}

export const pct = (n: number, total: number, digits = 1): string =>
  total > 0 ? ((100 * n) / total).toFixed(digits) + '%' : '0%'
