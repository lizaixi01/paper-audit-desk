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

/** arXiv 编号的各种写法 → 不带版本号的编号；看不出就返回 null。和 tools/desk.py 的 arxiv_id 一致。 */
export function arxivId(ref: string): string | null {
  let x = ref.trim().replace(/^(?:https?:\/\/)?(?:www\.)?arxiv\.org\/(?:abs|pdf)\//i, '')
  x = x.split(/[?#]/, 1)[0]
  x = x.replace(/^arxiv:\s*/i, '').replace(/\.pdf$/i, '').replace(/^\/+|\/+$/g, '')
  // 和 tools/ci.py norm_id 同一口径：小写、去版本号、去旧编号里的子类（math.NT/0207208 → math/0207208）。
  x = x.toLowerCase().replace(/v\d+$/, '').replace(/^([a-z-]+)\.[a-z]{2}\//, '$1/')
  return /^\d{4}\.\d{4,5}$/.test(x) || /^[a-z-]+\/\d{7}$/.test(x) ? x : null
}

/** DOI 的各种写法 → doi:<小写 DOI>；arXiv 自己的 DOI 换成 arXiv 编号；不是 DOI 返回 null。和 tools/desk.py 的 doi_id 一致。 */
export function doiId(ref: string): string | null {
  const m = /^(?:https?:\/\/(?:dx\.)?doi\.org\/|doi:\s*)?(10\.\d{4,9}\/[^\s"'<>`\\]+)$/i.exec(ref.trim())
  if (!m) return null
  let d = m[1].toLowerCase().replace(/[.,;/]+$/, '')
  const count = (c: string) => d.split(c).length - 1
  while (d.endsWith(')') && count('(') < count(')')) d = d.slice(0, -1).replace(/[.,;]+$/, '')
  const a = /^10\.48550\/arxiv\.(.+)$/.exec(d)
  return a ? arxivId(a[1]) : 'doi:' + d
}

/** 论文编号可直接从 arXiv 的摘要或 PDF 地址粘贴，版本号不参与匹配。DOI 和推荐框同一口径（doiId）。 */
export function paperQuery(input: string) {
  const value = term(input)
  const doi = doiId(value)
  if (doi) return doi
  const match = /^(?:arxiv:\s*|https?:\/\/(?:www\.)?arxiv\.org\/(?:abs|pdf)\/)?(\d{4}\.\d{4,5}|[a-z.-]+\/\d{7})(?:v\d+)?(?:\.pdf)?\/?(?:[?#].*)?$/.exec(value)
  // 和 ci.norm_id 一样，去掉旧编号里的子类（math.NT/0207208 → math/0207208）。
  return match?.[1].replace(/^([a-z-]+)\.[a-z]{2}\//, '$1/') ?? value
}

export const fmtDate = (iso?: string | null): string => {
  if (!iso) return '—'
  const t = Date.parse(iso)
  if (!Number.isFinite(t)) return '—'
  return new Date(t).toISOString().slice(0, 10)
}

/** 笔误或轻微问题（不影响主定理）：不算「找到问题」，问题页单列，积分按笔误那档。与 tools/lean_desk.py 的 stages() 一致。 */
export const isMinorSev = (sev: unknown): boolean => str(sev) === '笔误' || str(sev) === '轻微'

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

/** 知名度倍数上限（与 tools/ci.py 的 FAME_MAX 一致）。 */
export const FAME_MAX = 50

/** 里程碑论文的知名度倍数保底（与 tools/ci.py 的 LANDMARK_FAME 一致）。 */
export const LANDMARK_FAME = 20

/**
 * 知名度倍数（赏金）：√引用数 ÷ 3，最低 1、最高 50，保留一位小数；里程碑论文保底 20（高引按实际更高算）。
 * 与 tools/ci.py 的 fame 一致：100 次引用约 ×3.3，1000 次约 ×10.5，3600 次 ×20，10000 次 ×33.3，22500 次封顶 ×50。
 */
export const bountyOf = (citations: Num, landmark = false): number => {
  const c = Math.max(0, num(citations))
  const base = Math.min(FAME_MAX, Math.max(1, Math.round((Math.sqrt(c) / 3) * 10) / 10))
  return landmark ? Math.max(LANDMARK_FAME, base) : base
}

/** 待领池里标为里程碑的论文（spotlight 以「里程碑」开头）。 */
export const isLandmark = (spotlight: unknown): boolean => str(spotlight).startsWith('里程碑')

/** 审完一篇 + 证出主定理大约能拿的分（20 + 30）× 倍数，取整。 */
export const auditWorth = (mult: number): number => Math.round(50 * mult)

/** 0 有实质性历史线索 · 1 有其他线索 · 2 没有（与 tools/ci.py 的 lead_rank 一致） */
export const leadRank = (claim?: Claim): number => {
  const leads = claim?.leads ?? []
  if (leads.some((l) => str(l.severity) === '实质性')) return 0
  return leads.length ? 1 : 2
}

export const pct = (n: number, total: number, digits = 1): string =>
  total > 0 ? ((100 * n) / total).toFixed(digits) + '%' : '0%'

/** 方向编号的规范写法，和 tools/ci.py 的 TOPIC_ALIAS 一致：「序列与密码函数」并进了编码，旧链接 ?branch=seq、旧数据照样能用。 */
const TOPIC_ALIAS: Record<string, string> = { seq: 'code' }
export const topicId = (t?: string | null): string => {
  const s = String(t ?? '')
  return TOPIC_ALIAS[s] ?? s
}
