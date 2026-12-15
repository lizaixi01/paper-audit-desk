import type { Claim, LeanClaim, Task } from './types'
import { poolState } from './stats'
import { str } from './format'

export const isDoing = (claims: Record<string, Claim>, id: string): boolean => {
  const s = claims[id]?.status
  return s === 'claimed' || s === 'check'
}

export const isOpen = (claims: Record<string, Claim>, id: string): boolean => {
  const c = claims[id]
  return !c || c.status === 'check' || (c.status === 'done' && (c.leads || []).length > 0)
}

export type TagTone = 'vermilion' | 'amber' | 'mineral' | 'neutral' | 'spot'

export interface Tag {
  label: string
  tone: TagTone
}

export function statusTag(claims: Record<string, Claim>, id: string): Tag {
  const c = claims[id]
  // 旧档案只有领取记录，无法据此推断整篇归属或接力资格。
  if (!c) return { label: '暂无领取记录', tone: 'neutral' }
  if (c.status === 'claimed') return { label: '@' + str(c.user) + ' 在做', tone: 'amber' }
  if (c.status === 'check') return { label: '待交叉复核', tone: 'amber' }
  if (c.status === 'done' && (c.leads || []).length) {
    return { label: (c.leads || []).length + ' 条历史线索待形式化', tone: 'amber' }
  }
  return { label: '已审完', tone: 'neutral' }
}

/**
 * 论文详情的状态标签：先按 stats.poolState（和首页、赏金榜同一口径）判断，再用领取记录补细节。
 * 已有归属 = 整篇交过、但还没有命题过审（含等审和审核没通过被搁着的），不说「在做」。
 */
export function paperTag(task: Task | undefined, claims: Record<string, Claim>, audited: Set<string>,
                         ownedUnreviewed: ReadonlyMap<string, string>, id: string): Tag {
  const owner = ownedUnreviewed.get(id)
  if (audited.has(id)) return { label: '已审', tone: 'mineral' }
  if (claims[id]?.status === 'claimed') return statusTag(claims, id)
  if (owner) return { label: '已有归属 · @' + str(owner) + '，还没有命题过审', tone: 'neutral' }
  if (task && poolState(task, claims, audited, ownedUnreviewed) === 'open') return { label: '可领取', tone: 'spot' }
  return statusTag(claims, id)
}

export const own = (a?: { user?: string }, b?: { user?: string }): boolean =>
  str(a?.user).toLowerCase() === str(b?.user).toLowerCase()

/**
 * 这条命题在「Lean 确认」上走到哪一步，后端算好的代码（tools/ci.py claim_view 的 step）：
 * '' 还不是 Lean 确认；done 已公示；gate_review / reported / corrected / gate_failed / gate_wait 是确认了但没公示的原因。
 * 列表索引 lean_index.json 里 view 直接就是这个代码；lean.json / lean_list.json 里 view 是一个对象，代码在 view.step。
 * 这里只读，不自己推导：数据没带这个字段（旧格式）返回 undefined，页面显示「数据更新中」。
 */
export function viewStep(c: LeanClaim): string | undefined {
  const v = c.view
  if (typeof v === 'string') return v
  return typeof v?.step === 'string' ? v.step : undefined
}

/** Lean 确认有问题（已公示）。 */
export const isLeanDone = (c: LeanClaim): boolean => viewStep(c) === 'done'

/** 数据还是旧格式（后端还没写 view）时显示这个，不拿旧字段猜。 */
export const STALE_TAG: Tag = { label: '数据更新中', tone: 'neutral' }

/** 命题原始状态的显示文字（不是 Lean 确认时用）。 */
export const LEAN_STATUS: Record<string, Tag> = {
  pending: { label: '待复核', tone: 'neutral' },
  disputed: { label: '有争议', tone: 'amber' },
  frozen: { label: '已冻结 · 可证明或证伪', tone: 'amber' },
  proved: { label: 'Lean 证明成立', tone: 'mineral' },
  refuted: { label: 'Lean 证伪 · 待第二版等价', tone: 'amber' },
  retired: { label: '已作废', tone: 'neutral' },
  second: { label: '审计台 AI 第二版 · 只用来证等价', tone: 'neutral' },
}
