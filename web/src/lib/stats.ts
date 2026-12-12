import type { Claim, LeaderboardEntry, LeanClaim, LeanData, Overview, Task } from './types'
import { bool, num, str, term } from './format'
import { isLeanDone, isOpen } from './desk'

/**
 * 全站统计只从这里算，各页不要自己再数一遍。口径：
 * - 已审：至少一条人写的 Lean 命题审核通过（冻结、证明成立或证伪）的论文。
 * - 进行中：有人领着（claimed），还没有通过审核的 Lean。
 * - 可领取：desk.py 允许领（isOpen），没标「暂时没法形式化」，也还没有通过审核的 Lean。
 * - 其他：旧流程审过、还没有 Lean 的，或标了「暂时没法形式化」的。
 * - 确认有问题：isLeanDone（证伪、第二版等价、过关卡、公示满 7 天、无异议）。
 * 审计台 AI 写的第二版（status=second）只用来证等价，不算命题。
 * 首页和加入页不加载 lean.json：同一口径由 tools/lean_desk.py overview() 算好写进 overview.json，
 * 用 overviewSets 读；能拿到 lean.json 的页面用 leanSets。两边由测试和 smoke 对齐。
 */

export type PoolState = 'audited' | 'doing' | 'open' | 'other'

const REVIEWED = new Set(['frozen', 'proved', 'refuted'])

const humanClaims = (lean?: LeanData | null): LeanClaim[] =>
  Object.values(lean?.claims || {}).filter((c) => str(c.status) !== 'second')

/** 通过审核的 Lean 命题（冻结、证明成立、证伪）。 */
export const reviewedClaims = (lean?: LeanData | null): LeanClaim[] =>
  humanClaims(lean).filter((c) => REVIEWED.has(str(c.status)))

/** 已审论文：至少有一条通过审核的 Lean 命题。 */
export const auditedPapers = (lean?: LeanData | null): Set<string> =>
  new Set(reviewedClaims(lean).map((c) => c.paper))

/** Lean 确认有问题的命题。 */
export const confirmedClaims = (lean?: LeanData | null): LeanClaim[] =>
  humanClaims(lean).filter((c) => isLeanDone(c, lean))

export const confirmedPapers = (lean?: LeanData | null): Set<string> =>
  new Set(confirmedClaims(lean).map((c) => c.paper))

export interface PaperSets {
  audited: Set<string>
  confirmed: Set<string>
}

export const leanSets = (lean?: LeanData | null): PaperSets => ({ audited: auditedPapers(lean), confirmed: confirmedPapers(lean) })

export const overviewSets = (ov?: Overview | null): PaperSets => ({
  audited: new Set((ov?.audited || []).map(String)),
  confirmed: new Set((ov?.confirmed || []).map(String)),
})

export function poolState(task: Task, claims: Record<string, Claim>, audited: Set<string>): PoolState {
  if (audited.has(task.id)) return 'audited'
  if (claims[task.id]?.status === 'claimed') return 'doing'
  if (isOpen(claims, task.id) && !bool(task.skip_reports)) return 'open'
  return 'other'
}

export interface PoolCounts {
  total: number
  audited: number
  doing: number
  open: number
  other: number
  /** 确认有问题的论文数（只数在审计池里的）。 */
  problems: number
}

const zero = (): PoolCounts => ({ total: 0, audited: 0, doing: 0, open: 0, other: 0, problems: 0 })

export interface PoolStats extends PoolCounts {
  byTopic: Record<string, PoolCounts>
  /** 按方向列出正在领题的人（去重、按名字排序）。 */
  doingUsers: Record<string, string[]>
}

export function poolStats(tasks: Task[], claims: Record<string, Claim>, sets: PaperSets): PoolStats {
  const { audited, confirmed: bad } = sets
  const all: PoolStats = { ...zero(), byTopic: {}, doingUsers: {} }
  for (const task of tasks) {
    const topic = str(task.topic)
    const row = (all.byTopic[topic] ||= zero())
    const state = poolState(task, claims, audited)
    for (const r of [all, row]) {
      r.total += 1
      r[state] += 1
      if (bad.has(task.id)) r.problems += 1
    }
    const user = str(claims[task.id]?.user)
    if (state === 'doing' && user) {
      const list = (all.doingUsers[topic] ||= [])
      if (!list.some((u) => term(u) === term(user))) list.push(user)
    }
  }
  Object.values(all.doingUsers).forEach((list) => list.sort((a, b) => a.localeCompare(b)))
  return all
}

/** 参与者：有 Lean 分的人，加上正在领题的人。 */
export function participants(leaderboard: LeaderboardEntry[], claims: Record<string, Claim>): number {
  const users = new Set<string>()
  leaderboard.forEach((b) => { if (b.user && num(b.points) > 0) users.add(term(b.user)) })
  Object.values(claims).forEach((c) => { if (c.user && c.status === 'claimed') users.add(term(c.user)) })
  return users.size
}
