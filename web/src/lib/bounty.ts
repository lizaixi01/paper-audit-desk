import type { Claim, Direction, Task } from './types'
import { bool, bountyOf, leadRank, num, str } from './format'
import { isOpen, type Tag } from './desk'

export interface BountyEntry {
  task: Task
  id: string
  title: string
  citations: number
  /** 醒目标签（知名作者、里程碑）；没有时为空串。不参与排序。 */
  spotlight: string
  tail: Tag
}

/**
 * 行尾状态：历史线索优先于赏金、待交叉复核与可领取。
 * 顺序与 tools/ci.py 的线索优先口径一致（实质性线索 > 其他线索 > 无线索）。
 */
export function bountyTail(claim: Claim | undefined, citations: number): Tag {
  const leads = claim?.leads || []
  if (leads.length) return { label: `历史线索 ${leads.length} 条`, tone: 'vermilion' }
  const bounty = bountyOf(citations)
  if (bounty > 1) return { label: `赏金 ×${bounty}`, tone: 'amber' }
  if (claim?.status === 'check') return { label: '待交叉复核', tone: 'amber' }
  return { label: '可领取', tone: 'mineral' }
}

/** 按 task.topic 从 directions 取方向名；找不到时返回空串，调用方自行省略。 */
export function directionName(directions: Direction[], topic?: string): string {
  const hit = directions.find((d) => d.id === topic)
  return str(hit?.name)
}

/**
 * 赏金榜候选集：待领（isOpen）且未标记 skip_reports。
 * 排序：leadRank 升序（有实质性线索的在最前），同级按引用数降序。
 * 数据有 2000+ 条，调用方必须 useMemo 包住。
 */
export function bountyEntries(tasks: Task[], claims: Record<string, Claim>): BountyEntry[] {
  const out: BountyEntry[] = []
  for (const task of tasks) {
    if (!isOpen(claims, task.id) || bool(task.skip_reports)) continue
    const citations = num(task.citations)
    out.push({
      task,
      id: task.id,
      title: str(task.title),
      citations,
      spotlight: str(task.spotlight),
      tail: bountyTail(claims[task.id], citations),
    })
  }
  return out.sort((a, b) => leadRank(claims[a.id]) - leadRank(claims[b.id]) || b.citations - a.citations)
}
