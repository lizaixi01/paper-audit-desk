import { describe, expect, it } from 'vitest'
import { paperTag, statusTag } from '../src/lib/desk'
import { matrixGroups } from '../src/lib/matrix'
import { bountyEntries } from '../src/lib/bounty'
import { auditedPapers, confirmedPapers, overviewSets, participants, poolStats, problemStages, reviewedClaims } from '../src/lib/stats'
import type { Overview } from '../src/lib/types'
import type { Claim, LeanClaim, LeanData, Task } from '../src/lib/types'

const task = (id: string, topic = 'nt', extra: Partial<Task> = {}): Task => ({ id, topic, title: id, ...extra })
const lc = (id: string, paper: string, status: string, extra: Partial<LeanClaim> = {}): LeanClaim => ({
  id, form: 'F' + paper, paper, status, user: 'alice', ...extra,
})

// p1：有冻结命题，也有确认的问题；p2：只有待审核；p3：只有审计台 AI 的第二版
const lean: LeanData = {
  forms: {},
  claims: {
    a: lc('a', 'p1', 'frozen'),
    b: lc('b', 'p1', 'refuted', {
      equiv: [{ other: 's' }],
      judge: { passed: true, publish_at: '2000-01-01T00:00:00Z' },
      view: { equiv: true, confirmed: true, public: true, step: 'done' },
    } as Partial<LeanClaim>),
    s: lc('s', 'p1', 'second', { user: 'desk-ai' }),
    c: lc('c', 'p2', 'pending'),
    d: lc('d', 'p3', 'second', { user: 'desk-ai' }),
  },
}

const claims: Record<string, Claim> = {
  p2: { status: 'claimed', user: 'Bob' },
  p4: { status: 'done' },
  p5: { status: 'done', leads: [{} as never] },
  p6: { status: 'check' },
}

const tasks = [task('p1'), task('p2'), task('p3', 'graph'), task('p4'), task('p5'), task('p6'), task('p7', 'graph', { skip_reports: true })]

// 首页读的 overview.json：p1 已公示，p6 等关卡；p9 是早期结果（不在审计池里）。stages / problems 是后端算好的。
const ov: Overview = {
  audited: ['p1'], found: [{ paper: 'p1', stage: 'published' }, { paper: 'p6', stage: 'pending' }], misprints: 2,
  schema: 2, stages: { published: 2, pending: 1, early: 1, total: 3 }, problems: ['p1', 'p6', 'p9'],
}
const sets = overviewSets(ov)

describe('stats 口径', () => {
  it('交完形式化释放领取后仍有归属，不进入可领取分组和赏金榜', () => {
    const rows = [task('pending'), task('fresh'), task('p1')]
    const active = overviewSets({ ...ov, owned_unreviewed: { pending: 'alice' } })
    const counts = poolStats(rows, {}, active)
    // 已有归属不是「在做」：归入其他，也不进在做的人（参与者口径不变）
    expect(counts).toMatchObject({ audited: 1, doing: 0, open: 1, other: 1 })
    expect(counts.doingUsers.nt).toBeUndefined()
    expect(matrixGroups(rows, {}, active.audited, [], active.ownedUnreviewed).status[2].indices).toEqual([1])
    const tag = (id: string) => paperTag(rows.find(r => r.id === id), {}, active.audited, active.ownedUnreviewed, id).label
    expect(tag('fresh')).toBe('可领取')
    expect(tag('pending')).toContain('已有归属')
    expect(tag('pending')).not.toContain('在做')
    expect(tag('p1')).toBe('已审')
    expect(bountyEntries(rows, {}, active.audited, active.ownedUnreviewed).map(r => r.id)).toEqual(['fresh'])
  })

  it('档案里的空记录、线索和交叉复核不能单独证明整篇可领', () => {
    for (const id of ['p1', 'p5', 'p6']) expect(statusTag(claims, id).label).not.toContain('可领取')
    expect(statusTag(claims, 'p2').label).toContain('Bob')
  })

  it('已审只认通过审核的人写命题，第二版不算', () => {
    expect(reviewedClaims(lean).map((c) => c.id).sort()).toEqual(['a', 'b'])
    expect([...auditedPapers(lean)]).toEqual(['p1'])
  })

  it('有跳过记录的论文不列入可领取和赏金榜，空数组照常开放', () => {
    const rows = [
      task('a', 'nt', { skip_reports: [{ user: 'alice', issue: 42, form: 'A42' }] }),
      task('b', 'nt', { skip_reports: [] }),
    ]
    expect(poolStats(rows, {}, sets).byTopic.nt).toMatchObject({ open: 1, other: 1 })
    expect(bountyEntries(rows, {}).map(entry => entry.id)).toEqual(['b'])
  })

  it('确认有问题只读后端算好的进展（step 是 done），不看别的字段', () => {
    expect([...confirmedPapers(lean)]).toEqual(['p1'])
    const withdrawn = { ...lean, claims: { ...lean.claims, b: { ...lean.claims!.b, view: { equiv: true, confirmed: true, public: false, step: 'reported' } } } }
    expect(confirmedPapers(withdrawn as LeanData).size).toBe(0)
    // 旧数据没有 view：即使 judge.passed 也不算，等后端写了再显示
    const stale = { ...lean, claims: { ...lean.claims, b: { ...lean.claims!.b, view: undefined } } }
    expect(confirmedPapers(stale as LeanData).size).toBe(0)
  })

  it('审计池四种状态互斥，加起来等于总数', () => {
    const s = poolStats(tasks, claims, sets)
    expect(s).toMatchObject({ total: 7, audited: 1, doing: 1, open: 3, other: 2, problems: 2 })
    expect(s.audited + s.doing + s.open + s.other).toBe(s.total)
    expect(s.byTopic.nt).toMatchObject({ total: 5, audited: 1, doing: 1, open: 2, other: 1 })
    expect(s.byTopic.graph).toMatchObject({ total: 2, open: 1, other: 1 })
    expect(s.doingUsers.nt).toEqual(['Bob'])
  })

  it('赏金榜和「可领取」是同一批论文', () => {
    const open = poolStats(tasks, claims, sets).open
    expect(bountyEntries(tasks, claims, auditedPapers(lean))).toHaveLength(open)
    expect(bountyEntries(tasks, claims, auditedPapers(lean)).map((r) => r.id).sort()).toEqual(['p3', 'p5', 'p6'])
  })

  it('找到问题的阶段数原样读后端的 stages，不从 found 重推', () => {
    expect(problemStages(ov)).toEqual({ published: 2, pending: 1, early: 1, total: 3 })
    // found 和 stages 对不上时以 stages 为准（规则在后端）
    expect(problemStages({ ...ov, found: [] })).toEqual({ published: 2, pending: 1, early: 1, total: 3 })
    expect([...overviewSets(ov).problems].sort()).toEqual(['p1', 'p6', 'p9'])
  })

  it('旧格式数据（没有 stages / problems）不猜：阶段数未知，问题论文为空', () => {
    const old: Overview = { audited: ['p1'], found: ov.found }
    expect(problemStages(old)).toBeUndefined()
    expect(problemStages(null)).toBeUndefined()
    expect(overviewSets(old).problems.size).toBe(0)
  })


  it('参与者：有分的人加正在领题的人，0 分不算', () => {
    const board = [{ user: 'alice', points: 10 }, { user: 'carol', points: 0 }, { user: 'BOB', points: 3 }]
    expect(participants(board, claims)).toBe(2)
  })
})
