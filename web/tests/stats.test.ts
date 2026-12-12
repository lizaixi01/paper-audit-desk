import { describe, expect, it } from 'vitest'
import { bountyEntries } from '../src/lib/bounty'
import { auditedPapers, confirmedPapers, leanSets, overviewSets, participants, poolStats, reviewedClaims } from '../src/lib/stats'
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

describe('stats 口径', () => {
  it('已审只认通过审核的人写命题，第二版不算', () => {
    expect(reviewedClaims(lean).map((c) => c.id).sort()).toEqual(['a', 'b'])
    expect([...auditedPapers(lean)]).toEqual(['p1'])
  })

  it('确认有问题要过关卡并公示期满', () => {
    expect([...confirmedPapers(lean)]).toEqual(['p1'])
    const future = { ...lean, claims: { ...lean.claims, b: { ...lean.claims!.b, judge: { passed: true, publish_at: '2999-01-01T00:00:00Z' } } } }
    expect(confirmedPapers(future as LeanData).size).toBe(0)
  })

  it('审计池四种状态互斥，加起来等于总数', () => {
    const s = poolStats(tasks, claims, leanSets(lean))
    expect(s).toMatchObject({ total: 7, audited: 1, doing: 1, open: 3, other: 2, problems: 1 })
    expect(s.audited + s.doing + s.open + s.other).toBe(s.total)
    expect(s.byTopic.nt).toMatchObject({ total: 5, audited: 1, doing: 1, open: 2, other: 1 })
    expect(s.byTopic.graph).toMatchObject({ total: 2, open: 1, other: 1 })
    expect(s.doingUsers.nt).toEqual(['Bob'])
  })

  it('赏金榜和「可领取」是同一批论文', () => {
    const open = poolStats(tasks, claims, leanSets(lean)).open
    expect(bountyEntries(tasks, claims, auditedPapers(lean))).toHaveLength(open)
    expect(bountyEntries(tasks, claims, auditedPapers(lean)).map((r) => r.id).sort()).toEqual(['p3', 'p5', 'p6'])
  })

  it('overview.json 和 lean.json 两条路算出的一样', () => {
    const ov = { audited: [...auditedPapers(lean)], confirmed: [...confirmedPapers(lean)], statements: reviewedClaims(lean).length }
    expect(poolStats(tasks, claims, overviewSets(ov))).toEqual(poolStats(tasks, claims, leanSets(lean)))
  })

  it('参与者：有分的人加正在领题的人，0 分不算', () => {
    const board = [{ user: 'alice', points: 10 }, { user: 'carol', points: 0 }, { user: 'BOB', points: 3 }]
    expect(participants(board, claims)).toBe(2)
  })
})
