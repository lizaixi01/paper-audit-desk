import { describe, expect, it } from 'vitest'
import {
  BULLETIN_OFF, BULLETIN_SEEN, bulletinDue, bulletinMuted, hunters, markBulletinSeen, problemRows,
  latestActivity, setBulletinMuted, weeklyTop,
} from '../src/lib/bulletin'
import type { ActivityData, Finding, LeanCredit, Overview, Task } from '../src/lib/types'

const tasks: Task[] = [
  { id: 'tao', title: '陶的论文', citations: 1011, spotlight: '陶哲轩' },
  { id: 'mile', title: '里程碑论文', citations: 17078, spotlight: '里程碑 · 压缩感知' },
  { id: 'plain', title: '普通论文', citations: 99999 },
  { id: 'blank', title: '空标签', citations: 5, spotlight: '  ' },
]

const credit = (user: string, paper: string, kind: string, points: number, source = 'desk'): LeanCredit =>
  ({ user, paper, kind, points, source })

describe('hunters 赏金猎人', () => {
  it('只收带标签的论文，一人一篇合成一行，按分数降序', () => {
    const rows = hunters([
      credit('amy', 'tao', 'audit', 67),
      credit('amy', 'tao', 'main', 100.4),
      credit('bob', 'mile', 'problem_misprint', 218),
      credit('cat', 'plain', 'audit', 999),
      credit('cat', 'blank', 'audit', 999),
    ], tasks)
    expect(rows.map((r) => [r.user, r.paper, r.points])).toEqual([['bob', 'mile', 218], ['amy', 'tao', 167.4]])
    expect(rows[1].kinds).toEqual(['审计贡献', '证出主定理'])
    expect(rows[0].spotlight).toBe('里程碑 · 压缩感知')
  })

  it('基础分不写成「找到问题」', () => {
    const [row] = hunters([credit('bob', 'mile', 'problem_misprint', 218)], tasks)
    expect(row.kinds).toEqual(['笔误、轻微或待定性（基础分）'])
  })

  it('不算 AI4math 的历史分、审计台 AI、0 分，也不算复核和指出形式化写错', () => {
    expect(hunters([
      credit('amy', 'tao', 'audit', 5, 'AI4math'),
      credit('desk-ai', 'tao', 'audit', 50),
      credit('bob', 'tao', 'audit', 0),
      credit('cat', 'tao', 'peer', 40),
      credit('cat', 'tao', 'correct', 300),
    ], tasks)).toEqual([])
  })

  it('同一个人大小写不同算一个人；limit 截断', () => {
    const rows = hunters([
      credit('Amy', 'tao', 'audit', 10), credit('amy', 'tao', 'main', 10),
      credit('bob', 'tao', 'audit', 5), credit('cat', 'mile', 'audit', 1),
    ], tasks, 2)
    expect(rows.map((r) => [r.user, r.points])).toEqual([['Amy', 20], ['bob', 5]])
  })

  it('没数据时是空数组', () => {
    expect(hunters(null, null)).toEqual([])
  })
})

describe('weeklyTop 得分王', () => {
  // 2026-12-15 周二 12:00（北京时间）
  const tuesday = Date.UTC(2026, 11, 15, 4)
  const activity: ActivityData = {
    users: {
      amy: { '2026-12-13': 900, '2026-12-14': 100, '2026-12-15': 20.4 },
      bob: { '2026-12-14': 300 },
      cat: { '2026-12-13': 50 },
      'desk-ai': { '2026-12-15': 9999 },
    },
  }

  it('从北京时间周一算起，上周日的分不算', () => {
    const top = weeklyTop(activity, tuesday)
    expect(top).toEqual({
      label: '本周', from: '2026-12-14', to: '2026-12-15',
      rows: [{ user: 'bob', points: 300 }, { user: 'amy', points: 120.4 }],
    })
  })

  it('取较新的整份记录，不把公告缓存和个人页分数相加', () => {
    const old = { updated: '2026-12-15 09:20', users: { amy: { '2026-12-14': 500 } } }
    const fresh = { ...activity, updated: '2026-12-15 09:21' }
    expect(weeklyTop(latestActivity(old, fresh), tuesday)?.rows[0]).toEqual({ user: 'bob', points: 300 })
    expect(latestActivity(fresh, old)).toBe(fresh)
    expect(latestActivity(fresh, undefined)).toBe(fresh)
    expect(latestActivity(old, { updated: '2026-12-15 09:25' })).toBe(old)
  })

  it('同分按账号排序，周日和明天都不会多算', () => {
    const scores = { users: {
      zoe: { '2026-12-14': 12, '2026-12-16': 40 },
      amy: { '2026-12-13': 200, '2026-12-15': 12 },
    } }
    expect(weeklyTop(scores, tuesday)?.rows).toEqual([{ user: 'amy', points: 12 }, { user: 'zoe', points: 12 }])
  })

  it('北京时间周一凌晨（UTC 还是周日）算新的一周；本周没人得分退回上周', () => {
    const mondayEarly = Date.UTC(2026, 11, 20, 17) // 北京时间 12-21 周一 01:00
    const top = weeklyTop(activity, mondayEarly)
    expect(top?.label).toBe('上周')
    expect([top?.from, top?.to]).toEqual(['2026-12-14', '2026-12-20'])
    expect(top?.rows[0]).toEqual({ user: 'bob', points: 300 })
  })

  it('limit 截断；两周都没分返回 null', () => {
    expect(weeklyTop(activity, tuesday, 1)?.rows).toHaveLength(1)
    expect(weeklyTop(activity, Date.UTC(2027, 5, 1))).toBeNull()
    expect(weeklyTop(null, tuesday)).toBeNull()
  })
})

describe('problemRows 实质性问题', () => {
  const overview: Overview = {
    found: [{ paper: 'p-pending', stage: 'pending' }, { paper: 'p-old', stage: 'published' }, { paper: 'p-new', stage: 'publishing' }],
    // 后端算好的：早期结果论文和各阶段篇数。
    sections: { early: ['p-early'] },
    stages: { published: 3, pending: 1, early: 1, total: 4 },
  }
  const findings: Finding[] = [
    { paper: 'p-old', sev: '笔误', title: 'Example 1', source: 'desk', at: '2026-12-10T00:00:00Z' },
    { paper: 'p-old', sev: '实质性', title: 'Theorem 2', source: 'desk', ref: 'A1.claim_2', at: '2026-12-11T00:00:00Z' },
    { paper: 'p-new', sev: '实质性', title: 'Lemma 3', source: 'desk', ref: 'A2.claim_3', at: '2026-12-12T00:00:00Z' },
    { paper: 'p-early', sev: '实质性', title: '主定理算错', paper_title: '早期论文', source: 'ai4math' },
    { paper: 'p-misprint', sev: '笔误', title: 'Fact 1', source: 'desk' },
  ]
  const credits: LeanCredit[] = [
    { ...credit('amy', 'p-old', 'problem', 24), ref: 'A1.claim_2' },
    { ...credit('fay', 'p-old', 'problem', 6), ref: 'A1.claim_2' }, // 原形式化者的 20%
    { ...credit('zed', 'p-old', 'problem_misprint', 5), ref: 'A9.claim_1' },
    { ...credit('zed', 'p-new', 'problem_misprint', 5), ref: 'A9.claim_7' },
    { ...credit('kim', 'p-new', 'problem', 30), ref: 'A2.claim_99' }, // 同一篇的另一条命题
    credit('bob', 'p-pending', 'problem_misprint', 14),
    credit('lee', 'p-early', 'refute', 20, 'AI4math'),
    credit('eve', 'p-early', 'refute', 20),
  ]
  const pool: Task[] = [{ id: 'p-old', title: '旧论文' }, { id: 'p-new', title: '新论文' }, { id: 'p-pending', title: '待复核论文' }]
  const rows = problemRows(overview, findings, credits, pool)

  it('和后端 stages.total 是同一批论文：found 加 sections.early，不含只有笔误的', () => {
    expect(rows.map((r) => r.paper).sort()).toEqual(['p-early', 'p-new', 'p-old', 'p-pending'])
    expect(rows).toHaveLength(Number(overview.stages?.total))
  })

  it('已公示（新的在前，旧的 publishing 也算）→ 等 AI 复核 → 早期结果', () => {
    expect(rows.map((r) => [r.paper, r.stage])).toEqual([
      ['p-new', 'published'], ['p-old', 'published'], ['p-pending', 'pending'], ['p-early', 'early'],
    ])
  })

  it('标题和结论名：用实质性那条，不用同一篇的笔误', () => {
    const old = rows.find((r) => r.paper === 'p-old')
    expect([old?.title, old?.label]).toEqual(['旧论文', 'Theorem 2'])
    expect(rows.find((r) => r.paper === 'p-early')?.title).toBe('早期论文')
    expect(rows.find((r) => r.paper === 'p-pending')?.label).toBe('')
  })

  it('归属：只认 ref 对得上这条结论的「找到问题」分，80/20 里只列找到的人', () => {
    expect(rows.find((r) => r.paper === 'p-old')?.users).toEqual(['amy'])
  })

  it('归属：同一篇上别的命题的分（笔误基础分、另一条实质性）不算，对不上就不列人', () => {
    expect(rows.find((r) => r.paper === 'p-new')?.users).toEqual([])
    expect(rows.find((r) => r.paper === 'p-pending')?.users).toEqual([])
  })

  it('归属：早期结果只认 AI4math 流水线的 refute 分', () => {
    expect(rows.find((r) => r.paper === 'p-early')?.users).toEqual(['lee'])
  })

  it('没数据时是空数组', () => {
    expect(problemRows(null, null, null, null)).toEqual([])
  })
})

describe('不再提醒', () => {
  const store = () => {
    const map = new Map<string, string>()
    return {
      getItem: (k: string) => map.get(k) ?? null,
      setItem: (k: string, v: string) => { map.set(k, v) },
      removeItem: (k: string) => { map.delete(k) },
    }
  }

  it('第一次进站要弹；弹过后这次访问不再弹', () => {
    const local = store()
    const session = store()
    expect(bulletinDue(local, session)).toBe(true)
    markBulletinSeen(session)
    expect(session.getItem(BULLETIN_SEEN)).toBe('1')
    expect(bulletinDue(local, session)).toBe(false)
    expect(bulletinDue(local, store())).toBe(true) // 新的一次访问
  })

  it('勾了不再提醒，换一次访问也不弹；取消勾选后恢复', () => {
    const local = store()
    setBulletinMuted(true, local)
    expect(local.getItem(BULLETIN_OFF)).toBe('1')
    expect(bulletinMuted(local)).toBe(true)
    expect(bulletinDue(local, store())).toBe(false)
    setBulletinMuted(false, local)
    expect(bulletinDue(local, store())).toBe(true)
  })

  it('存储被禁用时不报错，也不自动弹（记不住「不再提醒」）', () => {
    const broken = {
      getItem: () => { throw new Error('denied') },
      setItem: () => { throw new Error('denied') },
      removeItem: () => { throw new Error('denied') },
    }
    expect(bulletinDue(broken, broken)).toBe(false)
    expect(() => { markBulletinSeen(broken); setBulletinMuted(true, broken) }).not.toThrow()
    expect(bulletinDue(undefined, undefined)).toBe(false)
    expect(bulletinDue(store(), broken)).toBe(false)
  })
})
