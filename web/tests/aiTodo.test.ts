import { describe, expect, it } from 'vitest'
import { bjTime, buildAiTodo } from '../src/lib/aiTodo'
import type { AiUsageRow, LeanData } from '../src/lib/types'

// 规则照搬 tools/ai_desk.py 的 todo()：每类一条该进、一条不该进。
const lean = {
  forms: {
    A1: { id: 'A1', paper: '2401.00001', user: 'alice', issue: 1 },
    A2: { id: 'A2', paper: '2401.00002', user: 'bob', issue: 2 },
    A3: { id: 'A3', paper: '2401.00003', user: 'carol', issue: 3, ai_review: { tries: 3 } },
    A4: { id: 'A4', paper: '2401.00004', user: 'dave', issue: 4, coverage: { results: [1] } },
    A5: { id: 'A5', paper: '2401.00005', user: 'erin', issue: 5, package: true, coverage: { results: [1] } },
    A1s1: { id: 'A1s1', paper: '2401.00001', user: 'desk-ai', second_of: 'A1.claim_1' },
  },
  claims: {
    // A1：已冻结、已证伪，没盲写第二版 → 找反例 0，第二版 1；没清点 → 补清点
    'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: '2401.00001', user: 'alice', status: 'refuted', reviews: [], equiv: [], result: { issue: 10 } },
    'A1.claim_2': { id: 'A1.claim_2', form: 'A1', paper: '2401.00001', user: 'alice', status: 'frozen', reviews: [] },
    // A5：审计包里证明成立 → 也要第二版，排在证伪的后面（即使更新）；A4.claim_5 是审计包之前的证明 → 不要
    'A5.claim_1': { id: 'A5.claim_1', form: 'A5', paper: '2401.00005', user: 'erin', status: 'proved', reviews: [], equiv: [], result: { issue: 20 } },
    'A4.claim_5': { id: 'A4.claim_5', form: 'A4', paper: '2401.00004', user: 'dave', status: 'proved', reviews: [], equiv: [], result: { issue: 21 } },
    // A2：待审、AI 没审过 → 审核
    'A2.claim_1': { id: 'A2.claim_1', form: 'A2', paper: '2401.00002', user: 'bob', status: 'pending', reviews: [] },
    // A3：待审但 AI 试满 → 放弃
    'A3.claim_1': { id: 'A3.claim_1', form: 'A3', paper: '2401.00003', user: 'carol', status: 'pending', reviews: [] },
    // A4：冻结，AI 判断成立 → 不再找；已清点 → 不补
    'A4.claim_1': { id: 'A4.claim_1', form: 'A4', paper: '2401.00004', user: 'dave', status: 'frozen', reviews: [], ai_hunt: { tries: 1, holds: true } },
    // A4.claim_3：冻结，没做完一轮 → 接着找；A4.claim_4：没做完已试满三轮 → 试满没做完
    'A4.claim_3': { id: 'A4.claim_3', form: 'A4', paper: '2401.00004', user: 'dave', status: 'frozen', reviews: [], ai_hunt: { tries: 1, holds: false } },
    'A4.claim_4': { id: 'A4.claim_4', form: 'A4', paper: '2401.00004', user: 'dave', status: 'frozen', reviews: [], ai_hunt: { tries: 3, holds: false } },
    // A4.claim_2：证伪 + 他人独立第二版等价 → 已确认，等定性
    'A4.claim_2': { id: 'A4.claim_2', form: 'A4', paper: '2401.00004', user: 'dave', status: 'refuted', reviews: [], equiv: [{ other: 'A1s1.claim_1' }] },
    'A1s1.claim_1': { id: 'A1s1.claim_1', form: 'A1s1', paper: '2401.00001', user: 'desk-ai', status: 'refuted', reviews: [], equiv: [{ other: 'A4.claim_2' }], checked: { user: 'x' } },
  },
} as unknown as LeanData

const usage: AiUsageRow[] = [
  { at: '2026-12-11T08:00:00Z', seconds: 600, cost: 2, limits: { review: 1, hunt: 1 } },
  { at: '2026-12-11T09:00:00Z', seconds: 1800, cost: 4, used: 100, total: 1000, limits: { review: 1, hunt: 1, second: 1 } },
]

describe('buildAiTodo', () => {
  const m = buildAiTodo(lean, usage)
  const by = Object.fromEntries(m.stages.map((s) => [s.key, s]))

  it('sorts work into the same queues as the sweep', () => {
    expect(by.review.items.map((x) => x.id)).toEqual(['A2'])
    expect(by.review.gaveUp).toBe(1)
    expect(by.hunt.items.map((x) => x.id).sort()).toEqual(['A1.claim_2', 'A4.claim_3'])
    expect(by.hunt.holds).toBe(1)
    expect(by.hunt.gaveUp).toBe(1)
    expect(by.second.items.map((x) => x.id)).toEqual(['A1.claim_1', 'A5.claim_1'])
    expect(by.judge.items.map((x) => x.id)).toEqual(['A4.claim_2'])
    expect(by.cover.items.map((x) => x.id)).toEqual(['A1'])
    expect(by.appeal.items).toHaveLength(0)
    expect(m.total).toBe(7)
  })

  it('estimates rounds, time and cost from the latest limits', () => {
    expect(by.review.limit).toBe(1)
    expect(by.cover.limit).toBe(10) // 没配就用默认
    expect(m.rounds).toBe(2)
    expect(m.minutesPerRound).toBe(20)
    expect(m.costPerRound).toBe(3)
    expect(m.remaining).toBe(900)
  })

  it('queues pending proposals in submission order', () => {
    const props = [
      { id: '2501.00002', status: 'pending', issue: 9 },
      { id: '2501.00001', status: 'pending', issue: 5, tries: 3 },
      { id: '2501.00003', status: 'pending', issue: 7 },
      { id: '2501.00004', status: 'accepted' },
    ]
    const p = buildAiTodo(lean, usage, props).stages.find((s) => s.key === 'screen')!
    expect(p.items.map((x) => x.id)).toEqual(['2501.00002', '2501.00003'])
    expect(p.gaveUp).toBe(1)
    expect(p.limit).toBe(30)
  })

  it('copes with no data', () => {
    const e = buildAiTodo(null, null)
    expect(e.total).toBe(0)
    expect(e.rounds).toBe(0)
    expect(e.minutesPerRound).toBeNull()
  })

  it('formats Beijing time', () => {
    expect(bjTime('2026-12-11T17:08:25Z')).toBe('12-12 01:08')
  })
})
