import { describe, expect, it } from 'vitest'
import { bjTime, buildAiUsage, niceTicks } from '../src/lib/aiUsage'
import type { AiUsageRow } from '../src/lib/types'

const rows: AiUsageRow[] = [
  { at: '2026-12-11T08:00:00Z', done: { review: 10, second: 1 }, calls: { step: 10, free: 4 }, used: 100, total: 1000, cost: 3 },
  { at: '2026-12-11T06:00:00Z', done: { review: 10 }, errors: 1 },
  { at: '2026-12-11T10:00:00Z', done: { review: 8, hunt: 10 }, calls: { step: 40, free: 50 }, used: 120, total: 1000, cost: 20 },
]

describe('buildAiUsage', () => {
  it('sums progress over all rounds and reads the latest bill', () => {
    const m = buildAiUsage(rows)
    expect(m.rounds).toBe(3)
    expect(m.since).toBe('2026-12-11T06:00:00Z')
    expect(m.done).toEqual({ review: 28, second: 1, hunt: 10 })
    expect(m.doneTotal).toBe(39)
    expect(m.calls).toEqual({ step: 50, free: 54 })
    expect(m.errors).toBe(1)
    expect(m.used).toBe(120)
    expect(m.remaining).toBe(880)
  })

  it('estimates burn rate from billed rounds only', () => {
    const m = buildAiUsage(rows)
    expect(m.points).toHaveLength(2)
    expect(m.perHour).toBeCloseTo(10) // 20 元 / 2 小时
    expect(m.daysLeft).toBeCloseTo(880 / 10 / 24)
  })

  it('handles empty and bill-less data', () => {
    const m = buildAiUsage(null)
    expect(m.rounds).toBe(0)
    expect(m.used).toBeNull()
    expect(m.daysLeft).toBeNull()
    expect(buildAiUsage([{ at: '2026-12-11T06:00:00Z' }]).perHour).toBeNull()
  })
})

describe('helpers', () => {
  it('formats Beijing time', () => {
    expect(bjTime('2026-12-11T17:08:25Z')).toBe('12-12 01:08')
  })
  it('makes ticks that cover the max', () => {
    const t = niceTicks(171.4)
    expect(t[0]).toBe(0)
    expect(t[t.length - 1]).toBeGreaterThanOrEqual(171.4)
    expect(t.length).toBeLessThanOrEqual(6)
  })
})
