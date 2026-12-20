import { describe, expect, it } from 'vitest'
import { backlogBins, backlogPoints, drainRate, lastRound } from '../src/lib/aiProgress'
import { liveRound, type Job, type Run } from '../src/lib/aiLive'
import type { AiUsageRow } from '../src/lib/types'

const row = (at: string, second: number, equiv: number, more: Partial<AiUsageRow> = {}): AiUsageRow =>
  ({ at: `2026-12-16T${at}:00Z`, lane: 'slow', backlog: { second, equiv }, ...more })
const at = (t: string) => Date.parse(`2026-12-16T${t}:00Z`)

describe('backlog trend', () => {
  const usage = [row('03:10', 80, 100), { at: '2026-12-16T00:00:00Z' }, row('00:10', 100, 200), row('00:50', 90, 190, { lane: 'fast' })]

  it('keeps the last snapshot of each hour, carries it over gaps and leaves out hours before the first', () => {
    const bins = backlogBins(backlogPoints(usage), 6, at('03:30'))
    expect(bins.map((b) => [b.total, b.fresh])).toEqual([[280, true], [280, false], [280, false], [180, true]])
    expect(bins[3]).toMatchObject({ at: at('03:00'), write: 80, equiv: 100 })
  })

  it('starts a window that opens after the last snapshot from that snapshot', () => {
    expect(backlogBins(backlogPoints(usage), 2, at('06:30')).map((b) => b.total)).toEqual([180, 180])
    expect(backlogBins([], 24, at('06:30'))).toEqual([])
  })
})

describe('drain rate', () => {
  it('does not count a handoff to separate workers as progress', () => {
    const usage = [row('00:00', 1600, 100), row('02:00', 0, 85, { limits: { legacy: 0 } })]
    expect(lastRound(usage)).toBeNull()
    expect(drainRate(backlogPoints(usage), at('02:00'))).toBeNull()
    usage.push(row('03:00', 0, 82, { limits: { legacy: 0 } }))
    expect(lastRound(usage)?.net).toBe(-3)
  })
  it('uses the net change over the window, not the work done', () => {
    const d = drainRate(backlogPoints([row('00:00', 999, 999), row('02:00', 100, 200), row('08:00', 60, 120)]), at('08:30'))
    expect(d).toEqual({ perHour: 20, span: 6, hoursLeft: 9 })
  })
  it('gives no finish time while the backlog grows, is empty or has too little history', () => {
    expect(drainRate(backlogPoints([row('00:00', 10, 0), row('02:00', 30, 0)]), at('02:00'))).toEqual({ perHour: -10, span: 2, hoursLeft: null })
    expect(drainRate(backlogPoints([row('00:00', 10, 0), row('02:00', 0, 0)]), at('02:00'))?.hoursLeft).toBeNull()
    expect(drainRate(backlogPoints([row('00:00', 10, 0), row('00:30', 5, 0)]), at('00:30'))).toBeNull()
    expect(drainRate([], at('00:00'))).toBeNull()
  })
  it('gives no speed once the snapshots are stale', () => {
    const p = backlogPoints([row('00:00', 100, 0), row('04:00', 60, 0)])
    expect(drainRate(p, at('05:00'))?.perHour).toBe(10)
    expect(drainRate(p, at('06:30'))).toBeNull()
  })
  it('compares the last two slow rounds', () => {
    expect(lastRound([row('00:00', 100, 200), row('01:00', 1, 1, { lane: 'fast' }), row('02:00', 90, 190, { done: { second: 300, differ: 50 } })]))
      .toEqual({ at: '2026-12-16T02:00:00Z', done: 350, net: -20 })
    expect(lastRound([row('00:00', 1, 1)])).toBeNull()
  })
})

describe('live round', () => {
  const run = (id: number, status: string): Run => ({ id, status, created_at: '', html_url: 'u' + id })
  const job = (name: string, status: string, conclusion: string | null = null, started_at: string | null = null): Job => ({ name, status, conclusion, started_at })

  it('lists the shards in order and notices a queued round', () => {
    const r = liveRound([run(2, 'pending'), run(1, 'in_progress')], [job('plan', 'completed', 'success'),
      job('sweep (10)', 'queued'), job('sweep (2)', 'in_progress', null, '2026-12-16T01:01:00Z'),
      job('sweep (0)', 'completed', 'success', '2026-12-16T01:00:00Z'), job('sweep (1)', 'completed', 'failure', '2026-12-16T01:00:30Z')])
    expect(r).toEqual({ phase: 'sweep', shards: ['done', 'failed', 'running', 'waiting'], started: '2026-12-16T01:00:00Z', queued: true, url: 'u1' })
  })
  it('tells planning, recording and idle apart', () => {
    expect(liveRound([run(1, 'in_progress')], [job('plan', 'in_progress')]).phase).toBe('plan')
    expect(liveRound([run(1, 'in_progress')], [job('sweep (0)', 'completed', 'success'), job('record', 'in_progress')]).phase).toBe('record')
    expect(liveRound([run(1, 'completed')], [])).toMatchObject({ phase: 'idle', queued: false })
  })
})
