/// <reference types="node" />
import { readFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import { AI4MATH_NOTE, SCORE_KINDS, SCORE_RULES, compositionFor, shownTotal } from '../src/lib/score'
import { num } from '../src/lib/format'
import type { LeaderboardEntry, LeanCredit } from '../src/lib/types'

const load = async <T>(name: string): Promise<T> =>
  JSON.parse(
    await readFile(fileURLToPath(new URL(`../../data/${name}.json`, import.meta.url)), 'utf8'),
  ) as T

const credits: LeanCredit[] = [
  { user: 'alice', kind: 'formalise', count: 2, points: 10, source: 'desk' },
  { user: 'alice', kind: 'problem', count: 1, points: 25, source: 'desk' },
  { user: 'alice', kind: 'prove', count: 3, points: 9, source: 'desk' },
  { user: 'alice', kind: 'problem_misprint', count: 1, points: 3, source: 'desk' },
  { user: 'bob', kind: 'formalise', count: 1, points: 5, source: 'desk' },
]

describe('score rules', () => {
  it('lists the current model first and keeps the historical kinds', () => {
    expect(SCORE_KINDS.slice(0, 4).map((k) => k.kind)).toEqual(['problem', 'prove', 'formalise', 'problem_misprint'])
    expect(SCORE_KINDS.find((k) => k.kind === 'problem')).toMatchObject({ label: '确认问题', unit: '篇', base: 25 })
    expect(SCORE_KINDS.find((k) => k.kind === 'problem_misprint')).toMatchObject({ label: '笔误', unit: '篇', base: 3 })
    for (const kind of ['refute', 'second', 'review', 'equiv', 'correct', 'refute_misprint', 'second_misprint']) {
      expect(SCORE_KINDS.some((k) => k.kind === kind), kind).toBe(true)
    }
  })

  it('publishes the new public rules with review, second and equivalence at 0', () => {
    expect(SCORE_RULES).toHaveLength(10)
    expect(SCORE_RULES[0]).toMatchObject({ label: '确认问题', points: '25 × 赏金', unit: '篇' })
    expect(SCORE_RULES.find((r) => r.label === '证明')?.points).toBe('8')
    expect(SCORE_RULES.find((r) => r.label === '形式化')?.points).toBe('5（按覆盖率）')
    expect(SCORE_RULES.find((r) => r.label === '笔误')?.points).toBe('3（约十分之一）')
    expect(SCORE_RULES.find((r) => r.label === '纠正错误形式化（被采纳）')?.points).toBe('15')
    expect(SCORE_RULES.find((r) => r.label.startsWith('推翻错误的'))?.points).toBe('25')
    for (const label of ['审核', '第二版', '等价']) {
      expect(SCORE_RULES.find((r) => r.label === label)?.points, label).toBe('0')
    }
  })
})

describe('compositionFor', () => {
  it('aggregates by kind, sorts by points and sums the total', () => {
    const comp = compositionFor(credits, 'alice')
    expect(comp.estimated).toBe(false)
    expect(comp.parts.map((p) => p.kind)).toEqual(['problem', 'formalise', 'prove', 'problem_misprint'])
    expect(comp.parts[0]).toMatchObject({ label: '确认问题', unit: '篇', count: 1, points: 25 })
    expect(comp.parts[1]).toMatchObject({ label: '形式化', unit: '篇', count: 2, points: 10 })
    expect(comp.parts[3]).toMatchObject({ label: '笔误', unit: '篇', count: 1, points: 3 })
    expect(comp.total).toBe(47)
    expect(comp.parts.reduce((sum, p) => sum + p.points, 0)).toBe(comp.total)
  })

  it('prefers leaderboard.lean counts over partial credit counts', () => {
    const comp = compositionFor(credits, 'alice', { formalise: 4 })
    expect(comp.parts.find((p) => p.kind === 'formalise')?.count).toBe(4)
    expect(comp.parts.find((p) => p.kind === 'prove')?.count).toBe(3)
  })

  it('knows every kind that appears in lean_credits.json', async () => {
    // 未知 kind 会被静默跳过，明细合计就和榜单总分对不上了；新加计分动作时先在此处登记。
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const known = new Set(SCORE_KINDS.map((k) => k.kind))
    const unknown = [...new Set(creditsJson.map((c) => String(c.kind)))].filter((k) => !known.has(k))
    expect(unknown).toEqual([])
  })

  it('ignores unknown kinds', () => {
    const comp = compositionFor([{ user: 'alice', kind: 'teleport', count: 1, points: 999 }], 'alice')
    expect(comp.parts).toEqual([])
    expect(comp.total).toBe(0)
  })

  it('keeps AI4math credits out of the score; they only live in early_points', () => {
    const mixed: LeanCredit[] = [
      { user: 'alice', kind: 'prove', count: 1, points: 3, source: 'desk' },
      { user: 'alice', kind: 'prove', count: 28, points: 112, source: 'AI4math' },
      { user: 'alice', kind: 'refute', count: 5, points: 150, source: 'AI4math' },
    ]
    const comp = compositionFor(mixed, 'alice')
    expect(comp.estimated).toBe(false)
    expect(comp.parts.map((p) => p.kind)).toEqual(['prove'])
    expect(comp.total).toBe(3)
    expect(comp.total).toBeLessThan(3 + 112 + 150)
    expect(AI4MATH_NOTE).toContain('early_points')
  })

  it('returns empty for an empty user or missing credits', () => {
    expect(compositionFor(credits, '')).toMatchObject({ parts: [], total: 0 })
    expect(compositionFor(null, 'alice')).toMatchObject({ parts: [], total: 0 })
    expect(compositionFor(undefined, 'alice')).toMatchObject({ parts: [], total: 0 })
  })

  it('falls back to lean × base points and flags the estimate', () => {
    const comp = compositionFor([], 'alice', { problem: 1, formalise: 2, prove: 3 })
    expect(comp.estimated).toBe(true)
    expect(comp.parts.map((p) => [p.kind, p.points])).toEqual([
      ['problem', 25],
      ['prove', 24],
      ['formalise', 10],
    ])
    expect(comp.total).toBe(59)
  })

  it('shows the leaderboard points as the total in estimate mode', async () => {
    const estimated = compositionFor([], 'alice', { formalise: 2, prove: 3 })
    expect(estimated.estimated).toBe(true)
    expect(estimated.total).toBe(34) // 折算只作参考
    expect(shownTotal(estimated, 38)).toBe(38)

    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    const entry = board.find((b) => b.user === 'lizaixi01')
    expect(entry).toBeTruthy()
    const exact = compositionFor(creditsJson, 'lizaixi01', entry?.lean)
    expect(shownTotal(exact, entry?.points)).toBe(num(entry?.points))
  })

  it('parts sum to leaderboard points for every scored user', async () => {
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    const scored = board.filter((b) => num(b.points) > 0)
    expect(scored.length).toBeGreaterThan(0)
    for (const entry of scored) {
      const comp = compositionFor(creditsJson, entry.user, entry.lean)
      expect(comp.estimated, entry.user).toBe(false)
      expect(comp.total, entry.user).toBe(num(entry.points))
      expect(comp.parts.reduce((sum, p) => sum + p.points, 0), entry.user).toBe(num(entry.points))
    }
  })

  it('counts confirmed problems and misprints in the composition', async () => {
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    for (const kind of ['problem', 'problem_misprint']) {
      const entry = board.find((b) => num(b.lean?.[kind]) > 0)
      expect(entry, kind).toBeTruthy()
      const comp = compositionFor(creditsJson, entry?.user || '', entry?.lean)
      expect(comp.parts.find((p) => p.kind === kind), kind).toBeTruthy()
    }
  })

  it('keeps early_points as an honor record outside the composition', async () => {
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    const entry = board.find((b) => num(b.early_points) > 0)
    expect(entry, '需要一条早期贡献记录').toBeTruthy()
    const comp = compositionFor(creditsJson, entry?.user || '', entry?.lean)
    expect(comp.total).toBe(num(entry?.points))
    expect(comp.total).toBeLessThan(num(entry?.points) + num(entry?.early_points))
    // 早期贡献者可能只有历史明细、当前 lean 里没有 formalise；缺失即 0，不能让断言变成 undefined。
    expect(comp.parts.find((p) => p.kind === 'formalise')?.count ?? 0, entry?.user).toBe(num(entry?.lean?.formalise))
  })
})
