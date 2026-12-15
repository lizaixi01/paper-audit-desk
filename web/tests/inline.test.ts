import { afterEach, describe, expect, it, vi } from 'vitest'
import { cachedData, inlineAt, inlinePartial, loadData, readInline, takeFreshInline } from '../src/lib/data'

afterEach(() => vi.unstubAllGlobals())

describe('readInline', () => {
  const at = '2026-12-15T12:00:00Z'
  const now = Date.parse(at)
  const el = (data: unknown, when = at) => ({ textContent: JSON.stringify(data), dataset: { at: when } })

  it('uses fresh embedded data once without downloading, restores lean_index, and reports its time', async () => {
    readInline(el({ badges: [{ id: 'b' }], lean_index: { forms: { A1: { paper: 'p', claims: [['claim_1', 'frozen']] } } } }), now + 60_000)
    expect(cachedData('badges')).toEqual([{ id: 'b' }])
    expect(cachedData('lean_index')?.claims?.['A1.claim_1']).toMatchObject({ id: 'A1.claim_1', status: 'frozen', view: '' })
    expect(inlineAt('badges')).toBe(at)
    expect(takeFreshInline('badges', now + 60_000)).toBe(true)
    expect(takeFreshInline('badges', now + 9 * 60_000)).toBe(true)   // 10 分钟内别的组件再要也不下载
    expect(takeFreshInline('badges', now + 11 * 60_000)).toBe(false)   // 过了照常向服务器核对
    vi.stubGlobal('fetch', vi.fn(async () => Response.json([{ id: 'new' }])))
    await loadData('badges', new AbortController().signal)
    expect(inlineAt('badges')).toBe('')   // 网上的新数据替换了内嵌的
  })

  it('ignores embedded data that is too old (a page cached by the service worker) or broken', () => {
    readInline(el({ agents: { x: 1 } }), now + 61 * 60_000)
    expect(cachedData('agents')).toBeUndefined()
    readInline({ textContent: '{oops', dataset: { at } }, now)
    readInline(el({ leaderboard: [] }), now + 15 * 60_000)
    expect(cachedData('leaderboard')).toEqual([])
    expect(takeFreshInline('leaderboard', now + 15 * 60_000)).toBe(false)   // 10 分钟以上：先用，但仍要向服务器核对
  })
})

describe('partial inline data', () => {
  it('shows a slimmed copy but never counts it as complete', () => {
    const at = '2026-12-15T12:00:00Z'
    readInline({ textContent: JSON.stringify({ $partial: ['tasks'], tasks: [{ id: 'a', title: 't' }] }), dataset: { at } }, Date.parse(at))
    expect(cachedData('tasks')).toEqual([{ id: 'a', title: 't' }])
    expect(inlinePartial('tasks')).toBe(true)
    expect(cachedData('$partial' as never)).toBeUndefined()
  })
})
