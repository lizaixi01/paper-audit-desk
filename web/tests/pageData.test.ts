import { afterEach, expect, it, vi } from 'vitest'
import { fetchPage, refreshPage, verifiedPage } from '../src/lib/pageData'

const at = '2026-12-20T08:30:40Z'
const controller = new AbortController()
async function edition(body: unknown) {
  const blob = new Blob([JSON.stringify(body)])
  const hash = await crypto.subtle.digest('SHA-256', await blob.arrayBuffer())
  return { stamp: { at, rev: Buffer.from(hash).toString('hex') }, blob }
}

afterEach(() => {
  vi.unstubAllGlobals()
  vi.restoreAllMocks()
})

it('does not download an unchanged view and rejects an older index', async () => {
  const { stamp, blob } = await edition({ overview: { statements: 5 }, bulletin: {} })
  const view = await verifiedPage('index', stamp, blob)
  const fetch = vi.fn().mockResolvedValueOnce(Response.json({ index: stamp }))
    .mockResolvedValueOnce(Response.json({ index: { ...stamp, at: '2026-12-20T08:20:00Z' } }))
  vi.stubGlobal('fetch', fetch)
  const next = await fetchPage('index', view, controller.signal)
  expect(next.page.data).toBe(view.data)
  expect(fetch).toHaveBeenCalledTimes(1)
  await expect(fetchPage('index', view, controller.signal)).rejects.toThrow('Stale')
})

it('rejects an incomplete or wrong revision, then accepts the whole new revision', async () => {
  const old = { overview: { statements: 1 }, bulletin: { day: 1 } }
  const a = await edition(old)
  const view = await verifiedPage('index', a.stamp, a.blob)
  const next = { overview: { statements: 2 }, bulletin: { day: 2 } }
  const b = await edition(next)
  const missing = await edition({ overview: next.overview })
  await expect(verifiedPage('index', missing.stamp, missing.blob)).rejects.toThrow('Incomplete')
  const fetch = vi.fn().mockResolvedValueOnce(Response.json({ index: b.stamp }))
    .mockResolvedValueOnce(new Response(a.blob))
    .mockResolvedValueOnce(Response.json({ index: b.stamp }))
    .mockResolvedValueOnce(new Response(b.blob))
  vi.stubGlobal('fetch', fetch)
  await expect(fetchPage('index', view, controller.signal)).rejects.toThrow('Wrong page revision')
  expect(view.data).toEqual(old)
  expect((await fetchPage('index', view, controller.signal)).page.data).toEqual(next)
  expect(fetch.mock.calls[1][0]).toContain('/views/index.json?rev=' + b.stamp.rev)
})

it('rejects details from a different release even when the file is valid JSON', async () => {
  const { loadDetail } = await import('../src/lib/data')
  const { stamp, blob } = await edition({ users: { alice: {} } })
  const fetch = vi.fn().mockResolvedValueOnce(Response.json({ users: {} })).mockResolvedValueOnce(new Response(blob))
  vi.stubGlobal('fetch', fetch)
  await expect(loadDetail('progress', stamp.rev, controller.signal)).rejects.toThrow('Wrong page revision')
  expect(await loadDetail('progress', stamp.rev, controller.signal)).toEqual({ users: { alice: {} } })
})

it('loads a new route without AbortSignal.any or timeout', async () => {
  // 换一个检查周期，避免复用前一条测试的页面索引。
  vi.spyOn(Date, 'now').mockReturnValue(0)
  const { stamp, blob } = await edition({ overview: { statements: 3 }, bulletin: {} })
  const fetch = vi.fn().mockResolvedValueOnce(Response.json({ index: stamp }))
    .mockResolvedValueOnce(new Response(blob))
  vi.stubGlobal('fetch', fetch)
  vi.stubGlobal('AbortSignal', {})
  const { page } = await refreshPage('index', undefined, controller.signal)
  expect(page.data.overview?.statements).toBe(3)
})

it('cancels pending requests on navigation and after 15 seconds', async () => {
  vi.useFakeTimers()
  try {
    vi.stubGlobal('fetch', (_: string, { signal }: RequestInit) => new Promise((_, reject) => {
      signal!.addEventListener('abort', () => reject(Error('aborted')))
    }))
    for (const navigate of [true, false]) {
      const route = new AbortController()
      const pending = refreshPage('index', undefined, route.signal)
      if (navigate) route.abort()
      else vi.advanceTimersByTime(15_000)
      await expect(pending).rejects.toThrow('aborted')
      expect(vi.getTimerCount()).toBe(0)
    }
  } finally { vi.useRealTimers() }
})
