import { afterEach, expect, it, vi } from 'vitest'
import { cachedData, loadData } from '../src/lib/data'

afterEach(() => vi.unstubAllGlobals())

it('ignores a late response after switching to a different page', async () => {
  const old = new AbortController()
  const current = new AbortController()
  let release!: (response: Response) => void
  const pending = new Promise<Response>(resolve => { release = resolve })
  const fetcher = vi.fn().mockReturnValueOnce(pending).mockResolvedValueOnce(Response.json({ statements: 5 }))
  vi.stubGlobal('fetch', fetcher)
  const stale = loadData('overview', old.signal)
  old.abort()
  expect(await loadData('overview', current.signal)).toEqual({ statements: 5 })
  release(Response.json({ statements: 1 }))
  expect(await stale).toBeNull()
  expect(cachedData('overview')).toEqual({ statements: 5 })
  expect(fetcher.mock.calls[0][1].signal).toBe(old.signal)
})

it('can read proofs without repeating the download if workers are unavailable', async () => {
  const fetcher = vi.fn(async () => Response.json({ forms: {}, claims: {} }))
  vi.stubGlobal('fetch', fetcher)
  vi.stubGlobal('Worker', class {
    constructor() { throw new Error('Blocked by policy') }
  })
  expect(await loadData('lean', new AbortController().signal)).toEqual({ forms: {}, claims: {} })
  expect(fetcher).toHaveBeenCalledOnce()
})

it('reads the slim lean_list.json and falls back to lean.json when it is missing', async () => {
  const urls: string[] = []
  vi.stubGlobal('Worker', undefined)
  vi.stubGlobal('fetch', vi.fn(async (url: string) => {
    urls.push(url)
    return url.endsWith('lean_list.json') ? new Response('missing', { status: 404 }) : Response.json({ forms: {}, claims: {} })
  }))
  expect(await loadData('lean', new AbortController().signal)).toEqual({ forms: {}, claims: {} })
  expect(urls.map(u => u.split('/').pop())).toEqual(['lean_list.json', 'lean.json'])
})

it('reads the small lean_index.json and restores the lean shape', async () => {
  const urls: string[] = []
  vi.stubGlobal('Worker', undefined)
  vi.stubGlobal('fetch', vi.fn(async (url: string) => {
    urls.push(url)
    return Response.json({ forms: { A1: { paper: 'p', user: 'u', claims: [['claim_1', 'refuted', 'done']] } } })
  }))
  const lean = await loadData('lean_index', new AbortController().signal)
  expect(urls.map(u => u.split('/').pop())).toEqual(['lean_index.json'])
  expect(lean?.claims?.['A1.claim_1']).toEqual({ id: 'A1.claim_1', form: 'A1', paper: 'p', user: 'u', status: 'refuted', view: 'done' })
})

it('falls back from lean_index.json to lean_list.json, then lean.json, before they are published', async () => {
  const urls: string[] = []
  vi.stubGlobal('Worker', undefined)
  vi.stubGlobal('fetch', vi.fn(async (url: string) => {
    urls.push(url)
    return url.endsWith('/lean.json') ? Response.json({ forms: {}, claims: { x: { id: 'x' } } }) : new Response('missing', { status: 404 })
  }))
  expect(await loadData('lean_index', new AbortController().signal)).toEqual({ forms: {}, claims: { x: { id: 'x' } } })
  expect(urls.map(u => u.split('/').pop())).toEqual(['lean_index.json', 'lean_list.json', 'lean.json'])
})

