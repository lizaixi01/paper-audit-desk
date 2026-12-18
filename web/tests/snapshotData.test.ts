import { createHash } from 'node:crypto'
import { afterAll, afterEach, expect, it, vi } from 'vitest'
import { snapshot } from '../src/lib/content'
import { loadData, snapshotData } from '../src/lib/data'

vi.hoisted(() => {
  vi.stubEnv('MODE', 'snapshot')
  vi.stubGlobal('document', { getElementById: () => ({ textContent: '{}' }) })
})
afterAll(() => vi.unstubAllEnvs())
afterEach(() => vi.unstubAllGlobals())

const path = 'data/lean.json'
const files = snapshot!

function mockParser(onStart?: () => void) {
  const sent = vi.fn()
  const terminate = vi.fn()
  vi.stubGlobal('Worker', class {
    onmessage!: (event: { data: unknown }) => void
    terminate = terminate
    async postMessage(blob: Blob) {
      sent(blob)
      onStart?.()
      this.onmessage({ data: await new Response(blob).json() })
    }
  })
  return { sent, terminate }
}

it('defers embedded proofs until after render and reuses the decoded result', async () => {
  const { sent, terminate } = mockParser()
  files[path] = '{"forms":{}}'
  files['data/overview.json'] = '{"statements":5}'
  expect(snapshotData('overview')).toEqual({ statements: 5 })
  expect(snapshotData('lean')).toBeNull()
  expect(sent).not.toHaveBeenCalled()
  const result = await loadData('lean', new AbortController().signal)
  expect(result).toEqual({ forms: {} })
  expect(sent).toHaveBeenCalledExactlyOnceWith(expect.any(Blob))
  expect(terminate).toHaveBeenCalledOnce()
  expect(snapshotData('lean')).toBe(result)
})

it('checks a split export before parsing and allows retry after a bad download', async () => {
  const { sent } = mockParser()
  const text = '{"claims":{}}'
  files[path] = 'sha256:' + createHash('sha256').update(text).digest('hex')
  const fetcher = vi.fn().mockResolvedValueOnce(new Response('{}')).mockResolvedValueOnce(new Response(text))
  vi.stubGlobal('fetch', fetcher)
  const { signal } = new AbortController()
  expect(await loadData('lean', signal)).toBeNull()
  expect(sent).not.toHaveBeenCalled()
  expect(snapshotData('lean')).toBeNull()
  expect(await loadData('lean', signal)).toEqual({ claims: {} })
  expect(snapshotData('lean')).toEqual({ claims: {} })
  expect(sent).toHaveBeenCalledOnce()
  expect(fetcher).toHaveBeenCalledTimes(2)
})

it('terminates a pending parser when the view unmounts', async () => {
  files[path] = '{"forms":{},"claims":{}}'
  const controller = new AbortController()
  const { terminate } = mockParser(() => controller.abort())
  expect(await loadData('lean', controller.signal)).toBeNull()
  expect(terminate).toHaveBeenCalledOnce()
  expect(snapshotData('lean')).toBeNull()
})

it('shares a single parser across panels and keeps it alive for remaining readers', async () => {
  files[path] = '{"forms":{"shared":{}}}'
  const first = new AbortController()
  const { sent, terminate } = mockParser(() => first.abort())
  const leaving = loadData('lean', first.signal)
  const second = loadData('lean', new AbortController().signal)
  const third = loadData('lean', new AbortController().signal)
  expect(await leaving).toBeNull()
  const result = await second
  expect(result).toEqual({ forms: { shared: {} } })
  expect(await third).toBe(result)
  expect(snapshotData('lean')).toBe(result)
  expect(sent).toHaveBeenCalledOnce()
  expect(terminate).toHaveBeenCalledOnce()
})

it('allows an immediate retry after the last reader leaves', async () => {
  files[path] = '{"forms":{"retry":{}}}'
  const { sent } = mockParser()
  const first = new AbortController()
  const second = new AbortController()
  const cancelled = [loadData('lean', first.signal), loadData('lean', second.signal)]
  first.abort()
  second.abort()
  const retry = loadData('lean', new AbortController().signal)
  expect(await Promise.all(cancelled)).toEqual([null, null])
  expect(await retry).toEqual({ forms: { retry: {} } })
  expect(sent).toHaveBeenCalledOnce()
})

it('discards an old release and can read the next one without a worker', async () => {
  files[path] = '{"claims":{"old":{}}}'
  mockParser(() => { files[path] = '{"claims":{"new":{}}}' })
  const { signal } = new AbortController()
  expect(await loadData('lean', signal)).toBeNull()
  expect(snapshotData('lean')).toBeNull()
  vi.stubGlobal('Worker', undefined)
  expect(await loadData('lean', signal)).toEqual({ claims: { new: {} } })
  expect(snapshotData('lean')).toEqual({ claims: { new: {} } })
})

it('serves lean_index from the bundled lean.json in a snapshot (no extra download)', async () => {
  const { sent } = mockParser()
  files[path] = '{"forms":{"A1":{"id":"A1"}},"claims":{}}'
  const fetcher = vi.fn()
  vi.stubGlobal('fetch', fetcher)
  const result = await loadData('lean_index', new AbortController().signal)
  expect(result).toEqual({ forms: { A1: { id: 'A1' } }, claims: {} })
  expect(snapshotData('lean_index')).toBe(snapshotData('lean'))
  expect(await loadData('lean_detail', new AbortController().signal)).toBeNull()
  expect(fetcher).not.toHaveBeenCalled()
  expect(sent).toHaveBeenCalledOnce()
})

it('restores the full catalogue and its order from storage parts, rejecting stale evidence', async () => {
  mockParser()
  const archived = { id: 'A1', paper: 'p' }
  const older = { id: 'A1.c', form: 'A1', plain: '', status: 'refuted' }
  const active = { id: 'A2', paper: 'p' }
  const newer = { id: 'A2.c', form: 'A2', plain: '', status: 'proved' }
  const archive = JSON.stringify({
    forms: { A1: archived }, claims: { 'A1.c': older },
    order: { forms: ['A1', 'A2'], claims: ['A2.c', 'A1.c'] },
  })
  const blob = JSON.stringify({ forms: {}, claims: { 'A2.c': { plain: '新解释' }, 'A1.c': { plain: '旧解释' } } })
  const digest = (text: string) => createHash('sha256').update(text).digest('hex')
  files[path] = JSON.stringify({
    forms: { A2: active }, claims: { 'A2.c': newer },
    _storage: { version: 1, parts: { 'lean_archive.json': digest(archive), 'lean_blobs/00.json': digest(blob) } },
  })
  files['data/lean_archive.json'] = archive
  files['data/lean_blobs/00.json'] = '{}'
  const signal = new AbortController().signal
  expect(await loadData('lean_index', signal)).toBeNull()
  files['data/lean_blobs/00.json'] = blob
  const restored = await loadData('lean', signal)
  expect(restored).toEqual({
    forms: { A1: archived, A2: active },
    claims: { 'A2.c': { ...newer, plain: '新解释' }, 'A1.c': { ...older, plain: '旧解释' } },
  })
  expect(Object.keys(restored?.forms ?? {})).toEqual(['A1', 'A2'])
  expect(Object.keys(restored?.claims ?? {})).toEqual(['A2.c', 'A1.c'])
  expect(await loadData('lean_index', signal)).toBe(restored)
  delete files['data/lean_archive.json']
  delete files['data/lean_blobs/00.json']
})
