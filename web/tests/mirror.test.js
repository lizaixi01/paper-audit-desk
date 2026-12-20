import { afterEach, expect, it, vi } from 'vitest'
import { onRequest } from '../../cloudflare/functions/[[path]].js'

afterEach(() => vi.unstubAllGlobals())
const visit = path => onRequest({ request: new Request('https://example.test' + path) })

it('shares the static page across users, but preserves the index and version keys', async () => {
  const fetch = vi.fn(async () => new Response('ok'))
  vi.stubGlobal('fetch', fetch)
  await visit('/user?u=alice')
  await visit('/paper-audit-desk/user?u=bob')
  await visit('/data/views.json?check=15')
  await visit('/data/views/user.json?rev=current')
  const urls = fetch.mock.calls.map(([url]) => url)
  expect(urls[0]).toBe(urls[1])
  expect(urls[0]).toMatch(/\/paper-audit-desk\/user$/)
  expect(urls[2]).toMatch(/views\.json\?check=15$/)
  expect(urls[3]).toMatch(/user\.json\?rev=current$/)
})

it('gives only successful hashed assets a long lifetime', async () => {
  const fetch = vi.fn().mockResolvedValueOnce(new Response('ok'))
    .mockResolvedValueOnce(new Response('gone', { status: 404 }))
  vi.stubGlobal('fetch', fetch)
  expect((await visit('/assets/math-abcd1234.js')).headers.get('cache-control')).toContain('immutable')
  expect((await visit('/assets/math-abcd5555.js')).headers.get('cache-control')).toBe('no-store')
  expect(fetch.mock.calls[0][1].cf.cacheTtlByStatus['201-599']).toBe(-1)
})
