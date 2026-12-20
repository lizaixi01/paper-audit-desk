import { afterEach, expect, it, vi } from 'vitest'
import { onRequest } from '../../cloudflare/functions/[[path]].js'

afterEach(() => {
  vi.unstubAllGlobals()
  vi.useRealTimers()
})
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

function edge() {
  const pages = new Map()
  const work = []
  vi.stubGlobal('caches', { default: {
    match: async key => pages.get(key.url)?.clone(),
    put: async (key, value) => pages.set(key.url, value),
  } })
  const get = path => onRequest({
    request: new Request('https://example.test' + path),
    waitUntil: promise => work.push(promise),
  })
  return { get, work, pages }
}

const html = text => new Response(text, { headers: { 'content-type': 'text/html; charset=utf-8' } })

it('reuses bytes on a confirmed 304, but never serves unconfirmed expired data', async () => {
  vi.useFakeTimers({ toFake: ['Date'] })
  const { get, work } = edge()
  const first = html('edition one')
  first.headers.set('etag', 'W/"one"')
  const fetch = vi.fn().mockResolvedValueOnce(first)
    .mockResolvedValueOnce(new Response(null, { status: 304 }))
    .mockResolvedValueOnce(new Response(null, { status: 304 }))
    .mockResolvedValueOnce(new Response('failure', { status: 503 }))
    .mockResolvedValueOnce(html('edition two'))
  vi.stubGlobal('fetch', fetch)
  for (const elapsed of [0, 11000, 60000]) {
    vi.setSystemTime(Date.now() + elapsed)
    const result = await get('/user?u=alice')
    expect(result.status).toBe(200)
    expect(result.headers.get('cache-control')).toContain('must-revalidate')
    expect(await result.text()).toBe('edition one')
    await Promise.all(work)
    if (elapsed) expect(fetch.mock.lastCall[1].headers['If-None-Match']).toBe('W/"one"')
  }
  vi.setSystemTime(Date.now() + 30000)
  expect((await get('/user')).status).toBe(503)
  expect(await (await get('/user')).text()).toBe('edition two')
  await Promise.all(work)
  expect(await (await get('/user')).text()).toBe('edition two')
  expect(fetch).toHaveBeenCalledTimes(5)
})

it('serves a shared page immediately during refresh and never caches the visitor query', async () => {
  vi.useFakeTimers({ toFake: ['Date'] })
  const { get, work, pages } = edge()
  let finish
  const fetch = vi.fn().mockResolvedValueOnce(html('page 1'))
    .mockImplementationOnce(() => new Promise(resolve => { finish = resolve }))
  vi.stubGlobal('fetch', fetch)
  expect(await (await get('/user?u=alice')).text()).toBe('page 1')
  await Promise.all(work)
  expect([...pages.keys()]).toEqual(['https://example.test/paper-audit-desk/user'])
  expect(fetch.mock.calls[0][1].cache).toBe('no-store')
  const cached = await get('/paper-audit-desk/user?u=bob')
  expect(cached.headers.get('cache-control')).toContain('must-revalidate')
  expect(cached.headers.has('x-desk-stored')).toBe(false)
  expect(await cached.text()).toBe('page 1')
  expect(fetch).toHaveBeenCalledTimes(1)
  vi.setSystemTime(Date.now() + 11000)
  expect(await (await get('/user')).text()).toBe('page 1')
  finish(html('page 2'))
  await Promise.all(work)
  expect(await (await get('/user')).text()).toBe('page 2')
  expect(fetch).toHaveBeenCalledTimes(2)
})

it('keeps failed refreshes out of the cache and enforces the original 30 second deadline', async () => {
  vi.useFakeTimers({ toFake: ['Date'] })
  const { get, work } = edge()
  vi.stubGlobal('fetch', vi.fn().mockResolvedValueOnce(html('old'))
    .mockResolvedValueOnce(new Response('failure', { status: 503 })).mockResolvedValueOnce(html('new')))
  expect(await (await get('/')).text()).toBe('old')
  vi.setSystemTime(Date.now() + 15000)
  expect(await (await get('/')).text()).toBe('old')
  await Promise.all(work)
  vi.setSystemTime(Date.now() + 15000)
  expect(await (await get('/')).text()).toBe('new')
})

it('keeps refresh manifests and per-version data out of the HTML cache', async () => {
  const { get, pages } = edge()
  vi.stubGlobal('fetch', vi.fn(async url => Response.json({ url })))
  for (const path of ['/data/views.json?check=12', '/data/views/user.json?rev=123', '/data/progress.json?rev=abc']) {
    expect((await (await get(path)).json()).url).toContain(path)
  }
  expect(pages.size).toBe(0)
})

it('stores decoded HTML without upstream compression headers for both requests and refreshes', async () => {
  vi.useFakeTimers({ toFake: ['Date'] })
  const { get, work, pages } = edge()
  vi.stubGlobal('fetch', vi.fn(async () => new Response('<html>页面</html>', { headers: {
    'content-type': 'text/html', 'content-encoding': 'gzip', 'content-length': '42',
  } })))
  for (let round = 0; round < 2; round++) {
    expect(await (await get('/dashboard')).text()).toBe('<html>页面</html>')
    await Promise.all(work)
    const stored = pages.get('https://example.test/paper-audit-desk/dashboard')
    expect(stored.headers.has('content-encoding')).toBe(false)
    expect(stored.headers.has('content-length')).toBe(false)
    vi.setSystemTime(Date.now() + 11000)
  }
})
