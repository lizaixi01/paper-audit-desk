import { bundledText, readContent, snapshot } from './content'
import type { DataName, DataMap, LeanData } from './types'
import { leanFromIndex } from './lean'
import { leanParts, loadStoredLean } from './leanStorage'
import LeanWorker from './lean.worker?worker&inline'
import { installPage, verifyBlob } from './pageData'
import { readGroup, writeGroup, type SavedFile } from './store'

/** 运行时数据缓存：只缓存解析后的对象。数据每次用 cache: 'no-cache' 向服务器核对，
 *  没变时服务器回 304、不重新下载；变了才取新的。 */
const memo = new Map<DataName, unknown>()
const decoded = new Map<DataName, { source: string; value: unknown }>()

// 离线快照只打包完整的 lean.json：论文页要的 lean_index 在快照里就读它（同一形状，页面按记录自己算）。
export const dataPath = (name: DataName) => 'data/' + (snapshot && name === 'lean_index' ? 'lean' : name) + '.json'

// Keep the small embedded datasets immediately available. Uncached proofs
// and external parts go through loadData after render, even on file: URLs.
export function snapshotData(name: DataName): unknown {
  if (name === 'lean_index') return snapshotData('lean')
  const source = snapshot?.[dataPath(name)]
  if (!source) return null
  const saved = decoded.get(name)
  if (saved?.source === source) return saved.value
  if (name === 'lean') return null
  const text = bundledText(source)
  if (!text) return null
  const value: unknown = JSON.parse(text)
  decoded.set(name, { source, value })
  return value
}

export const dataUrl = (name: DataName): string =>
  import.meta.env.BASE_URL + dataPath(name)

// 网页读的 lean 都是 tools/web_data.py 从 lean.json 派生的瘦身版：
// - lean：看板读 data/lean_list.json（全部状态字段，压缩后约 0.9MB）；
// - lean_index：论文页列表读 data/lean_index.json（约 45KB，状态由后端算好）。
// 还没生成时依次退回下一份（lean_list → lean.json，都是同一形状、自带标题）。离线快照仍按 lean.json 打包。
const FALLBACK: Partial<Record<DataName, string[]>> = {
  lean: ['data/lean_list.json'],
  lean_index: ['data/lean_index.json', 'data/lean_list.json'],
}
const NO_CACHE: RequestInit = { cache: 'no-cache' }

async function fetchData(name: DataName, signal: AbortSignal) {
  if (!snapshot) {
    for (const path of FALLBACK[name] || []) {
      const res = await readContent(import.meta.env.BASE_URL + path, { ...NO_CACHE, signal })
      if (res.ok || signal.aborted) return res
    }
  }
  return readContent(import.meta.env.BASE_URL + (name === 'lean_index' ? 'data/lean.json' : dataPath(name)), { ...NO_CACHE, signal })
}

// A proof catalogue can exceed 18 MB. Let the browser share its Blob with a
// worker so JSON decoding doesn't block an incoming route or the next click.
async function parseLean(blob: Blob, signal: AbortSignal) {
  signal.throwIfAborted()
  let worker: Worker | undefined
  let abort: (() => void) | undefined
  try {
    worker = new LeanWorker()
    const parser = worker
    return await new Promise<LeanData | null>((resolve, reject) => {
      parser.onmessage = e => resolve(e.data)
      parser.onerror = parser.onmessageerror = reject
      abort = () => {
        parser.terminate()
        worker = undefined
        resolve(null)
      }
      signal.addEventListener('abort', abort, { once: true })
      parser.postMessage(blob)
    })
  } catch {
    // A restrictive content security policy can forbid workers.
    signal.throwIfAborted()
    return new Response(blob).json()
  } finally {
    if (abort) signal.removeEventListener('abort', abort)
    worker?.terminate()
  }
}

async function readData<K extends DataName>(name: K, signal: AbortSignal, source?: string): Promise<DataMap[K] | null> {
  try {
    const res = await fetchData(name, signal)
    if (!res.ok || signal.aborted) return null
    // 服务器给的版本标记：本机存的是同一版本就不重写（见 store.ts）。
    const tag = res.headers.get('etag') || res.headers.get('last-modified') || ''
    const blob = await res.blob()
    const raw = await parseBlob(name, blob, signal)
    if (signal.aborted || raw == null) return null
    const isSplit = (name === 'lean' || name === 'lean_index') && Object.keys(leanParts(raw)).length > 0
    const parsed = isSplit ? await loadStoredLean(raw, async part => {
      const res = await readContent(import.meta.env.BASE_URL + 'data/' + part, { ...NO_CACHE, signal })
      if (!res.ok) throw Error('Missing Lean storage part: ' + part)
      return res.text()
    }) : raw
    if (signal.aborted) return null
    if (snapshot) {
      // The live export can switch releases while this worker is running.
      if (!source || snapshot[dataPath(name)] !== source) return null
      decoded.set(name, { source, value: parsed })
    } else {
      memo.set(name, parsed)
      // IndexedDB must contain the complete catalogue, even if the raw fallback was split.
      const saved = isSplit ? new Blob([JSON.stringify(parsed)], { type: 'application/json' }) : blob
      fetched.set(name, { blob: saved, tag })
      inline.delete(name)
    }
    return parsed as DataMap[K]
  } catch {
    return null
  }
}

// Multiple panels can request the same release in one render. Keep one worker
// per source, but let each panel unsubscribe without cancelling its neighbours.
type LeanReader = (value: LeanData | null) => void
const pendingLean = new Map<string, { controller: AbortController; readers: Set<LeanReader> }>()

function startLean(source: string) {
  const job = { controller: new AbortController(), readers: new Set<LeanReader>() }
  pendingLean.set(source, job)
  void readData('lean', job.controller.signal, source).then(value => {
    if (pendingLean.get(source) !== job) return
    pendingLean.delete(source)
    for (const finish of job.readers) finish(value)
  })
  return job
}

function sharedLean(source: string, signal: AbortSignal): Promise<LeanData | null> {
  if (signal.aborted) return Promise.resolve(null)
  const cached = snapshotData('lean') as LeanData | null
  if (cached) return Promise.resolve(cached)
  const job = pendingLean.get(source) ?? startLean(source)
  return new Promise(resolve => {
    const finish: LeanReader = value => {
      signal.removeEventListener('abort', cancel)
      resolve(value)
    }
    const cancel = () => {
      job.readers.delete(finish)
      if (!job.readers.size) {
        pendingLean.delete(source)
        job.controller.abort()
      }
      resolve(null)
    }
    job.readers.add(finish)
    signal.addEventListener('abort', cancel, { once: true })
  })
}

export function loadData<K extends DataName>(name: K, signal: AbortSignal): Promise<DataMap[K] | null> {
  const source = snapshot?.[dataPath(name)]
  if ((name === 'lean' || name === 'lean_index') && source) return sharedLean(source, signal) as Promise<DataMap[K] | null>
  // 离线快照没有打包的文件（如 lean_detail，快照里的 lean.json 自带文字）不去网上取。
  if (snapshot && !source) return Promise.resolve(null)
  return readData(name, signal, source)
}

// 回访秒开（见 store.ts）：本次会话从网上取到的每份原始文件，整组取齐后由 useData 存进本机。
const fetched = new Map<DataName, SavedFile>()

// 首屏内嵌数据（tools/inline_data.py 发布时写进页面 HTML 的 <script id="desk-data">）：
// 第一次打开不用等 JS 再发一轮请求。data-at 是发布时间（数据没变也至少每 30 分钟更新一次），
// 在 INLINE_USE 内才用（Service Worker 缓存的旧页面里的旧数据不用，交给本机 IndexedDB 和联网）；
// 在 INLINE_FRESH 内、且一组非 late 的都有时，这一组不再重复下载（useData.ts）。
const INLINE_USE = 60 * 60_000
const INLINE_FRESH = 10 * 60_000
const inline = new Map<DataName, { at: string; raw: unknown; partial: boolean }>()

export function readInline(el: { textContent: string | null; dataset: { at?: string } } | null, now = Date.now()): void {
  if (snapshot || !el) return
  const at = el.dataset.at || ''
  const age = now - Date.parse(at)
  if (!(age >= -INLINE_FRESH && age < INLINE_USE)) return
  try {
    const all = JSON.parse(el.textContent || '{}') as Record<string, unknown>
    // $partial：为了首屏小，内嵌时去掉了首屏用不上的字段（见 tools/inline_data.py PARTIAL）
    const partial = new Set(Array.isArray(all.$partial) ? all.$partial as string[] : [])
    delete all.$partial
    for (const [name, raw] of Object.entries(all) as [DataName, unknown][]) {
      const value = name === 'lean_index' ? leanFromIndex(raw) : raw
      if (value == null || memo.has(name)) continue
      memo.set(name, value)
      inline.set(name, { at, raw, partial: partial.has(name) })
    }
  } catch {
    // 内嵌数据坏了：当作没有，照常联网
  }
}
if (typeof document !== 'undefined') {
  const el = document.getElementById('desk-data')
  if (!snapshot && el?.dataset?.page) installPage(el)
  else readInline(el)
  if (typeof el?.remove === 'function') el.remove()   // 几 MB 的字符串，读完就放掉
}

/** 这份数据还是刚发布的内嵌数据（不到 INLINE_FRESH）。代价：这段时间里重进页面、点重试都不再向服务器核对，
 *  数据最多旧 10 分钟加 GitHub Pages 的发布延迟。 */
export function takeFreshInline(name: DataName, now = Date.now()): boolean {
  const hit = inline.get(name)
  return !!hit && now - Date.parse(hit.at) < INLINE_FRESH
}

export const inlineAt = (name: DataName): string => inline.get(name)?.at || ''

/** 页面上这份数据还是内嵌的瘦身版（缺首屏用不上的字段，要用时单独 loadData 取完整的）。 */
export const inlinePartial = (name: DataName): boolean => !!inline.get(name)?.partial

/** 一篇论文在完整 tasks.json 里的 why：已有完整的就直接查，还是内嵌瘦身版就下载一次（之后都直接查）。 */
export async function taskWhy(id: string, signal: AbortSignal): Promise<string> {
  const all = inlinePartial('tasks') || !cachedData('tasks') ? await loadData('tasks', signal) : cachedData('tasks')
  const why = all?.find(t => t.id === id)?.why
  return typeof why === 'string' ? why : ''
}

async function parseBlob(name: DataName, blob: Blob, signal: AbortSignal): Promise<unknown> {
  // 几 MB 的（lean、lean_detail，退回 lean_list 时的 lean_index）交给 worker 解析，不卡主线程。
  const big = name === 'lean' || name === 'lean_detail' || blob.size > 1 << 20
  const value = big && typeof Worker !== 'undefined' ? await parseLean(blob, signal) : JSON.parse(await blob.text())
  return name === 'lean_index' ? leanFromIndex(value) : value
}

// 大文件不塞进首屏。展开时只接受与列表同一版的详情，断网时也不能拼接旧记录。
export async function loadDetail(name: DataName, rev: string, signal: AbortSignal) {
  const key = 'detail:' + name
  const cached = (await readGroup(key, [name]))?.files[name]
  signal.throwIfAborted()
  if (cached?.tag === rev) return parseBlob(name, cached.blob, signal)
  const res = await fetch(dataUrl(name) + '?rev=' + rev, { cache: 'no-cache', signal })
  if (!res.ok) throw Error('Detail unavailable')
  const blob = await res.blob()
  await verifyBlob(blob, rev)
  const value = await parseBlob(name, blob, signal)
  signal.throwIfAborted()
  if (value != null) void writeGroup(key, [name], { [name]: { blob, tag: rev } })
  return value
}

/** 存下这一组：got 是这次从网上取到的那几份，其余沿用本机上次存的（见 store.ts writeGroup）。 */
export function saveGroup(key: string, names: readonly DataName[], got: readonly DataName[]): void {
  // 组里有内嵌瘦身版、又没从网上取到完整的：整组不存（否则会拿本机上次的旧文件补上，新旧混存）。
  if (names.some(n => inline.get(n)?.partial && !fetched.has(n))) return
  const files: Record<string, SavedFile> = {}
  let dataAt: string | undefined
  for (const n of got) {
    const f = fetched.get(n)
    const hit = inline.get(n)
    if (f) files[n] = f
    // 用的是内嵌数据：把它原样存进本机，下次（Service Worker 缓存的页面里数据已旧）也能秒开。
    else if (hit) {
      files[n] = { blob: new Blob([JSON.stringify(hit.raw)], { type: 'application/json' }), tag: 'inline-' + hit.at }
      const at = new Date(hit.at).toISOString()
      if (!dataAt || at < dataAt) dataAt = at
    }
  }
  if (Object.keys(files).length) void writeGroup(key, names, files, dataAt)
}

// 同一组被几个组件同时要（如看板上两个面板都要 lean）时，只读、只解析一次。
const reading = new Map<string, Promise<{ savedAt: string; data: Record<string, unknown> } | null>>()

/** 读本机存的整组旧数据并解析；任何一份缺失或解析失败都返回 null（宁可不用，不交半份）。 */
export function savedGroup(key: string, names: readonly DataName[]) {
  let job = reading.get(key)
  if (!job) {
    job = (async () => {
      const group = await readGroup(key, names)
      if (!group) return null
      try {
        const signal = new AbortController().signal
        const values = await Promise.all(names.map(n => parseBlob(n, group.files[n].blob, signal)))
        if (values.some((value, i) => {
          if (value == null) return true
          const name = names[i]
          return (name === 'lean' || name === 'lean_index') && Object.keys(leanParts(value)).length > 0
        })) return null
        return { savedAt: group.savedAt, data: Object.fromEntries(names.map((n, i) => [n, values[i]])) }
      } catch {
        return null
      }
    })().finally(() => reading.delete(key))
    reading.set(key, job)
  }
  return job
}

export function cachedData<K extends DataName>(name: K): DataMap[K] | undefined {
  return memo.get(name) as DataMap[K] | undefined
}
