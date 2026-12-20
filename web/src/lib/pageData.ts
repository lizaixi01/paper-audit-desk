// 正式站的首屏和后台更新共用 tools/inline_data.py 输出的整页数据。
// 不把精简过的任务目录放进通用缓存，搜索、抽屉和离线导出仍可读取完整文件。
import { createContext, useCallback, useEffect, useState } from 'react'
import config from '../../route-data.json'
import { leanFromIndex } from './lean'
import { readGroup, writeGroup } from './store'
import type { DataMap } from './types'

type Stamp = { at: string; rev: string }
type Page = Stamp & { data: Partial<DataMap>; details?: Record<string, string> }
type Status = 'idle' | 'checking' | 'stale'
type View = {
  names: readonly string[]
  page?: Page
  status: Status
  check: () => Promise<void>
}
export const PageContext = createContext<View | null>(null)
const names = new Map(Object.entries(config.routes).map(([route, files]) => [route || 'index', files]))
const pages = new Map<string, Page>()
const valid = (stamp: Stamp) => !!stamp && /^[a-f0-9]{64}$/.test(stamp.rev) && Number.isFinite(Date.parse(stamp.at))
const base = import.meta.env.BASE_URL + 'data/views'
const interval = 30_000
let recent: { bucket: number; index: Record<string, Stamp> } | undefined

function decode(key: string, stamp: Stamp, raw: string): Page {
  const data = JSON.parse(raw)
  if (!valid(stamp) || !names.get(key)?.every(k => data[k] != null)) throw Error('Incomplete page')
  if (data.lean_index) data.lean_index = leanFromIndex(data.lean_index)
  if (data.dashboard && data.dashboard.updated !== data.overview.updated) throw Error('Mixed versions')
  return { ...stamp, data, details: data.$details }
}

// 已发布的 HTML 自带整组数据，首屏不等网络、哈希计算或本机存储。
export function installPage(el: HTMLElement): boolean {
  const { page, at, rev } = el.dataset
  if (!page || !at || !rev || !globalThis.crypto?.subtle) return false
  try {
    pages.set(page, decode(page, { at, rev }, el.textContent || ''))
    return true
  } catch { return false }
}

export async function verifyBlob(blob: Blob, rev: string) {
  const digest = await crypto.subtle.digest('SHA-256', await blob.arrayBuffer())
  const hex = Array.from(new Uint8Array(digest), n => n.toString(16).padStart(2, '0')).join('')
  if (hex !== rev) throw Error('Wrong page revision')
}

// 索引和正文可能来自两个不同的 CDN 节点，版本不一致时绝不覆盖现有页面。
export async function verifiedPage(key: string, stamp: Stamp, blob: Blob): Promise<Page> {
  await verifyBlob(blob, stamp.rev)
  return decode(key, stamp, await blob.text())
}

export async function fetchPage(key: string, current: Page | undefined, signal: AbortSignal, now = Date.now()) {
  const get = async (url: string) => {
    const response = await fetch(url, { cache: 'no-store', signal })
    if (!response.ok) throw Error('Page unavailable')
    return response
  }
  // 同一轮检查覆盖全部页面。站内跳转时直接取对应的版本，省去一次往返。
  const bucket = Math.floor(now / interval)
  let index = !current && recent?.bucket === bucket ? recent.index : undefined
  if (!index) {
    const incoming = await (await get(base + '.json?check=' + bucket)).json()
    if (!valid(incoming?.[key])) throw Error('Bad page index')
    recent = { bucket, index: incoming }
    index = recent.index
  }
  const stamp = index[key]
  if (!valid(stamp) || (current && Date.parse(stamp.at) < Date.parse(current.at))) throw Error('Stale page index')
  if (stamp.rev === current?.rev) return { page: { ...current, at: stamp.at } }
  const blob = await (await get(base + '/' + key + '.json?rev=' + stamp.rev)).blob()
  return { page: await verifiedPage(key, stamp, blob), blob }
}

export async function refreshPage(key: string, current: Page | undefined, signal: AbortSignal) {
  // 部分浏览器没有 AbortSignal.any。每轮单独计时，超时后仍可重试。
  const request = new AbortController()
  const cancel = () => request.abort()
  if (signal.aborted) cancel()
  signal.addEventListener('abort', cancel)
  const timer = setTimeout(cancel, 15_000)
  try {
    return await fetchPage(key, current, request.signal)
  } finally {
    clearTimeout(timer)
    signal.removeEventListener('abort', cancel)
  }
}

export function usePublishedPage(pathname: string): View | null {
  const key = pathname.replace(/^\/|\/$/g, '') || 'index'
  const files = pages.size ? names.get(key) : undefined
  const [state, setState] = useState<{ key: string; status: Status; page?: Page }>()
  const [attempt, setAttempt] = useState(0)
  const check = useCallback(async () => {
    recent = undefined
    setAttempt(n => n + 1)
  }, [])
  useEffect(() => {
    if (!files) return
    const controller = new AbortController()
    const { signal } = controller
    const group = 'page:' + key
    let busy = false
    const show = (status: Status, page = pages.get(key)) => {
      if (signal.aborted) return
      if (page) pages.set(key, page)
      setState({ key, status, page })
    }
    // 读盘和联网并行。后到的旧缓存不能回滚已更新的数字。
    void readGroup(group, ['view']).then(async saved => {
      if (!saved || signal.aborted || saved.savedAt <= (pages.get(key)?.at || '')) return
      const { tag: rev, blob } = saved.files.view
      const page = await verifiedPage(key, { at: saved.savedAt, rev }, blob)
      if (page.at > (pages.get(key)?.at || '')) show(busy ? 'checking' : 'stale', page)
    }).catch(() => {})
    const refresh = async () => {
      if (busy || signal.aborted || document.hidden) return
      busy = true
      show('checking')
      try {
        const { page, blob } = await refreshPage(key, pages.get(key), signal)
        if (signal.aborted) return
        if (page.at < (pages.get(key)?.at || '')) throw Error('Older than local data')
        show('idle', page)
        if (blob) void writeGroup(group, ['view'], { view: { blob, tag: page.rev } }, page.at)
      } catch {
        if (!signal.aborted) {
          recent = undefined
          show('stale')
        }
      } finally { busy = false }
    }
    void refresh()
    const timer = window.setInterval(refresh, interval)
    window.addEventListener('online', refresh)
    document.addEventListener('visibilitychange', refresh)
    return () => {
      controller.abort()
      window.clearInterval(timer)
      window.removeEventListener('online', refresh)
      document.removeEventListener('visibilitychange', refresh)
    }
  }, [files, key, attempt])
  if (!files) return null
  const active = state?.key === key ? state : undefined
  return { names: files, page: active?.page ?? pages.get(key), status: active?.status ?? 'checking', check }
}
