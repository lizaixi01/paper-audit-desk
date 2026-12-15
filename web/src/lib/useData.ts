import { useCallback, useEffect, useMemo, useRef, useState } from 'react'
import { cachedData, dataPath, loadData, snapshotData } from './data'
import { snapshot } from './content'
import { refresh, useFileVersion } from './live'
import type { DataMap, DataName } from './types'

type Loaded<T extends readonly DataName[]> = {
  [K in T[number]]: DataMap[K] | null
}

export interface DataState<T extends readonly DataName[]> {
  data: Partial<Loaded<T>>
  loading: boolean
  error: boolean
  retry: () => void
}

/**
 * 并行加载 names：不在 late 里的全部到齐后一次 deliver；late 里的各自到了单独 deliver。
 * 返回全部结果（加载失败的是 null）。
 */
export async function loadInGroups(
  names: readonly DataName[],
  late: readonly DataName[],
  load: (name: DataName) => Promise<unknown>,
  deliver: (part: Record<string, unknown>) => void,
): Promise<Record<string, unknown>> {
  const next: Record<string, unknown> = {}
  const lateSet = new Set(late)
  const get = (n: DataName) => load(n).then((value) => { next[n] = value })
  const early = names.filter(n => !lateSet.has(n))
  const waits = names.filter(n => lateSet.has(n)).map(n => get(n).then(() => deliver({ [n]: next[n] })))
  if (early.length) waits.push(Promise.all(early.map(get)).then(() => deliver(Object.fromEntries(early.map(n => [n, next[n]])))))
  await Promise.all(waits)
  return next
}

/**
 * 并行加载一组 JSON。required 中任何一个缺失都进入错误态；
 * 先展示会话内缓存（切页不闪），随后用网络结果替换。
 *
 * late：可以晚到的大文件（如论文页的 lean）。其余文件到齐后先一起交给页面，
 * late 里的各自到了再交。页面必须对 late 里的数据单独显示加载态，
 * 不能拿缺它的半份数据算数字；不确定就别放进 late，默认全部到齐才交。
 */
export function useData<T extends readonly DataName[]>(
  names: T,
  required: readonly T[number][] = [],
  late: readonly T[number][] = [],
): DataState<T> {
  const key = names.join('|')
  const version = useFileVersion(names.map(dataPath))
  const [nonce, setNonce] = useState(0)
  const [settled, setSettled] = useState('')
  const request = [key, version, nonce].join(':')
  const local = useMemo(() => {
    if (!snapshot) return null
    return Object.fromEntries(names.map(n => [n, snapshotData(n)])) as Partial<Loaded<T>>
  }, [key, version, settled])
  const namesRef = useRef(names)
  namesRef.current = names
  const requiredRef = useRef(required)
  requiredRef.current = required
  const lateRef = useRef(late)
  lateRef.current = late

  const [state, setState] = useState<{ data: Partial<Loaded<T>>; loading: boolean; error: boolean }>(() => {
    const initial: Record<string, unknown> = {}
    for (const n of names) initial[n] = cachedData(n) ?? null
    const missing = required.some((n) => !initial[n])
    return { data: initial as Partial<Loaded<T>>, loading: missing, error: false }
  })
  const pending = useMemo(() => local
    ? names.filter((n: T[number]) => local[n] == null && snapshot?.[dataPath(n)])
    : [], [local])
  useEffect(() => {
    if (!pending.length || request === settled) return
    const controller = new AbortController()
    void Promise.all(pending.map(n => loadData(n, controller.signal))).then(() => {
      if (!controller.signal.aborted) setSettled(request)
    })
    return () => controller.abort()
  }, [pending, request, settled])

  useEffect(() => {
    if (snapshot) return
    const list = namesRef.current
    const req = requiredRef.current

    if (!list.length) {
      setState(s => s.loading || s.error || Object.keys(s.data).length ? { data: {}, loading: false, error: false } : s)
      return
    }
    const controller = new AbortController()
    setState(s => s.loading ? s : { ...s, loading: true, error: false })
    // 非 late 的文件到齐后一起交（互相依赖算数字，不能半份先交）；late 的各自到了再交。
    // loading 仍表示「还有没到的」，error 等全部结束后再判定必需的是否缺。
    loadInGroups(list, lateRef.current, n => loadData(n, controller.signal), (part) => {
      if (controller.signal.aborted) return
      const got = Object.fromEntries(Object.entries(part).filter(([, v]) => v != null))
      if (Object.keys(got).length) setState(s => ({ ...s, data: { ...s.data, ...got } }))
    }).then((next) => {
      if (controller.signal.aborted) return
      const missing = req.some((n) => !next[n])
      setState({ data: { ...next } as Partial<Loaded<T>>, loading: false, error: missing })
    })
    return () => controller.abort()
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [key, nonce])

  const retry = useCallback(() => setNonce((n) => n + 1), [])
  if (local) {
    const loading = pending.length > 0 && request !== settled
    return {
      data: local, loading, error: !loading && required.some(n => !local[n]),
      retry: pending.length ? retry : () => { void refresh() },
    }
  }
  return { ...state, retry }
}
