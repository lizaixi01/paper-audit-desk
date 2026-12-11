import { useCallback, useEffect, useRef, useState } from 'react'
import { cachedData, loadData } from './data'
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
 * 并行加载一组 JSON。required 中任何一个缺失都进入错误态；
 * 先展示会话内缓存（切页不闪），随后用网络结果替换。
 */
export function useData<T extends readonly DataName[]>(
  names: T,
  required: readonly T[number][] = [],
): DataState<T> {
  const key = names.join('|')
  const namesRef = useRef(names)
  namesRef.current = names
  const requiredRef = useRef(required)
  requiredRef.current = required

  const [state, setState] = useState<{ data: Partial<Loaded<T>>; loading: boolean; error: boolean }>(() => {
    const initial: Record<string, unknown> = {}
    for (const n of names) initial[n] = cachedData(n) ?? null
    const missing = required.some((n) => !initial[n])
    return { data: initial as Partial<Loaded<T>>, loading: missing, error: false }
  })
  const [nonce, setNonce] = useState(0)

  useEffect(() => {
    let alive = true
    const list = namesRef.current
    const req = requiredRef.current

    setState((s) => ({ ...s, loading: true, error: false }))
    Promise.all(list.map((n) => loadData(n))).then((values) => {
      if (!alive) return
      const next: Record<string, unknown> = {}
      list.forEach((n, i) => { next[n] = values[i] })
      const missing = req.some((n) => !next[n])
      setState({ data: next as Partial<Loaded<T>>, loading: false, error: missing })
    })
    return () => { alive = false }
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [key, nonce])

  const retry = useCallback(() => setNonce((n) => n + 1), [])
  return { ...state, retry }
}
