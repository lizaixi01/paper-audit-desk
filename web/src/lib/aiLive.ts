import { useEffect, useState } from 'react'

/**
 * 审计台 AI 慢车道此刻在干什么：直接问 GitHub Actions 的公开接口（不用登录）。
 * 匿名每小时 60 次（同一出口 IP 共用），一次刷新用 2 次，所以 5 分钟一刷、页面不可见时不刷，
 * 结果在会话里留着，切页回来不重问。sweep 步骤设了 continue-on-error，所以 done 只说明这一组结束了，不代表都做成。取不到就不显示，不影响别的内容。
 */
const API = 'https://api.github.com/repos/lizaixi01/paper-audit-desk/actions/'
const EVERY = 300_000

export interface Run { id: number; status: string; created_at: string; html_url: string }
export interface Job { name: string; status: string; conclusion: string | null; started_at: string | null }
export type ShardState = 'done' | 'failed' | 'running' | 'waiting'
export interface LiveRound {
  phase: 'plan' | 'sweep' | 'record' | 'idle'
  shards: ShardState[]
  started: string | null
  /** 后面还有一轮在排队。 */
  queued: boolean
  url: string
}

const waiting = new Set(['queued', 'pending', 'waiting', 'requested'])

export const currentRun = (runs: Run[]) => runs.find((r) => r.status === 'in_progress') || null

export function liveRound(runs: Run[], jobs: Job[]): LiveRound {
  const run = currentRun(runs)
  const queued = runs.some((r) => waiting.has(r.status))
  if (!run) return { phase: 'idle', shards: [], started: null, queued, url: runs[0]?.html_url || '' }
  const sweeps = jobs.filter((j) => /^sweep \(\d+\)$/.test(j.name))
    .sort((a, b) => parseInt(a.name.slice(7)) - parseInt(b.name.slice(7)))
  const shards = sweeps.map((j): ShardState => j.status === 'completed' ? (j.conclusion === 'success' ? 'done' : 'failed')
    : j.status === 'in_progress' ? 'running' : 'waiting')
  const starts = sweeps.map((j) => j.started_at).filter((s): s is string => !!s).sort()
  const over = shards.length > 0 && shards.every((s) => s === 'done' || s === 'failed')
  return { phase: over ? 'record' : shards.length ? 'sweep' : 'plan', shards, started: starts[0] || null, queued, url: run.html_url }
}

async function read<T>(path: string, signal: AbortSignal): Promise<T> {
  const r = await fetch(API + path, { signal, headers: { Accept: 'application/vnd.github+json' } })
  if (!r.ok) throw new Error('HTTP ' + r.status)
  return r.json() as Promise<T>
}

interface Live { round: LiveRound | null; at: number; failed: boolean }
let saved: Live & { asked: number } = { round: null, at: 0, failed: false, asked: 0 }

/** round 为 null：还没取到或取不到；at 是取到的时间。 */
export function useLiveRound(): Live {
  const [state, setState] = useState<Live>(saved)
  useEffect(() => {
    const controller = new AbortController()
    let pending = false
    const load = async () => {
      if (document.hidden || Date.now() - saved.asked < EVERY - 1000) return
      pending = true
      saved = { ...saved, asked: Date.now() }
      const put = (next: Live) => { pending = false; saved = { ...next, asked: saved.asked }; setState(next) }
      try {
        const { workflow_runs: runs } = await read<{ workflow_runs: Run[] }>('workflows/desk-ai-slow.yml/runs?per_page=5', controller.signal)
        const run = currentRun(runs)
        const jobs = run ? (await read<{ jobs: Job[] }>('runs/' + run.id + '/jobs?per_page=50', controller.signal)).jobs : []
        if (!controller.signal.aborted) put({ round: liveRound(runs, jobs), at: Date.now(), failed: false })
      } catch {
        // 旧状态不留着冒充「现在」。
        if (!controller.signal.aborted) put({ round: null, at: 0, failed: true })
      }
    }
    void load()
    const timer = setInterval(() => void load(), EVERY)
    const wake = () => void load()
    document.addEventListener('visibilitychange', wake)
    return () => {
      controller.abort()
      if (pending) saved = { ...saved, asked: 0 }   // 中途离开页面：没问成，回来马上再问
      clearInterval(timer)
      document.removeEventListener('visibilitychange', wake)
    }
  }, [])
  return state
}
