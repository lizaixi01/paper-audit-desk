import { useMemo, useRef, useState } from 'react'
import type { AiUsageRow } from '../lib/types'
import { SWEEP_KINDS, bjTime, buildAiUsage, niceTicks, type SweepPoint } from '../lib/aiUsage'
import Readout from './Readout'
import Skeleton from './Skeleton'

const W = 640
const H = 200
const PAD = { l: 44, r: 12, t: 12, b: 26 }

const yuan = (v: number | null, d = 0) => (v == null ? '—' : v.toLocaleString('zh-CN', { maximumFractionDigits: d, minimumFractionDigits: d }))

/**
 * 审计台 AI 的进度与额度：data/ai_usage.json 每轮巡检一行。
 * 上面是额度读数和额度条，左边是累计花费随时间（悬停看那一轮做了什么），右边是各类活累计做了几件。
 */
export default function AiSweepPanel({ rows, loading }: { rows: AiUsageRow[] | null | undefined; loading: boolean }) {
  const m = useMemo(() => buildAiUsage(rows), [rows])

  if (loading && !rows) return <Skeleton rows={3} height={64} />
  if (!m.rounds) return <p className="text-[15px] text-dim">还没有巡检记录。</p>

  const usedPct = m.used != null && m.total ? Math.min(100, (m.used / m.total) * 100) : 0
  const maxDone = Math.max(1, ...SWEEP_KINDS.map((k) => m.done[k.key] || 0))
  const callsTotal = Object.values(m.calls).reduce((a, b) => a + b, 0)

  return (
    <div className="grid gap-[34px]">
      <div className="grid grid-cols-2 gap-[21px] md:grid-cols-4">
        <Readout value={<>{yuan(m.used, 1)}<span className="text-base text-dim"> / {yuan(m.total)}</span></>} label={`本期已用额度（元）`} />
        <Readout value={yuan(m.remaining)} label="剩余额度（元）" tone="mineral" />
        <Readout
          value={m.daysLeft == null ? '—' : m.daysLeft >= 30 ? '30+' : m.daysLeft.toFixed(1)}
          label={m.perHour == null ? '还能连续跑几天' : `还能连续跑几天 · 近 24 小时约 ${m.perHour.toFixed(1)} 元/时`}
          tone={m.daysLeft != null && m.daysLeft < 2 ? 'vermilion' : 'default'}
        />
        <Readout value={m.doneTotal.toLocaleString('en-US')} label={`${m.rounds} 轮巡检做成的活`} />
      </div>

      <div>
        <div
          className="h-2 w-full overflow-hidden bg-line"
          role="meter"
          aria-label="本期额度已用"
          aria-valuemin={0}
          aria-valuemax={m.total || 0}
          aria-valuenow={m.used || 0}
        >
          <div className="h-full bg-vermilion" style={{ width: usedPct + '%' }} />
        </div>
        <div className="mt-2 flex justify-between text-xs text-dim">
          <span>已用 <span className="num text-ink">{usedPct.toFixed(1)}%</span></span>
          <span>最近一轮 <span className="num text-ink">{m.last ? bjTime(m.last) : '—'}</span>（北京时间）</span>
        </div>
      </div>

      <div className="grid gap-[34px] lg:grid-cols-[1.6fr_1fr]">
        <figure className="min-w-0">
          <figcaption className="mb-3 text-sm text-ink">累计花费（元）</figcaption>
          <SpendChart points={m.points} />
        </figure>

        <figure className="min-w-0">
          <figcaption className="mb-3 text-sm text-ink">审计进度：各类活累计做成几件</figcaption>
          <ul className="grid gap-[13px]">
            {SWEEP_KINDS.map((k) => {
              const n = m.done[k.key] || 0
              return (
                <li key={k.key} title={k.hint}>
                  <div className="mb-1 flex items-baseline justify-between text-xs">
                    <span className="text-ink">{k.label} <span className="text-dim">· {k.hint}</span></span>
                    <span className="num text-ink">{n}</span>
                  </div>
                  <div className="h-2 w-full bg-line">
                    {n > 0 && <div className="h-full rounded-r-[4px] bg-mineral" style={{ width: (n / maxDone) * 100 + '%' }} />}
                  </div>
                </li>
              )
            })}
          </ul>
          <p className="mt-[21px] text-xs leading-5 text-dim">
            模型调用 <span className="num text-ink">{callsTotal}</span> 次，其中免费模型{' '}
            <span className="num text-ink">{m.calls.free || 0}</span> 次 · 出错{' '}
            <span className="num text-ink">{m.errors}</span> 件（下一轮重试）
          </p>
        </figure>
      </div>

      <details className="text-sm">
        <summary className="cursor-pointer text-dim">逐轮明细（表格）</summary>
        <div className="mt-3 overflow-x-auto">
          <table className="w-full text-left text-xs">
            <thead className="text-dim">
              <tr>
                <th className="py-1 pr-4 font-normal">时间</th>
                <th className="py-1 pr-4 font-normal">用时</th>
                {SWEEP_KINDS.map((k) => <th key={k.key} className="py-1 pr-4 font-normal">{k.label}</th>)}
                <th className="py-1 pr-4 font-normal">花费（元）</th>
                <th className="py-1 font-normal">累计（元）</th>
              </tr>
            </thead>
            <tbody className="num">
              {[...m.rows].reverse().map((r) => (
                <tr key={r.at} className="border-t border-line">
                  <td className="py-1 pr-4">{bjTime(r.at)}</td>
                  <td className="py-1 pr-4">{r.seconds != null ? Math.round(r.seconds / 60) + ' 分' : '—'}</td>
                  {SWEEP_KINDS.map((k) => <td key={k.key} className="py-1 pr-4">{r.done?.[k.key] ?? 0}</td>)}
                  <td className="py-1 pr-4">{r.cost != null ? r.cost.toFixed(2) : '—'}</td>
                  <td className="py-1">{r.used != null ? r.used.toFixed(1) : '—'}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      </details>
    </div>
  )
}

function SpendChart({ points }: { points: SweepPoint[] }) {
  const box = useRef<HTMLDivElement | null>(null)
  const [hover, setHover] = useState<number | null>(null)

  const g = useMemo(() => {
    if (points.length < 2) return null
    const t0 = points[0].at
    const t1 = points[points.length - 1].at
    const ticks = niceTicks(Math.max(...points.map((p) => p.used)))
    const yMax = ticks[ticks.length - 1] || 1
    const x = (t: number) => PAD.l + ((t - t0) / Math.max(1, t1 - t0)) * (W - PAD.l - PAD.r)
    const y = (v: number) => PAD.t + (1 - v / yMax) * (H - PAD.t - PAD.b)
    const xy = points.map((p) => [x(p.at), y(p.used)] as const)
    const line = xy.map(([a, b], i) => (i ? 'L' : 'M') + a.toFixed(1) + ' ' + b.toFixed(1)).join(' ')
    const area = line + ` L${xy[xy.length - 1][0].toFixed(1)} ${y(0)} L${xy[0][0].toFixed(1)} ${y(0)} Z`
    return { xy, line, area, ticks, y, t0, t1 }
  }, [points])

  if (!g) return <p className="text-[15px] text-dim">记录不到两轮，画不出曲线。</p>

  const pick = (clientX: number) => {
    const el = box.current
    if (!el) return
    const r = el.getBoundingClientRect()
    const sx = ((clientX - r.left) / r.width) * W
    let best = 0
    g.xy.forEach(([a], i) => { if (Math.abs(a - sx) < Math.abs(g.xy[best][0] - sx)) best = i })
    setHover(best)
  }

  const h = hover != null ? points[hover] : null
  const hx = hover != null ? g.xy[hover] : null
  const done = h ? SWEEP_KINDS.filter((k) => (h.row.done?.[k.key] || 0) > 0) : []

  return (
    <div
      ref={box}
      className="relative select-none"
      onPointerMove={(e) => pick(e.clientX)}
      onPointerDown={(e) => pick(e.clientX)}
      onPointerLeave={() => setHover(null)}
    >
      <svg viewBox={`0 0 ${W} ${H}`} className="block h-auto w-full overflow-visible" role="img" aria-label="累计花费随时间的曲线，明细见下方表格">
        {g.ticks.map((t) => (
          <g key={t}>
            <line x1={PAD.l} x2={W - PAD.r} y1={g.y(t)} y2={g.y(t)} stroke="var(--line)" strokeWidth={1} />
            <text x={PAD.l - 8} y={g.y(t) + 4} textAnchor="end" fontSize={11} fill="var(--dim)" className="num">{t}</text>
          </g>
        ))}
        <path d={g.area} fill="var(--mineral)" opacity={0.12} />
        <path d={g.line} fill="none" stroke="var(--mineral)" strokeWidth={2} strokeLinejoin="round" strokeLinecap="round" />
        <text x={PAD.l} y={H - 6} fontSize={11} fill="var(--dim)">{bjTime(g.t0)}</text>
        <text x={W - PAD.r} y={H - 6} fontSize={11} fill="var(--dim)" textAnchor="end">{bjTime(g.t1)}</text>
        {hx && (
          <>
            <line x1={hx[0]} x2={hx[0]} y1={PAD.t} y2={H - PAD.b} stroke="var(--dim)" strokeWidth={1} strokeDasharray="3 3" />
            <circle cx={hx[0]} cy={hx[1]} r={5} fill="var(--mineral)" stroke="var(--surface)" strokeWidth={2} />
          </>
        )}
      </svg>
      {h && hx && (
        <div
          className="pointer-events-none absolute top-0 z-10 w-[200px] border border-line bg-surface p-3 text-xs shadow-sm"
          style={{ left: `clamp(0px, calc(${(hx[0] / W) * 100}% - 100px), calc(100% - 200px))` }}
        >
          <div className="num text-ink">{bjTime(h.at)}</div>
          <div className="mt-1 text-dim">
            这一轮 <span className="num text-ink">{h.cost.toFixed(2)}</span> 元 · 累计 <span className="num text-ink">{h.used.toFixed(1)}</span> 元
          </div>
          <div className="mt-1 text-dim">
            {done.length ? done.map((k) => `${k.label} ${h.row.done?.[k.key]}`).join(' · ') : '这一轮没做成活'}
          </div>
        </div>
      )}
    </div>
  )
}
