import { useMemo, useState } from 'react'
import { ArrowUpRight } from 'lucide-react'
import { bjTime } from '../lib/aiTodo'
import { backlogBins, backlogPoints, drainRate, lastRound } from '../lib/aiProgress'
import { useLiveRound } from '../lib/aiLive'
import { fmtInt } from '../lib/format'
import type { AiUsageRow } from '../lib/types'

const WINDOWS = [[24, '24 小时'], [72, '3 天']] as const
interface Props {
  usage?: AiUsageRow[] | null
  legacy: number
}

/** 第二版与等价的积压：此刻跑到哪、最近的走势、为什么清得慢。 */
export default function AiProgress(props: Props) {
  return (
    <section className="ai-progress" aria-label="第二版与等价的进度" data-ai-progress>
      <LiveStrip />
      <Trend {...props} />
    </section>
  )
}

function Trend({ usage, legacy }: Props) {
  const [hours, setHours] = useState<24 | 72>(24)
  const [chosen, setChosen] = useState<number | null>(null)
  const points = useMemo(() => backlogPoints(usage), [usage])
  const bins = useMemo(() => backlogBins(points, hours, points.at(-1)?.at ?? Date.now()), [points, hours])
  const drain = useMemo(() => drainRate(points, Date.now()), [points])
  const round = useMemo(() => lastRound(usage), [usage])
  if (!bins.length) return null

  const peak = Math.max(1, ...bins.map((b) => b.total))
  const index = Math.min(chosen ?? bins.length - 1, bins.length - 1)
  const bin = bins[index]
  const snapAt = points[points.length - 1].at
  const when = index === bins.length - 1 ? bjTime(snapAt) + ' 记录' : bjTime(bin.at) + (bin.fresh ? '' : '（没有新记录，沿用之前的）')

  return (
    <div className="ai-progress-body">
      <div className="ai-trend">
        <header>
          <h3>第二版与等价复核</h3>
          <div role="group" className="panel-switch" aria-label="走势时段">
            {WINDOWS.map(([n, name]) => (
              <button type="button" key={n} aria-pressed={hours === n} onClick={() => { setHours(n); setChosen(null) }}>{name}</button>
            ))}
          </div>
        </header>
        <p className="ai-trend-read" data-ai-trend-read>
          <span>{when}</span>
          <strong>{fmtInt(bin.total)} 件</strong>
          <span><i data-part="write" />等写第二版 {fmtInt(bin.write)}</span>
          <span><i data-part="equiv" />等证等价 {fmtInt(bin.equiv)}</span>
        </p>
        <div className="ai-trend-plot">
          <div className="ai-trend-bars" aria-hidden="true">
            {bins.map((b, i) => (
              <div key={b.at} data-selected={(chosen != null && i === index) || undefined}>
                <span data-part="equiv" style={{ height: (b.equiv / peak) * 100 + '%' }} />
                <span data-part="write" style={{ height: (b.write / peak) * 100 + '%' }} />
              </div>
            ))}
          </div>
          <input type="range" min={0} max={bins.length - 1} value={index} aria-label="逐小时查看积压"
            aria-valuetext={`${when}，共 ${bin.total} 件，等写第二版 ${bin.write}，等证等价 ${bin.equiv}`}
            onChange={(e) => setChosen(Number(e.target.value))}
            onPointerLeave={() => setChosen(null)}
            onPointerMove={(e) => {
              if (e.pointerType !== 'mouse') return
              const r = e.currentTarget.getBoundingClientRect()
              setChosen(Math.min(bins.length - 1, Math.max(0, Math.floor(((e.clientX - r.left) / r.width) * bins.length))))
            }} />
        </div>
        <p className="ai-trend-axis"><span>{bjTime(bins[0].at)}</span><span>最高 {fmtInt(peak)} 件</span><span>{bjTime(bins[bins.length - 1].at)}</span></p>
      </div>

      <div className="ai-why">
        <h3>复核进度</h3>
        {round && <p>上一轮处理 <b>{fmtInt(round.done)}</b> 件</p>}
        {drain && <p>近 {Math.round(drain.span)} 小时，平均每小时净{drain.perHour >= 0 ? '减' : '增'} <b>{fmtInt(Math.round(Math.abs(drain.perHour)))}</b> 件</p>}
        {legacy > 0 && <p>当前待办含 <b>{fmtInt(legacy)}</b> 件旧任务</p>}
        <details>
          <summary>为什么和上面的数字不同</summary>
          <p>上面只算现在能处理的任务。图里还包括等重试、等判断分歧的复核，按每轮结束时的记录统计。超过重试次数的任务也会离开队列。</p>
        </details>
      </div>
    </div>
  )
}

function LiveStrip() {
  const { round, at, failed } = useLiveRound()
  if (!round) {
    return <p className="ai-live" data-ai-live={failed ? 'failed' : 'loading'}>{failed ? '实时状态暂时不可用，图表显示上次记录。' : '正在查看此刻的运行情况…'}</p>
  }
  const done = round.shards.filter((s) => s === 'done' || s === 'failed').length
  const minutes = round.started ? Math.max(0, Math.round((at - Date.parse(round.started)) / 60000)) : 0
  const text = round.phase === 'idle' ? (round.queued ? '下一轮在排队' : '现在没有在跑')
    : round.phase === 'plan' ? '新一轮正在准备'
      : round.phase === 'record' ? '这一轮各组都已结束，正在记录结果'
        : `已结束 ${done} / ${round.shards.length} 组，已运行 ${minutes} 分钟`
  return (
    <div className="ai-live" data-ai-live={round.phase}>
      <i className="ai-live-dot" aria-hidden="true" />
      <strong>Lean 编译 · {text}</strong>
      {round.shards.length > 0 && (
        <span className="ai-live-shards" aria-hidden="true">{round.shards.map((s, i) => <i key={i} data-state={s} />)}</span>
      )}
      {round.phase !== 'idle' && round.queued && <span>后面还有一轮在排队</span>}
      <span className="ai-live-at">{bjTime(at).slice(6)} 更新</span>
      {round.url && <a href={round.url} target="_blank" rel="noreferrer">运行记录 <ArrowUpRight size={14} aria-hidden="true" /></a>}
    </div>
  )
}
