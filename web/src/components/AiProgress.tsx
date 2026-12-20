import { useMemo, useState } from 'react'
import { ArrowUpRight } from 'lucide-react'
import { bjTime } from '../lib/aiTodo'
import { backlogBins, backlogPoints, drainRate, lastRound } from '../lib/aiProgress'
import { useLiveRound } from '../lib/aiLive'
import { fmtInt } from '../lib/format'
import type { AiUsageRow } from '../lib/types'

const WINDOWS = [[24, '24 小时'], [72, '3 天']] as const
const REWRITE = ['没重写过', '重写过']
const signed = (n: number) => (n > 0 ? '多了 ' : '少了 ') + fmtInt(Math.abs(n)) + ' 件'

interface Props {
  usage?: AiUsageRow[] | null
  /** 现在排队的分成没重写过、重写过（下标 0、1）。 */
  rewrites: number[]
  /** 其中清仓批次有几件。 */
  legacy: number
  /** 试满次数停住、没做成的。 */
  gaveUp: number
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

function Trend({ usage, rewrites, legacy, gaveUp }: Props) {
  const [hours, setHours] = useState<24 | 72>(24)
  const [chosen, setChosen] = useState<number | null>(null)
  const points = useMemo(() => backlogPoints(usage), [usage])
  const bins = useMemo(() => backlogBins(points, hours, Date.now()), [points, hours])
  const drain = useMemo(() => drainRate(points, Date.now()), [points])
  const round = useMemo(() => lastRound(usage), [usage])
  if (!bins.length) return null

  const peak = Math.max(1, ...bins.map((b) => b.total))
  const index = Math.min(chosen ?? bins.length - 1, bins.length - 1)
  const bin = bins[index]
  const snapAt = points[points.length - 1].at
  const when = index === bins.length - 1 ? bjTime(snapAt) + ' 记录' : bjTime(bin.at) + (bin.fresh ? '' : '（没有新记录，沿用之前的）')
  const queued = rewrites.reduce((a, b) => a + b, 0)

  return (
    <div className="ai-progress-body">
      <div className="ai-trend">
        <header>
          <h3>积压走势</h3>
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
        <p className="ai-trend-note">每轮结束时由后端记一次（second + equiv，含等待重试与判谁读错的）；上方卡片统计的是当前还能自动推进的活跃队列，不含试满停住的。</p>
      </div>

      <div className="ai-why">
        <h3>队列减得有多快</h3>
        <p>
          {!drain ? `最近没有足够的新记录，算不出速度（最后一次 ${bjTime(snapAt)}）。`
            : bins[bins.length - 1].total === 0 ? '队列已空。'
              : drain.perHour > 0 ? <>近 {Math.round(drain.span)} 小时平均每小时净减 <b>{fmtInt(Math.round(drain.perHour))}</b> 件，做成的和试满停住的都算在内。</>
                : <>近 {Math.round(drain.span)} 小时没有减少{drain.perHour < 0 && <>，平均每小时多 <b>{fmtInt(Math.round(-drain.perHour))}</b> 件</>}。</>}
          {round && <> 上一轮（{bjTime(round.at)}）处理了 {fmtInt(round.done)} 件，积压{round.net === 0 ? '没变' : signed(round.net)}。没做成的会重试，证不出等价的最多重写 1 次，用完就停住。</>}
        </p>
        <p data-ai-gave-up>
          试满停住、没做成的现在有 <b>{fmtInt(gaveUp)}</b> 件，不在排队数里。
        </p>
        {queued > 0 && <>
          <h3>排队的是哪些</h3>
          <div className="ai-rewrites" aria-hidden="true">
            {rewrites.map((n, i) => n > 0 && <span key={i} data-redo={i} style={{ flexGrow: n }} />)}
          </div>
          <ul>
            {rewrites.map((n, i) => n > 0 && <li key={i}><i data-redo={i} />{REWRITE[i]} <b>{fmtInt(n)}</b></li>)}
          </ul>
          <p>共 {fmtInt(queued)} 件，其中 {fmtInt(legacy)} 件是「交一份审一份」上线前交的，由审计台 AI 一次性清完；上线后新交的，第二版由参与者写。</p>
        </>}
      </div>
    </div>
  )
}

function LiveStrip() {
  const { round, at, failed } = useLiveRound()
  if (!round) {
    return <p className="ai-live" data-ai-live={failed ? 'failed' : 'loading'}>{failed ? '暂时连不上 GitHub，看不到此刻的运行情况；下面是每轮结束后的记录。' : '正在查看此刻的运行情况…'}</p>
  }
  const done = round.shards.filter((s) => s === 'done' || s === 'failed').length
  const minutes = round.started ? Math.max(0, Math.round((at - Date.parse(round.started)) / 60000)) : 0
  const text = round.phase === 'idle' ? (round.queued ? '下一轮在排队' : '现在没有在跑')
    : round.phase === 'plan' ? '新一轮正在准备'
      : round.phase === 'record' ? '这一轮各组都已结束，正在记录结果'
        : `正在跑：${round.shards.length} 组里 ${done} 组已结束，已跑 ${minutes} 分钟`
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
