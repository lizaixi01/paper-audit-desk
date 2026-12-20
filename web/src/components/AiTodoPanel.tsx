import { useMemo, useState } from 'react'
import { ChevronRight } from 'lucide-react'
import { useData } from '../lib/useData'
import { useVisitedPanel } from '../lib/useVisit'
import { useInView } from '../lib/useInView'
import { buildAiTodo } from '../lib/aiTodo'
import { cx } from '../lib/cx'
import { paperUrl } from '../lib/site'
import { snapshot } from '../lib/content'
import { fmtInt } from '../lib/format'
import type { DashboardData } from '../lib/types'
import AiProgress from './AiProgress'
import Readout from './Readout'
import Skeleton from './Skeleton'
import ErrorBar from './ErrorBar'

const LANES = [
  { key: 'fast', label: '审核与反馈', stages: ['review', 'judge', 'misformal', 'screen'] },
  { key: 'slow', label: 'Lean 编译', stages: ['cover', 'main', 'hunt', 'second'] },
]
const LABELS: Record<string, string> = {
  review: '审核新提交和申诉', judge: '核实问题', misformal: '核对命题写法', screen: '筛选推荐论文',
  cover: '清点结论', main: '标出主结论', hunt: '找反例', second: '写第二版、核对两版是否等价',
}

type Summary = Pick<DashboardData, 'queue' | 'alerts' | 'usage' | 'legacy'>

export default function AiTodoPanel({ ready, summary, loading, retry, stale }: {
  ready: boolean; summary?: DashboardData | null; loading: boolean; retry: () => void; stale: boolean
}) {
  const [ref, inView] = useInView<HTMLDivElement>('400px', ready)
  const mounted = useVisitedPanel('queue', inView)
  return <div ref={ref}>
    {!mounted || (loading && !summary) ? <Skeleton rows={4} height={56} />
      : summary ? <>
        {stale && <p role="status">待办数据截至 {summary.updated} <button type="button" className="link-quiet" onClick={retry}>刷新</button></p>}
        <Queue {...summary} />
      </> : snapshot ? <SnapshotQueue /> : <ErrorBar message="还没取到待办记录" onRetry={retry} />}
  </div>
}

// 下载版可直接从 main 更新，里面没有发布网站时才生成的摘要。
function SnapshotQueue() {
  const { data, loading, retry } = useData(['lean', 'ai_usage', 'proposals', 'duties'], ['lean'])
  const m = useMemo(() => buildAiTodo(data.lean, data.ai_usage, data.proposals, { duties: data.duties }), [data])
  if (!data.lean) return loading ? <Skeleton rows={4} height={56} /> : <ErrorBar onRetry={retry} />
  const queue = Object.fromEntries(m.stages.map(s => [s.key, { count: s.items.length, items: s.items.slice(0, 30) }]))
  return <>
    <p className="text-dim">根据离线记录估算</p>
    <Queue queue={queue} alerts={m.authErrors.map(e => e.provider)} usage={data.ai_usage || []} legacy={m.legacy} />
  </>
}

function Queue({ queue, alerts, usage, legacy }: Summary) {
  const [open, setOpen] = useState<string | null>(null)
  const counts = Object.values(queue).map(s => s.count)
  const max = Math.max(1, ...counts)
  return (
    <div className="queue-body grid gap-[21px]">
      {alerts.length > 0 && <p role="alert" data-ai-auth-errors className="text-vermilion">暂时不可用的模型渠道 · {alerts.join('、')}</p>}
      <Readout count={counts.reduce((a, b) => a + b, 0)} label="件任务等待处理" tone="amber" />
      <div className="grid gap-[21px] md:grid-cols-2">
        {LANES.map(lane => {
          const keys = lane.stages.filter(key => queue[key]?.count)
          const total = keys.reduce((n, key) => n + queue[key].count, 0)
          return (
            <section className="queue-list min-w-0" aria-label={lane.label} data-lane={lane.key} key={lane.key}>
              <h3 className="queue-key items-baseline gap-2">
                <span className="text-base font-semibold text-ink">{lane.label}</span>
                <span className="num ml-auto text-dim"><b className="text-ink">{fmtInt(total)}</b> 件</span>
              </h3>
              {keys.length ? <ol>{keys.map(key => (
                <StageRow key={key} name={key} stage={queue[key]} max={max} open={open === key}
                  onToggle={() => setOpen(open === key ? null : key)} />
              ))}</ol> : <p className="mx-[var(--panel-pad)] py-4 text-dim" data-idle>已清空</p>}
            </section>
          )
        })}
      </div>
      <AiProgress usage={usage} legacy={legacy} />
    </div>
  )
}

function StageRow({ name, stage: s, max, open, onToggle }: {
  name: string; stage: DashboardData['queue'][string]; max: number; open: boolean; onToggle: () => void
}) {
  const { count } = s
  const id = 'ai-todo-' + name
  return (
    <li className="border-b border-line">
      <button type="button" onClick={onToggle} aria-expanded={open} aria-controls={open ? id : undefined}
        className="grid w-full grid-cols-[1fr_auto] items-center gap-x-[13px] py-[13px] text-left hover:bg-surface-2/60">
        <span className="min-w-0">
          <span className="text-[15px] text-ink">{LABELS[name]}</span>
          <span className="mt-2 block h-2 w-full bg-line" aria-hidden>
            <span className="stage-length block h-full bg-mineral" style={{ width: (count / max) * 100 + '%', minWidth: 1 }} />
          </span>
        </span>
        <span className="flex items-center justify-end gap-1">
          <span className="num text-xl text-ink">{fmtInt(count)}</span>
          <ChevronRight size={14} aria-hidden className={cx('text-dim transition-transform', open && 'rotate-90')} />
        </span>
      </button>
      {open && (
        <ul id={id} className="mb-[13px] grid gap-1 text-xs">
          {s.items.map((it) => (
            <li key={it.id} className="flex flex-wrap items-baseline gap-x-3 py-1">
              <span className="num text-ink">{it.id}</span>
              <a href={paperUrl(it.paper)} target="_blank" rel="noreferrer" className="num link-quiet">{it.paper}</a>
              <span className="flex-1 truncate text-dim" title={it.label}>
                {it.tag && <span className="mr-1.5 text-amber">{it.tag}</span>}
                {it.label}
              </span>
              <span className="text-dim">{it.user}</span>
            </li>
          ))}
          {count > s.items.length && <li className="text-dim">仅显示前 {s.items.length} 件</li>}
        </ul>
      )}
    </li>
  )
}
