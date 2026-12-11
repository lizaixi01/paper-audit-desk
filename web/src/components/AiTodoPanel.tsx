import { useMemo, useState } from 'react'
import { ChevronRight } from 'lucide-react'
import { useData } from '../lib/useData'
import { useInView } from '../lib/useInView'
import { bjTime, buildAiTodo, type TodoStage } from '../lib/aiTodo'
import { cx } from '../lib/cx'
import Readout from './Readout'
import Skeleton from './Skeleton'
import ErrorBar from './ErrorBar'

const SHOW = 30

const hoursText = (h: number) => (h < 1 ? Math.max(1, Math.round(h * 60)) + ' 分钟' : h < 48 ? h.toFixed(1) + ' 小时' : (h / 24).toFixed(1) + ' 天')

/**
 * 审计台 AI 现在排着的活：从 data/lean.json 按巡检的规则算出每一类待办，
 * 再用 data/ai_usage.json 最近几轮的配额、用时、花费估算多久清完、要花多少额度。
 */
export default function AiTodoPanel({ ready = true }: { ready?: boolean }) {
  // lean.json 有一兆多：接近视口才加载，不拖慢首屏（同 RecentClaims）。
  const [ref, inView] = useInView<HTMLDivElement>('400px', ready)
  return <div ref={ref}>{inView ? <AiTodoBody /> : <Skeleton rows={4} height={56} />}</div>
}

function AiTodoBody() {
  const { data, loading, error, retry } = useData(['lean', 'ai_usage', 'proposals'], ['lean'])
  const lean = data.lean
  const m = useMemo(() => buildAiTodo(lean, data.ai_usage, data.proposals), [lean, data.ai_usage, data.proposals])
  const [open, setOpen] = useState<string | null>(null)

  if (loading && !lean) return <Skeleton rows={4} height={56} />
  if (error || !lean) return <ErrorBar onRetry={retry} />

  const hunt = m.stages.find((s) => s.key === 'hunt')
  const hours = m.minutesPerRound != null ? (m.rounds * m.minutesPerRound) / 60 : null
  const cost = m.costPerRound != null ? m.rounds * m.costPerRound : null
  const max = Math.max(1, ...m.stages.map((s) => s.items.length))

  return (
    <div className="grid gap-[34px]">
      <div className="grid grid-cols-2 gap-[21px] md:grid-cols-4">
        <Readout value={m.total.toLocaleString('en-US')} label="件活排着等 AI 做" tone="amber" />
        <Readout value={(hunt?.items.length || 0).toLocaleString('en-US')} label="条冻结命题等 AI 找反例" />
        <Readout
          value={m.rounds ? (hours != null ? hoursText(hours) : m.rounds + ' 轮') : '—'}
          label={m.rounds ? `按现在的配额约 ${m.rounds} 轮巡检清完${m.minutesPerRound != null ? `，每轮约 ${Math.round(m.minutesPerRound)} 分钟` : ''}` : '没有待办'}
        />
        <Readout
          value={cost != null ? '约 ' + Math.round(cost) + ' 元' : '—'}
          label={m.remaining != null ? `清完要花的额度 · 剩余 ${Math.round(m.remaining)} 元` : '清完要花的额度'}
          tone={cost != null && m.remaining != null && cost > m.remaining ? 'vermilion' : 'default'}
        />
      </div>

      <ol className="border-t border-line">
        {m.stages.map((s, i) => (
          <StageRow
            key={s.key}
            n={i + 1}
            stage={s}
            max={max}
            open={open === s.key}
            onToggle={() => setOpen(open === s.key ? null : s.key)}
          />
        ))}
      </ol>

      <p className="text-xs leading-5 text-dim">
        每轮巡检按上面的顺序做，各类各有每轮配额，新提交的先做；没做完的下一轮接着试，试满次数还没做完就不再试，记为「试满没做完」，要人来看。找反例时 AI 判断命题成立的也不再找，等人交 Lean 证明。
        {m.lastRound && <> 最近一轮巡检 <span className="num text-ink">{bjTime(m.lastRound)}</span>（北京时间）。</>}
      </p>
    </div>
  )
}

function StageRow({ n, stage: s, max, open, onToggle }: { n: number; stage: TodoStage; max: number; open: boolean; onToggle: () => void }) {
  const count = s.items.length
  const id = 'ai-todo-' + s.key
  return (
    <li className="border-b border-line">
      <button
        type="button"
        onClick={onToggle}
        disabled={!count}
        aria-expanded={open}
        aria-controls={id}
        className="grid w-full grid-cols-[1.5rem_1fr_auto] items-start gap-x-[13px] py-[13px] text-left enabled:hover:bg-surface-2/60 disabled:cursor-default"
      >
        <span className="num pt-[2px] text-xs text-dim">{n}</span>
        <span className="min-w-0">
          <span className="flex flex-wrap items-baseline gap-x-2">
            <span className="text-[15px] text-ink">{s.label}</span>
            <span className="text-xs text-dim">{s.what}</span>
          </span>
          <span className="mt-2 block h-2 w-full bg-line" aria-hidden>
            {count > 0 && <span className="block h-full rounded-r-[4px] bg-amber" style={{ width: Math.max(1, (count / max) * 100) + '%' }} />}
          </span>
          <span className="mt-1 block text-xs text-dim">
            每轮做 <span className="num text-ink">{s.limit}</span> 件
            {count > 0 && <> · 约 <span className="num text-ink">{s.rounds}</span> 轮清完</>}
            {!!s.holds && <> · AI 认为成立 <span className="num text-ink">{s.holds}</span> 条（等人用 Lean 证明）</>}
            {s.gaveUp > 0 && <> · 试满没做完 <span className="num text-vermilion">{s.gaveUp}</span> 件</>}
          </span>
        </span>
        <span className="flex w-[4.5rem] items-center justify-end gap-1">
          <span className={cx('num text-xl', count ? 'text-ink' : 'text-dim')}>{count}</span>
          <ChevronRight size={14} aria-hidden className={cx('text-dim transition-transform', open && 'rotate-90', !count && 'invisible')} />
        </span>
      </button>
      {open && (
        <ul id={id} className="mb-[13px] ml-[calc(1.5rem+13px)] grid gap-1 text-xs">
          {s.items.slice(0, SHOW).map((it) => (
            <li key={it.id} className="grid grid-cols-[auto_auto_1fr_auto] items-baseline gap-x-3">
              <span className="num text-ink">{it.id}</span>
              <a href={`https://arxiv.org/abs/${it.paper}`} target="_blank" rel="noreferrer" className="num link-quiet">{it.paper}</a>
              <span className="truncate text-dim" title={it.label}>{it.label}</span>
              <span className="text-dim">{it.user}</span>
            </li>
          ))}
          {count > SHOW && <li className="text-dim">……还有 {count - SHOW} 件，按新提交先做</li>}
        </ul>
      )}
    </li>
  )
}
